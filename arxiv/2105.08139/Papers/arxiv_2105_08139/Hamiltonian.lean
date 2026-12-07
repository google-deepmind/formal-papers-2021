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

public import Papers.arxiv_2105_08139.WealthProcess

/-!
# Pointwise Girsanov Hamiltonian and Optimal Portfolio Formula

This module formalizes the quadratic drift, diffusion, and Girsanov Hamiltonian functionals `F`,
`v`, `G`, and `H = F + G / 2`, the exact completing-the-square decomposition and strict
concavity bounds under uniform ellipticity, and the unconstrained optimal portfolio `π*` from
`arXiv:2105.08139v2` (Andrey Sarantsev, "Optimal Portfolio with Power Utility of Absolute and
Relative Wealth"), Section 2.2 (Eq. (4)) and Section 3.1 (Eqs. (17)–(18) and surrounding displays),
in standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.quadDriftSlice`, `Papers.arxiv_2105_08139.quadDiffVecSlice`,
  `Papers.arxiv_2105_08139.quadDiffSlice`, `Papers.arxiv_2105_08139.quadHamiltonianSlice`:
  pointwise quadratic drift, diffusion, and Girsanov Hamiltonian functionals `F`, `v`, `G`, and
  `H = F + G / 2`.
* `Papers.arxiv_2105_08139.quadHamiltonianSlice_sub_eq`,
  `Papers.arxiv_2105_08139.quadHamiltonianSlice_sub_of_linear_orth`,
  `Papers.arxiv_2105_08139.quadHamiltonianSlice_le_of_posDef`,
  `Papers.arxiv_2105_08139.quadHamiltonianSlice_lt_of_posDef`: exact completing-the-square
  decomposition and strict concavity inequalities for `H`.
* `Papers.arxiv_2105_08139.terminalDriftTerm`, `Papers.arxiv_2105_08139.terminalDiffVector`,
  `Papers.arxiv_2105_08139.terminalDiffTerm`, `Papers.arxiv_2105_08139.terminalHamiltonian`,
  `Papers.arxiv_2105_08139.optimalTerminalPortfolio`: time-indexed Girsanov Hamiltonian and
  explicit optimal portfolio formula from Theorem 1.
* `Papers.arxiv_2105_08139.abs_inv_cov_entry_le`,
  `Papers.arxiv_2105_08139.isDeterministicBoundedPortfolio_optimalTerminalPortfolio`,
  `Papers.arxiv_2105_08139.isBoundedPortfolio_optimalTerminalPortfolio`,
  `Papers.arxiv_2105_08139.optimalTerminalPortfolio_orth`,
  `Papers.arxiv_2105_08139.terminalHamiltonian_le_optimal`,
  `Papers.arxiv_2105_08139.terminalHamiltonian_lt_optimal`: inverse covariance bounds,
  measurability/boundedness of `π*`, first-order optimality, and pointwise Hamiltonian dominance.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 2.2 (Eq. (4)) and Section 3.1 (Eqs. (17)–(18) and surrounding displays).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

/-! ### 1. Pointwise Quadratic Hamiltonian and Completing-the-Square Identities -/

section QuadraticHamiltonian

/-- Pointwise log-utility drift functional $F(\mathbf{p})$ for a fixed covariance matrix `A`,
drift vector `g`, risk-free rate `r`, risk-aversion exponent `γ`, and benchmark portfolios `ρ`. -/
def quadDriftSlice {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) (r γ : ℝ) {k : ℕ}
    (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  (1 - γ) * (p ⬝ᵥ g + (1 - ∑ i : Fin N, p i) * r - (1 / 2 : ℝ) * (p ⬝ᵥ A.mulVec p)) -
    ∑ j : Fin k, γBench j *
      (ρ j ⬝ᵥ g + (1 - ∑ i : Fin N, ρ j i) * r - (1 / 2 : ℝ) * (ρ j ⬝ᵥ A.mulVec (ρ j)))

/-- Definitional formula for `quadDriftSlice`. -/
@[grind =]
theorem quadDriftSlice_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) (r γ : ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) :
    quadDriftSlice A g r γ γBench ρ p =
      (1 - γ) * (p ⬝ᵥ g + (1 - ∑ i : Fin N, p i) * r - (1 / 2 : ℝ) * (p ⬝ᵥ A.mulVec p)) -
        ∑ j : Fin k, γBench j *
          (ρ j ⬝ᵥ g + (1 - ∑ i : Fin N, ρ j i) * r - (1 / 2 : ℝ) * (ρ j ⬝ᵥ A.mulVec (ρ j))) := by
  rfl

/-- Pointwise Girsanov diffusion weight vector
$\mathbf{v}(\mathbf{p}) = (1 - \gamma)\mathbf{p} - \sum_{j=1}^k \gamma_j \rho_j$. -/
def quadDiffVecSlice {N : ℕ} (γ : ℝ) {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ)
    (p : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ (1 - γ) * p i - ∑ j : Fin k, γBench j * ρ j i

/-- Pointwise evaluation of `quadDiffVecSlice`. -/
@[simp, grind =]
theorem quadDiffVecSlice_apply {N : ℕ} (γ : ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) (i : Fin N) :
    quadDiffVecSlice γ γBench ρ p i = (1 - γ) * p i - ∑ j : Fin k, γBench j * ρ j i := by rfl

/-- Pointwise quadratic variation rate $G(\mathbf{p}) = \mathbf{v}(\mathbf{p}) \cdot A
\mathbf{v}(\mathbf{p})$. -/
def quadDiffSlice {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) {k : ℕ}
    (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  quadDiffVecSlice γ γBench ρ p ⬝ᵥ A.mulVec (quadDiffVecSlice γ γBench ρ p)

/-- Definitional formula for `quadDiffSlice`. -/
@[grind =]
theorem quadDiffSlice_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (γ : ℝ) {k : ℕ}
    (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) :
    quadDiffSlice A γ γBench ρ p =
      quadDiffVecSlice γ γBench ρ p ⬝ᵥ A.mulVec (quadDiffVecSlice γ γBench ρ p) := by rfl

/-- Pointwise Girsanov Hamiltonian $H(\mathbf{p}) = F(\mathbf{p}) + \frac{1}{2} G(\mathbf{p})$. -/
def quadHamiltonianSlice {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) (r γ : ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) : ℝ :=
  quadDriftSlice A g r γ γBench ρ p + (1 / 2 : ℝ) * quadDiffSlice A γ γBench ρ p

/-- Definitional formula for `quadHamiltonianSlice`. -/
@[grind =]
theorem quadHamiltonianSlice_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (g : Fin N → ℝ) (r γ : ℝ)
    {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ) (p : Fin N → ℝ) :
    quadHamiltonianSlice A g r γ γBench ρ p =
      quadDriftSlice A g r γ γBench ρ p + (1 / 2 : ℝ) * quadDiffSlice A γ γBench ρ p := by rfl

private lemma dotProduct_mulVec_symm {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hSymm : A.IsSymm)
    (u v : Fin N → ℝ) : u ⬝ᵥ A.mulVec v = v ⬝ᵥ A.mulVec u := by
  have h := Matrix.dotProduct_mulVec u A v
  rw [h, ← Matrix.mulVec_transpose A u, hSymm.eq, dotProduct_comm]

private lemma isSymm_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    A.IsSymm := by
  ext i j
  exact (hA.isHermitian.apply j i).symm

/-- Exact completing-the-square identity for `quadHamiltonianSlice`: for any symmetric matrix `A`,
$H(\mathbf{p}) - H(\mathbf{p}^*) = -\frac{1}{2}\gamma(1-\gamma)(\mathbf{p} - \mathbf{p}^*)
\cdot A(\mathbf{p} - \mathbf{p}^*) + (1-\gamma)(\mathbf{p} - \mathbf{p}^*) \cdot
\bigl(\mathbf{g} - r\mathbf{1} - \sum_j \gamma_j A \rho_j - \gamma A\mathbf{p}^*\bigr)$. -/
theorem quadHamiltonianSlice_sub_eq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hSymm : A.IsSymm)
    (g : Fin N → ℝ) (r γ : ℝ) {k : ℕ} (γBench : Fin k → ℝ) (ρ : Fin k → Fin N → ℝ)
    (p pOpt : Fin N → ℝ) :
    quadHamiltonianSlice A g r γ γBench ρ p - quadHamiltonianSlice A g r γ γBench ρ pOpt =
      -(1 / 2 : ℝ) * γ * (1 - γ) * ((p - pOpt) ⬝ᵥ A.mulVec (p - pOpt)) +
        (1 - γ) * ((p - pOpt) ⬝ᵥ (fun i ↦ (g i - r) -
          (∑ j : Fin k, γBench j * A.mulVec (ρ j) i) - γ * A.mulVec pOpt i)) := by
  let w : Fin N → ℝ := fun i ↦ ∑ j : Fin k, γBench j * ρ j i
  have hAw (i : Fin N) : A.mulVec w i = ∑ j : Fin k, γBench j * A.mulVec (ρ j) i := by
    simp only [Matrix.mulVec, dotProduct, w, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hv_expand (q : Fin N → ℝ) :
      quadDiffSlice A γ γBench ρ q =
        (1 - γ) ^ 2 * (q ⬝ᵥ A.mulVec q) - 2 * (1 - γ) * (q ⬝ᵥ A.mulVec w) + (w ⬝ᵥ A.mulVec w) := by
    have hv_eq : quadDiffVecSlice γ γBench ρ q = (1 - γ) • q - w := by
      ext i; simp [w]
    rw [quadDiffSlice_def, hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      sub_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct,
      smul_dotProduct, dotProduct_mulVec_symm hSymm w q]
    simp only [smul_eq_mul]
    ring
  have hQuad_expand (q : Fin N → ℝ) :
      quadHamiltonianSlice A g r γ γBench ρ q =
        -(1 / 2 : ℝ) * γ * (1 - γ) * (q ⬝ᵥ A.mulVec q) +
          (1 - γ) * ((q ⬝ᵥ (fun i ↦ g i - r)) - (q ⬝ᵥ A.mulVec w)) +
          ((1 - γ) * r - ∑ j : Fin k, γBench j *
            (ρ j ⬝ᵥ g + (1 - ∑ i : Fin N, ρ j i) * r - (1 / 2 : ℝ) * (ρ j ⬝ᵥ A.mulVec (ρ j))) +
            (1 / 2 : ℝ) * (w ⬝ᵥ A.mulVec w)) := by
    rw [quadHamiltonianSlice_def, quadDriftSlice_def, hv_expand q]
    have hdot_gr : q ⬝ᵥ (fun i ↦ g i - r) = q ⬝ᵥ g - (∑ i : Fin N, q i) * r := by
      simp [dotProduct, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hdot_gr]
    ring
  rw [hQuad_expand p, hQuad_expand pOpt]
  have hdiff_quad :
      (p ⬝ᵥ A.mulVec p) - (pOpt ⬝ᵥ A.mulVec pOpt) =
        ((p - pOpt) ⬝ᵥ A.mulVec (p - pOpt)) + 2 * ((p - pOpt) ⬝ᵥ A.mulVec pOpt) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_mulVec_symm hSymm pOpt p]
    ring
  have hlin1 : (p ⬝ᵥ (fun i ↦ g i - r)) - (pOpt ⬝ᵥ (fun i ↦ g i - r)) =
      (p - pOpt) ⬝ᵥ (fun i ↦ g i - r) := by
    rw [sub_dotProduct]
  have hlin2 : (p ⬝ᵥ A.mulVec w) - (pOpt ⬝ᵥ A.mulVec w) = (p - pOpt) ⬝ᵥ A.mulVec w := by
    rw [sub_dotProduct]
  have hlin3 :
      (p - pOpt) ⬝ᵥ (fun i ↦ (g i - r) -
          (∑ j : Fin k, γBench j * A.mulVec (ρ j) i) - γ * A.mulVec pOpt i) =
        ((p - pOpt) ⬝ᵥ (fun i ↦ g i - r)) - ((p - pOpt) ⬝ᵥ A.mulVec w) -
          γ * ((p - pOpt) ⬝ᵥ A.mulVec pOpt) := by
    simp only [dotProduct, hAw, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [mul_comm _ r, mul_left_comm _ γ]
  rw [hlin3]
  linear_combination (-(1 / 2 : ℝ) * γ * (1 - γ)) * hdiff_quad + (1 - γ) * hlin1 - (1 - γ) * hlin2

/-- When `p - pOpt` is orthogonal to the Lagrangian gradient residual
`g - r • 1 - ∑ j, γ_j A ρ_j - γ A pOpt`, `H(p) - H(pOpt)` reduces purely to the negative
definite quadratic form in `p - pOpt`. -/
theorem quadHamiltonianSlice_sub_of_linear_orth {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) (g : Fin N → ℝ) (r γ : ℝ) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → Fin N → ℝ) (p pOpt : Fin N → ℝ)
    (hOrth : (p - pOpt) ⬝ᵥ (fun i ↦ (g i - r) -
      (∑ j : Fin k, γBench j * A.mulVec (ρ j) i) - γ * A.mulVec pOpt i) = 0) :
    quadHamiltonianSlice A g r γ γBench ρ p =
      quadHamiltonianSlice A g r γ γBench ρ pOpt -
        (1 / 2 : ℝ) * γ * (1 - γ) * ((p - pOpt) ⬝ᵥ A.mulVec (p - pOpt)) := by
  have h := quadHamiltonianSlice_sub_eq hSymm g r γ γBench ρ p pOpt
  rw [hOrth, mul_zero, add_zero] at h
  linarith

/-- Non-strict pointwise optimality of `pOpt` under the Lagrangian orthogonality condition when
`0 ≤ γ ≤ 1` and `A` is positive definite. -/
theorem quadHamiltonianSlice_le_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (g : Fin N → ℝ) (r γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → Fin N → ℝ) (p pOpt : Fin N → ℝ)
    (hOrth : (p - pOpt) ⬝ᵥ (fun i ↦ (g i - r) -
      (∑ j : Fin k, γBench j * A.mulVec (ρ j) i) - γ * A.mulVec pOpt i) = 0) :
    quadHamiltonianSlice A g r γ γBench ρ p ≤ quadHamiltonianSlice A g r γ γBench ρ pOpt := by
  rw [quadHamiltonianSlice_sub_of_linear_orth (isSymm_of_posDef hA) g r γ γBench ρ p pOpt hOrth]
  have hquad : 0 ≤ (p - pOpt) ⬝ᵥ A.mulVec (p - pOpt) := hA.posSemidef.dotProduct_mulVec_nonneg _
  have hcoeff : 0 ≤ (1 / 2 : ℝ) * γ * (1 - γ) := by
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
    positivity
  linarith [mul_nonneg hcoeff hquad]

/-- Strict pointwise suboptimality of `p ≠ pOpt` under the Lagrangian orthogonality condition when
`0 < γ < 1` and `A` is positive definite. -/
theorem quadHamiltonianSlice_lt_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef)
    (g : Fin N → ℝ) (r γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) {k : ℕ} (γBench : Fin k → ℝ)
    (ρ : Fin k → Fin N → ℝ) {p pOpt : Fin N → ℝ} (hne : p ≠ pOpt)
    (hOrth : (p - pOpt) ⬝ᵥ (fun i ↦ (g i - r) -
      (∑ j : Fin k, γBench j * A.mulVec (ρ j) i) - γ * A.mulVec pOpt i) = 0) :
    quadHamiltonianSlice A g r γ γBench ρ p < quadHamiltonianSlice A g r γ γBench ρ pOpt := by
  rw [quadHamiltonianSlice_sub_of_linear_orth (isSymm_of_posDef hA) g r γ γBench ρ p pOpt hOrth]
  have hquad : 0 < (p - pOpt) ⬝ᵥ A.mulVec (p - pOpt) :=
    hA.dotProduct_mulVec_pos (sub_ne_zero.mpr hne)
  have hcoeff : 0 < (1 / 2 : ℝ) * γ * (1 - γ) := by
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  linarith [mul_pos hcoeff hquad]

end QuadraticHamiltonian

/-! ### 2. Time-Indexed Market Hamiltonian and Optimal Unconstrained Portfolio -/

section MarketHamiltonian

/-- Time-indexed log-utility drift term $F(s, \mathbf{p})$ for a `ContinuousMarket`. -/
def terminalDriftTerm {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) : ℝ :=
  quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench (fun j ↦ ρ j s) p

/-- Definitional formula for `terminalDriftTerm`. -/
@[simp, grind =]
theorem terminalDriftTerm_apply {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) :
    terminalDriftTerm mkt γ γBench ρ s p =
      quadDriftSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench (fun j ↦ ρ j s) p := by rfl

/-- Time-indexed Girsanov diffusion weight vector $\mathbf{v}(s, \mathbf{p})$. -/
def terminalDiffVector {k N : ℕ} (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) : Fin N → ℝ :=
  quadDiffVecSlice γ γBench (fun j ↦ ρ j s) p

/-- Pointwise evaluation of `terminalDiffVector`. -/
@[simp, grind =]
theorem terminalDiffVector_apply {k N : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    (ρ : Fin k → ℝ≥0 → Fin N → ℝ) (s : ℝ≥0) (p : Fin N → ℝ) (i : Fin N) :
    terminalDiffVector γ γBench ρ s p i = (1 - γ) * p i - ∑ j : Fin k, γBench j * ρ j s i := by
  rfl

/-- Time-indexed quadratic variation rate $G(s, \mathbf{p})$. -/
def terminalDiffTerm {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) : ℝ :=
  quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) p

/-- Definitional formula for `terminalDiffTerm`. -/
@[simp, grind =]
theorem terminalDiffTerm_apply {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) :
    terminalDiffTerm mkt γ γBench ρ s p =
      quadDiffSlice (mkt.cov s) γ γBench (fun j ↦ ρ j s) p := by rfl

/-- Time-indexed Girsanov Hamiltonian $H(s, \mathbf{p}) = F(s, \mathbf{p}) +
\frac{1}{2} G(s, \mathbf{p})$. -/
def terminalHamiltonian {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) : ℝ :=
  quadHamiltonianSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench (fun j ↦ ρ j s) p

/-- Definitional formula for `terminalHamiltonian`. -/
@[simp, grind =]
theorem terminalHamiltonian_apply {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) :
    terminalHamiltonian mkt γ γBench ρ s p =
      quadHamiltonianSlice (mkt.cov s) (mkt.drift s) (mkt.rate s) γ γBench (fun j ↦ ρ j s) p :=
  by rfl

/-- Explicit optimal portfolio from Theorem 1:
$\pi^*(s) = \frac{1}{\gamma}\mathbf{A}^{-1}(s)[\mathbf{g}(s) - r(s)\mathbf{1}]
- \frac{1}{\gamma}\sum_{j=1}^k \gamma_j \rho_j(s)$. -/
def optimalTerminalPortfolio {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (i : Fin N) : ℝ :=
  (1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
    (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i

/-- Definitional formula for `optimalTerminalPortfolio`. -/
theorem optimalTerminalPortfolio_def {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ) :
    optimalTerminalPortfolio mkt γ γBench ρ = fun s i ↦
      (1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
        (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i := by rfl

/-- Pointwise evaluation of `optimalTerminalPortfolio`. -/
@[simp, grind =]
theorem optimalTerminalPortfolio_apply {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    (γ : ℝ) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (i : Fin N) :
    optimalTerminalPortfolio mkt γ γBench ρ s i =
      (1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
        (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i := by rfl

/-- Uniform entrywise bound on `(mkt.cov s)⁻¹` from uniform ellipticity. -/
theorem abs_inv_cov_entry_le {N M : ℕ} (mkt : ContinuousMarket N M) (s : ℝ≥0) (i l : Fin N) :
    |(mkt.cov s)⁻¹ i l| ≤ mkt.ellipticityConst⁻¹ := by
  let e : Fin N → ℝ := Pi.single l 1
  have hle := dotProduct_self_inv_mulVec_le (mkt.cov_isSymm s) mkt.ellipticityConst_pos
    (fun x ↦ by rw [ContinuousMarket.cov_def]; exact mkt.uniformElliptic s x) e
  have hmul_eq : (mkt.cov s)⁻¹.mulVec e i = (mkt.cov s)⁻¹ i l := by
    simp [Matrix.mulVec, dotProduct, e, Pi.single_apply]
  have hy_sq : ((mkt.cov s)⁻¹ i l) ^ 2 ≤ ((mkt.cov s)⁻¹.mulVec e) ⬝ᵥ ((mkt.cov s)⁻¹.mulVec e) := by
    have hsingle := Finset.single_le_sum
      (f := fun m : Fin N ↦ (mkt.cov s)⁻¹.mulVec e m * (mkt.cov s)⁻¹.mulVec e m)
      (fun m _ ↦ mul_self_nonneg _) (Finset.mem_univ i)
    simpa [dotProduct, sq, hmul_eq] using hsingle
  have hee : e ⬝ᵥ e = 1 := by simp [dotProduct, e, Pi.single_apply]
  rw [hee, mul_one] at hle
  have hsq : ((mkt.cov s)⁻¹ i l) ^ 2 ≤ (mkt.ellipticityConst⁻¹) ^ 2 := hy_sq.trans hle
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (inv_nonneg.mpr mkt.ellipticityConst_pos.le)]
  exact Real.sqrt_le_sqrt hsq

/-- `optimalTerminalPortfolio` is a deterministic bounded portfolio whenever all benchmark
portfolios `ρ j` are deterministic and bounded. -/
theorem isDeterministicBoundedPortfolio_optimalTerminalPortfolio {N M : ℕ}
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j)) :
    IsDeterministicBoundedPortfolio N (optimalTerminalPortfolio mkt γ γBench ρ) := by
  rw [isDeterministicBoundedPortfolio_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hinv : Measurable (fun s ↦ (mkt.cov s)⁻¹) :=
      measurable_inv_of_posDef mkt.measurable_cov mkt.cov_posDef
    have hmul : Measurable (fun s ↦
        ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i) := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_fun_sum Finset.univ fun l _ ↦
        ((measurable_pi_apply l).comp ((measurable_pi_apply i).comp hinv)).mul
          (((measurable_pi_apply l).comp mkt.measurable_drift).sub mkt.measurable_rate)
    have hbench : Measurable (fun s ↦ ∑ j : Fin k, γBench j * ρ j s i) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).1 i).const_mul (γBench j)
    exact (hmul.const_mul (1 / γ)).sub (hbench.const_mul (1 / γ))
  · obtain ⟨Cg, hCg⟩ := mkt.bounded_drift
    obtain ⟨Cr, hCr⟩ := mkt.bounded_rate
    choose Cρ hCρ using fun j : Fin k ↦ ((isDeterministicBoundedPortfolio_iff _ _).mp (hρ j)).2
    let Cg' := max 0 Cg
    let Cr' := max 0 Cr
    let Cρ' := fun j : Fin k ↦ max 0 (Cρ j)
    let C : ℝ := |1 / γ| * ((N : ℝ) * (mkt.ellipticityConst⁻¹ * (Cg' + Cr'))) +
      |1 / γ| * ∑ j : Fin k, |γBench j| * Cρ' j
    refine ⟨C, fun s i ↦ ?_⟩
    rw [optimalTerminalPortfolio_apply]
    have h1 : |∑ l : Fin N, (mkt.cov s)⁻¹ i l * (mkt.drift s l - mkt.rate s)| ≤
        (N : ℝ) * (mkt.ellipticityConst⁻¹ * (Cg' + Cr')) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ l : Fin N, |(mkt.cov s)⁻¹ i l * (mkt.drift s l - mkt.rate s)|
          ≤ ∑ _l : Fin N, mkt.ellipticityConst⁻¹ * (Cg' + Cr') := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul]
            have hgr : |mkt.drift s l - mkt.rate s| ≤ Cg' + Cr' :=
              (abs_sub _ _).trans
                (add_le_add ((hCg s l).trans (le_max_right 0 Cg))
                  ((hCr s).trans (le_max_right 0 Cr)))
            exact mul_le_mul (abs_inv_cov_entry_le mkt s i l) hgr (abs_nonneg _)
              (inv_nonneg.mpr mkt.ellipticityConst_pos.le)
        _ = (N : ℝ) * (mkt.ellipticityConst⁻¹ * (Cg' + Cr')) := by simp
    have h2 : |∑ j : Fin k, γBench j * ρ j s i| ≤ ∑ j : Fin k, |γBench j| * Cρ' j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((hCρ j s i).trans (le_max_right 0 (Cρ j))) (abs_nonneg _)
    calc |(1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i -
          (1 / γ) * ∑ j : Fin k, γBench j * ρ j s i|
        ≤ |(1 / γ) * ((mkt.cov s)⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) i| +
          |(1 / γ) * ∑ j : Fin k, γBench j * ρ j s i| := abs_sub _ _
      _ = |1 / γ| * |∑ l : Fin N, (mkt.cov s)⁻¹ i l * (mkt.drift s l - mkt.rate s)| +
          |1 / γ| * |∑ j : Fin k, γBench j * ρ j s i| := by
          simp [Matrix.mulVec, dotProduct, abs_mul]
      _ ≤ |1 / γ| * ((N : ℝ) * (mkt.ellipticityConst⁻¹ * (Cg' + Cr'))) +
          |1 / γ| * ∑ j : Fin k, |γBench j| * Cρ' j := by
          gcongr

/-- The optimal terminal portfolio lifted to an arbitrary filtration `ℱ` is a bounded portfolio. -/
theorem isBoundedPortfolio_optimalTerminalPortfolio {N M : ℕ}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ)
    (mkt : ContinuousMarket N M) {k : ℕ} (γ : ℝ) (γBench : Fin k → ℝ)
    {ρ : Fin k → ℝ≥0 → Fin N → ℝ} (hρ : ∀ j : Fin k, IsDeterministicBoundedPortfolio N (ρ j)) :
    IsBoundedPortfolio ℱ N (fun s (_ : Ω) ↦ optimalTerminalPortfolio mkt γ γBench ρ s) :=
  (isDeterministicBoundedPortfolio_optimalTerminalPortfolio mkt γ γBench hρ).isBoundedPortfolio ℱ

/-- Pointwise Lagrangian equation for `optimalTerminalPortfolio`: for any `p : Fin N → ℝ`,
`p - optimalTerminalPortfolio mkt γ γBench ρ s` is orthogonal to the unconstrained Lagrangian
gradient residual. -/
theorem optimalTerminalPortfolio_orth {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    {γ : ℝ} (hγ : γ ≠ 0) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) :
    (p - optimalTerminalPortfolio mkt γ γBench ρ s) ⬝ᵥ (fun i ↦ (mkt.drift s i - mkt.rate s) -
      (∑ j : Fin k, γBench j * (mkt.cov s).mulVec (ρ j s) i) -
      γ * (mkt.cov s).mulVec (optimalTerminalPortfolio mkt γ γBench ρ s) i) = 0 := by
  let A : Matrix (Fin N) (Fin N) ℝ := mkt.cov s
  have hunit : IsUnit A.det := isUnit_det_of_posDef (mkt.cov_posDef s)
  have hopt_vec : optimalTerminalPortfolio mkt γ γBench ρ s =
      (1 / γ) • A⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s) -
        (1 / γ) • (fun i ↦ ∑ j : Fin k, γBench j * ρ j s i) := by
    ext i; simp [A]
  have hA_inv : A.mulVec (A⁻¹.mulVec (fun l ↦ mkt.drift s l - mkt.rate s)) =
      fun l ↦ mkt.drift s l - mkt.rate s := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hunit, Matrix.one_mulVec]
  have hA_bench : A.mulVec (fun i ↦ ∑ j : Fin k, γBench j * ρ j s i) =
      fun i ↦ ∑ j : Fin k, γBench j * A.mulVec (ρ j s) i := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hres : (fun i ↦ (mkt.drift s i - mkt.rate s) -
      (∑ j : Fin k, γBench j * A.mulVec (ρ j s) i) -
      γ * A.mulVec (optimalTerminalPortfolio mkt γ γBench ρ s) i) = 0 := by
    rw [hopt_vec, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hA_inv, hA_bench]
    ext i
    simp only [Pi.zero_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  simp [A, hres]

/-- Pointwise Hamiltonian optimality of `optimalTerminalPortfolio` for `0 < γ < 1`. -/
theorem terminalHamiltonian_le_optimal {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) (p : Fin N → ℝ) :
    terminalHamiltonian mkt γ γBench ρ s p ≤
      terminalHamiltonian mkt γ γBench ρ s (optimalTerminalPortfolio mkt γ γBench ρ s) :=
  quadHamiltonianSlice_le_of_posDef (mkt.cov_posDef s) (mkt.drift s) (mkt.rate s) γ hγ0.le hγ1.le
    γBench (fun j ↦ ρ j s) p (optimalTerminalPortfolio mkt γ γBench ρ s)
    (optimalTerminalPortfolio_orth mkt hγ0.ne' γBench ρ s p)

/-- Strict pointwise suboptimality of any `p ≠ optimalTerminalPortfolio mkt γ γBench ρ s` for
`0 < γ < 1`. -/
theorem terminalHamiltonian_lt_optimal {N M : ℕ} (mkt : ContinuousMarket N M) {k : ℕ}
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (γBench : Fin k → ℝ) (ρ : Fin k → ℝ≥0 → Fin N → ℝ)
    (s : ℝ≥0) {p : Fin N → ℝ} (hne : p ≠ optimalTerminalPortfolio mkt γ γBench ρ s) :
    terminalHamiltonian mkt γ γBench ρ s p <
      terminalHamiltonian mkt γ γBench ρ s (optimalTerminalPortfolio mkt γ γBench ρ s) :=
  quadHamiltonianSlice_lt_of_posDef (mkt.cov_posDef s) (mkt.drift s) (mkt.rate s) γ hγ0 hγ1
    γBench (fun j ↦ ρ j s) hne (optimalTerminalPortfolio_orth mkt hγ0.ne' γBench ρ s p)

end MarketHamiltonian

end Papers.arxiv_2105_08139

end
