module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viktoriya Petrakova, Olga Krivorotko,
   "Mean field game for modeling of COVID-19 spread", arXiv:2112.12313 (v1),
   https://arxiv.org/abs/2112.12313, DOI: https://doi.org/10.1016/j.jmaa.2022.126271. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_12313.ContinuousMFG
public import Papers.arxiv_2112_12313.ShaydurovMatrix

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Fokker–Planck–Kolmogorov SIRC Scheme, Conservation, Positivity, and $L^1$ Stability

Lean 4 formalization (under standard Lean axioms) of the Shaydurov advection-diffusion operator
split, the coupled four-compartment discrete FPK-SIRC finite-difference scheme, discrete total
population mass conservation, positivity analysis, discrete $L^1(0, 1)$ a priori stability bounds,
and the full three-period Novosibirsk regional COVID-19 dataset from Petrakova and Krivorotko,
*Mean field game for modeling of COVID-19 spread*
(`ArticleMFG_COVID.tex`, Section 4.1 and Sections 4.4–4.5).

## Main declarations

- **Split (Eqs. (31)–(33), line 466)**: `advectionSplitRHS`, `diffusionSplitRHS`,
  `advectionSplitRHS_add_diffusionSplitRHS`, `advectionSplit_eq_iff_mfgSIRCPDEResidual_eq_zero`.
- **Scheme (Eqs. (38)–(43))**: `SatisfiesDiscCFL`,
  `SatisfiesDiscZeroBoundaryControl`, `discSIRCReaction`, `sum_discSIRCReaction`,
  `IsDiscFPKSIRCSolution`, `discSpaceTimeRHS`, `isDiscFPKSIRCSolution_iff_spaceTimeMatrix`,
  `solveDiscFPKSIRC`, `isDiscFPKSIRCSolution_solveDiscFPKSIRC`,
  `eq_solveDiscFPKSIRC_of_isDiscFPKSIRCSolution`, `existsUnique_isDiscFPKSIRCSolution`.
- **Conservation (Eqs. (44)–(45), Remark 2)**:
  `IsDiscFPKSIRCSolution.sum_totalMass_eq_initial`,
  `IsDiscFPKSIRCSolution.integral_reconSpace_sum_eq_initial`,
  `IsDiscFPKSIRCSolution.sum_gridL1Norm_eq_initial`, `exists_shaydurovGamma_cell_sum_ne_inv_tau`.
- **Positivity (Proposition 1)**: `exists_discFPKSIRC_neg_of_cfl_only`,
  `shaydurovGamma2_ge_one_div_two_tau`, `IsDiscFPKSIRCSolution.nonneg_succ_of_step_bound`,
  `IsDiscFPKSIRCSolution.nonneg_of_apriori_cfl`.
- **$L^1$ stability (Proposition 2)**: `exists_discFPKSIRC_violates_L1_bound_without_cfl`,
  `exists_discFPKSIRC_violates_L1_bound_without_zero_boundary`,
  `gridL1Norm_le_of_shaydurov_linear_step`, `IsDiscFPKSIRCSolution.gridL1Norm_le`,
  `IsDiscFPKSIRCSolution.sup_gridL1Norm_le`, `IsDiscFPKSIRCSolution.sup_gridL1Norm_le_all`.
- **Novosibirsk dataset & benchmark (Sections 4.4–4.5)**: `novosibirskBetaPeriod2`..
  `novosibirskEpsPeriod3`, `novosibirskInitPropPeriod3`, `novosibirskInitDensityCase2`,
  `novosibirskInitDensityCase3`, `novosibirskDiscFPK_benchmark`.

## Source correspondence

- Section 4.1 (Eqs. (31)–(46), Remarks 1–2, Propositions 1–2) and Sections 4.4–4.5 (Cases (1)–(3)).

## Formalization Notes

1. **Extraneous `= 0` in Eq. (32)**: $f_1^C$ ends with a spurious `= 0`; `advectionSplitRHS`
   records the intended expression satisfying $f_1^i + f_2^i = 0$ and matching Eq. (8).
2. **Unshifted index in Eq. (45)**: the same-cell weight sum fails `= 1/\tau`
   (`exists_shaydurovGamma_cell_sum_ne_inv_tau`); conservation uses `shaydurovGamma_shifted_sum`.
3. **Omitted reaction step bound in Proposition 1**: Eq. (43) alone allows negative values
   (`exists_discFPKSIRC_neg_of_cfl_only`); repaired in `nonneg_of_apriori_cfl`.
4. **Omitted CFL/boundary hypotheses and sign assumption in Proposition 2**: disproved without CFL
   or zero boundary drift (`exists_discFPKSIRC_violates_L1_bound_without_cfl`,
   `exists_discFPKSIRC_violates_L1_bound_without_zero_boundary`) and repaired via `|u_0|`, `|f_k|`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2112_12313

/-! ### 1. Continuous Advection-Diffusion Operator Split -/

/-- Advection-part right-hand side $f_1^i(t, x)$ of the operator-split MFG-SIRC equation. -/
noncomputable def advectionSplitRHS (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  sircReaction β μ ε γ δ (fun l ↦ m l t x) i + (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x
/-- Diffusion-part right-hand side $f_2^i(t, x) = -f_1^i(t, x)$ of the split MFG-SIRC equation. -/
noncomputable def diffusionSplitRHS (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  -sircReaction β μ ε γ δ (fun l ↦ m l t x) i - (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x
theorem advectionSplitRHS_def (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    advectionSplitRHS β μ ε γ δ σ m i t x = sircReaction β μ ε γ δ (fun l ↦ m l t x) i +
      (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x := by rfl
theorem diffusionSplitRHS_def (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    diffusionSplitRHS β μ ε γ δ σ m i t x = -sircReaction β μ ε γ δ (fun l ↦ m l t x) i -
      (σ i) ^ 2 / 2 * deriv (deriv (fun y ↦ m i t y)) x := by rfl
@[simp, grind =] theorem advectionSplitRHS_S (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : advectionSplitRHS β μ ε γ δ σ m .S t x =
      -β * m .S t x * m .I t x + μ * m .C t x + (σ .S) ^ 2 / 2 * deriv (deriv (m .S t)) x := by
  rw [advectionSplitRHS_def, sircReaction_S]
@[simp, grind =] theorem advectionSplitRHS_I (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : advectionSplitRHS β μ ε γ δ σ m .I t x =
      β * m .S t x * m .I t x + ε * β * m .C t x * m .I t x - γ * m .I t x +
        (σ .I) ^ 2 / 2 * deriv (deriv (m .I t)) x := by rw [advectionSplitRHS_def, sircReaction_I]
@[simp, grind =] theorem advectionSplitRHS_R (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : advectionSplitRHS β μ ε γ δ σ m .R t x =
      (1 - ε) * β * m .C t x * m .I t x + γ * m .I t x - δ * m .R t x +
        (σ .R) ^ 2 / 2 * deriv (deriv (m .R t)) x := by rw [advectionSplitRHS_def, sircReaction_R]
@[simp, grind =] theorem advectionSplitRHS_C (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : advectionSplitRHS β μ ε γ δ σ m .C t x =
      δ * m .R t x - β * m .C t x * m .I t x - μ * m .C t x +
        (σ .C) ^ 2 / 2 * deriv (deriv (m .C t)) x := by rw [advectionSplitRHS_def, sircReaction_C]
@[simp, grind =] theorem diffusionSplitRHS_S (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : diffusionSplitRHS β μ ε γ δ σ m .S t x =
      β * m .S t x * m .I t x - μ * m .C t x - (σ .S) ^ 2 / 2 * deriv (deriv (m .S t)) x := by
  rw [diffusionSplitRHS_def, sircReaction_S]; ring
@[simp, grind =] theorem diffusionSplitRHS_I (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : diffusionSplitRHS β μ ε γ δ σ m .I t x =
      -β * m .S t x * m .I t x - ε * β * m .C t x * m .I t x + γ * m .I t x -
        (σ .I) ^ 2 / 2 * deriv (deriv (m .I t)) x := by
  rw [diffusionSplitRHS_def, sircReaction_I]; ring
@[simp, grind =] theorem diffusionSplitRHS_R (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : diffusionSplitRHS β μ ε γ δ σ m .R t x =
      -(1 - ε) * β * m .C t x * m .I t x - γ * m .I t x + δ * m .R t x -
        (σ .R) ^ 2 / 2 * deriv (deriv (m .R t)) x := by
  rw [diffusionSplitRHS_def, sircReaction_R]; ring
@[simp, grind =] theorem diffusionSplitRHS_C (β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → ℝ → ℝ → ℝ) (t x : ℝ) : diffusionSplitRHS β μ ε γ δ σ m .C t x =
      -δ * m .R t x + β * m .C t x * m .I t x + μ * m .C t x -
        (σ .C) ^ 2 / 2 * deriv (deriv (m .C t)) x := by
  rw [diffusionSplitRHS_def, sircReaction_C]; ring
/-- Pointwise cancellation identity $f_1^i(t, x) + f_2^i(t, x) = 0$. -/
@[simp, grind =] theorem advectionSplitRHS_add_diffusionSplitRHS (β μ ε γ δ : ℝ)
    (σ : SIRCCompartment → ℝ) (m : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    advectionSplitRHS β μ ε γ δ σ m i t x + diffusionSplitRHS β μ ε γ δ σ m i t x = 0 := by
  rw [advectionSplitRHS_def, diffusionSplitRHS_def]; ring
/-- Pointwise equivalence between $\partial_t m_i + \partial_x (m_i \alpha_i) = f_1^i(t, x)$ and
vanishing of `mfgSIRCPDEResidual`. -/
theorem advectionSplit_eq_iff_mfgSIRCPDEResidual_eq_zero (β μ ε γ δ : ℝ)
    (σ : SIRCCompartment → ℝ) (m α : SIRCCompartment → ℝ → ℝ → ℝ) (i : SIRCCompartment) (t x : ℝ) :
    deriv (fun s ↦ m i s x) t + deriv (fun y ↦ m i t y * α i t y) x =
        advectionSplitRHS β μ ε γ δ σ m i t x ↔ mfgSIRCPDEResidual β μ ε γ δ σ m α i t x = 0 := by
  rw [advectionSplitRHS_def, mfgSIRCPDEResidual_def]; constructor <;> intro h <;> linarith

/-! ### 2. Discrete CFL, Boundary Control, and Coupled FPK-SIRC Scheme -/

/-- Discrete Shaydurov CFL and M-matrix condition requiring $h^2 \le 4 \tau \sigma_i^2$ and
$\tau |\alpha_{k,r}^i| \le h / 4$ across all compartments, active steps, and interfaces. -/
def SatisfiesDiscCFL (T : ℝ) (M N : ℕ) (σ : SIRCCompartment → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : Prop :=
  (∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) ∧
    (∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
      timeStep T M * |α i k.succ r| ≤ spaceStep N / 4)
theorem satisfiesDiscCFL_def (T : ℝ) (M N : ℕ) (σ : SIRCCompartment → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : SatisfiesDiscCFL T M N σ α =
      ((∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) ∧
        (∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
          timeStep T M * |α i k.succ r| ≤ spaceStep N / 4)) := by rfl
@[simp, grind =] theorem satisfiesDiscCFL_iff {T : ℝ} {M N : ℕ} {σ : SIRCCompartment → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ} : SatisfiesDiscCFL T M N σ α ↔
      (∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2) ∧
        (∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)),
          timeStep T M * |α i k.succ r| ≤ spaceStep N / 4) := Iff.rfl
/-- Homogeneous Dirichlet boundary condition $\alpha_{k,0}^i = \alpha_{k,N}^i = 0$. -/
def SatisfiesDiscZeroBoundaryControl {M N : ℕ}
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : Prop :=
  ∀ (i : SIRCCompartment) (k : Fin (M + 1)), α i k 0 = 0 ∧ α i k (Fin.last N) = 0
theorem satisfiesDiscZeroBoundaryControl_def {M N : ℕ}
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : SatisfiesDiscZeroBoundaryControl α =
      (∀ (i : SIRCCompartment) (k : Fin (M + 1)), α i k 0 = 0 ∧ α i k (Fin.last N) = 0) := by rfl
@[simp, grind =] theorem satisfiesDiscZeroBoundaryControl_iff {M N : ℕ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ} : SatisfiesDiscZeroBoundaryControl α ↔
      ∀ (i : SIRCCompartment) (k : Fin (M + 1)), α i k 0 = 0 ∧ α i k (Fin.last N) = 0 := Iff.rfl
/-- The identically zero discrete interface control satisfies homogeneous boundary conditions. -/
theorem satisfiesDiscZeroBoundaryControl_zero (M N : ℕ) :
    SatisfiesDiscZeroBoundaryControl (0 : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :=
  fun _ _ ↦ ⟨rfl, rfl⟩
/-- Cellwise discrete SIRC reaction vector field $f_{k-1,j+1/2}^{i,h}$ on spatial grid profiles. -/
def discSIRCReaction (β μ ε γ δ : ℝ) {N : ℕ} (u : SIRCCompartment → Fin N → ℝ)
    (i : SIRCCompartment) (j : Fin N) : ℝ := sircReaction β μ ε γ δ (fun l ↦ u l j) i
theorem discSIRCReaction_def (β μ ε γ δ : ℝ) {N : ℕ} (u : SIRCCompartment → Fin N → ℝ)
    (i : SIRCCompartment) (j : Fin N) :
    discSIRCReaction β μ ε γ δ u i j = sircReaction β μ ε γ δ (fun l ↦ u l j) i := by rfl
@[simp, grind =] theorem discSIRCReaction_S (β μ ε γ δ : ℝ) {N : ℕ}
    (u : SIRCCompartment → Fin N → ℝ) (j : Fin N) : discSIRCReaction β μ ε γ δ u .S j =
      -β * u .S j * u .I j + μ * u .C j := by rw [discSIRCReaction_def, sircReaction_S]
@[simp, grind =] theorem discSIRCReaction_I (β μ ε γ δ : ℝ) {N : ℕ}
    (u : SIRCCompartment → Fin N → ℝ) (j : Fin N) : discSIRCReaction β μ ε γ δ u .I j =
      β * u .S j * u .I j + ε * β * u .C j * u .I j - γ * u .I j := by
  rw [discSIRCReaction_def, sircReaction_I]
@[simp, grind =] theorem discSIRCReaction_R (β μ ε γ δ : ℝ) {N : ℕ}
    (u : SIRCCompartment → Fin N → ℝ) (j : Fin N) : discSIRCReaction β μ ε γ δ u .R j =
      (1 - ε) * β * u .C j * u .I j + γ * u .I j - δ * u .R j := by
  rw [discSIRCReaction_def, sircReaction_R]
@[simp, grind =] theorem discSIRCReaction_C (β μ ε γ δ : ℝ) {N : ℕ}
    (u : SIRCCompartment → Fin N → ℝ) (j : Fin N) : discSIRCReaction β μ ε γ δ u .C j =
      δ * u .R j - β * u .C j * u .I j - μ * u .C j := by rw [discSIRCReaction_def, sircReaction_C]
/-- Cellwise mass-balance cancellation $\sum_i f_j^{i,h} = 0$ of `discSIRCReaction` at cell $j$. -/
theorem sum_discSIRCReaction (β μ ε γ δ : ℝ) {N : ℕ} (u : SIRCCompartment → Fin N → ℝ)
    (j : Fin N) : ∑ i : SIRCCompartment, discSIRCReaction β μ ε γ δ u i j = 0 :=
  sum_sircReaction β μ ε γ δ (fun l ↦ u l j)
/-- Coupled four-compartment discrete Shaydurov FPK-SIRC finite-difference solution predicate. -/
def IsDiscFPKSIRCSolution (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : Prop :=
  (∀ (i : SIRCCompartment) (j : Fin N), m i 0 j = m₀ i (cellCenter N (j : ℤ))) ∧
    (∀ (i : SIRCCompartment) (k : Fin M),
      shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
        shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
          discSIRCReaction β μ ε γ δ (fun l ↦ m l k.castSucc) i)
theorem isDiscFPKSIRCSolution_def (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α =
      ((∀ (i : SIRCCompartment) (j : Fin N), m i 0 j = m₀ i (cellCenter N (j : ℤ))) ∧
        (∀ (i : SIRCCompartment) (k : Fin M),
          shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
            shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
              discSIRCReaction β μ ε γ δ (fun l ↦ m l k.castSucc) i)) := by rfl
@[simp, grind =] theorem isDiscFPKSIRCSolution_iff {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero N]
    {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ} :
    IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α ↔
      (∀ (i : SIRCCompartment) (j : Fin N), m i 0 j = m₀ i (cellCenter N (j : ℤ))) ∧
        (∀ (i : SIRCCompartment) (k : Fin M),
          shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ =
            shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
              discSIRCReaction β μ ε γ δ (fun l ↦ m l k.castSucc) i) := Iff.rfl
/-- Right-hand side block vector $(\mathfrak{F}^i m_{0,\cdot}^h)_{k,j}$ of the space-time system. -/
noncomputable def discSpaceTimeRHS (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (p : Fin M × Fin N) : ℝ :=
  (if p.1.1 = 0 then (shaydurovB (timeStep T M) (spaceStep N) (α i p.1.succ) *ᵥ m i 0) p.2 else 0) +
    discSIRCReaction β μ ε γ δ (fun l ↦ m l p.1.castSucc) i p.2
theorem discSpaceTimeRHS_def (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (p : Fin M × Fin N) : discSpaceTimeRHS T β μ ε γ δ m α i p =
      (if p.1.1 = 0 then (shaydurovB (timeStep T M) (spaceStep N) (α i p.1.succ) *ᵥ m i 0) p.2
        else 0) + discSIRCReaction β μ ε γ δ (fun l ↦ m l p.1.castSucc) i p.2 := by rfl
/-- Equivalence between `IsDiscFPKSIRCSolution` and the block lower-bidiagonal space-time linear
system driven by `shaydurovSpaceTimeMatrix` and `discSpaceTimeRHS`. -/
theorem isDiscFPKSIRCSolution_iff_spaceTimeMatrix (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero M] [NeZero N]
    (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α ↔
      (∀ (i : SIRCCompartment) (j : Fin N), m i 0 j = m₀ i (cellCenter N (j : ℤ))) ∧
        (∀ i : SIRCCompartment,
          shaydurovSpaceTimeMatrix (timeStep T M) (spaceStep N) (σ i) (fun k ↦ α i k.succ) *ᵥ
            (fun p : Fin M × Fin N ↦ m i p.1.succ p.2) = discSpaceTimeRHS T β μ ε γ δ m α i) := by
  rw [isDiscFPKSIRCSolution_iff]
  suffices hpt : ∀ (i : SIRCCompartment) (k : Fin M) (j : Fin N),
      (shaydurovA (timeStep T M) (spaceStep N) (σ i) *ᵥ m i k.succ) j =
        (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ m i k.castSucc +
          discSIRCReaction β μ ε γ δ (fun l ↦ m l k.castSucc) i) j ↔
      (shaydurovSpaceTimeMatrix (timeStep T M) (spaceStep N) (σ i) (fun s ↦ α i s.succ) *ᵥ
        fun p : Fin M × Fin N ↦ m i p.1.succ p.2) (k, j) = discSpaceTimeRHS T β μ ε γ δ m α i (k, j)
    from and_congr_right fun _ ↦ ⟨fun h i ↦ funext fun ⟨k, j⟩ ↦ (hpt i k j).mp (congrFun (h i k) j),
      fun h i k ↦ funext fun j ↦ (hpt i k j).mpr (congrFun (h i) (k, j))⟩
  intro i k j; rcases k with ⟨_ | q, hk⟩ <;>
    rw [shaydurovSpaceTimeMatrix_def, discSpaceTimeRHS_def, Pi.add_apply]
  · have hk0 : (⟨0, hk⟩ : Fin M) = ⟨0, NeZero.pos M⟩ := rfl
    have hc0 : (⟨0, NeZero.pos M⟩ : Fin M).castSucc = 0 := rfl
    rw [hk0, shaydurovBlockMatrix_mulVec_zero, hc0]; simp only [↓reduceIte]
  · rw [shaydurovBlockMatrix_mulVec_succ _ _ _ hk j]
    have hs : (⟨q, Nat.lt_of_succ_lt hk⟩ : Fin M).succ = (⟨q + 1, hk⟩ : Fin M).castSucc := rfl
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, hs]; constructor <;> intro h <;> linarith
/-- Explicit forward time-marching solver for the discrete FPK-SIRC scheme. -/
noncomputable def solveDiscFPKSIRC (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) : Fin N → ℝ :=
  (Fin.induction (motive := fun _ : Fin (M + 1) ↦ SIRCCompartment → Fin N → ℝ)
    (fun l j ↦ m₀ l (cellCenter N (j : ℤ)))
    (fun s prev l ↦ (shaydurovA (timeStep T M) (spaceStep N) (σ l))⁻¹ *ᵥ
      (shaydurovB (timeStep T M) (spaceStep N) (α l s.succ) *ᵥ prev l +
        discSIRCReaction β μ ε γ δ prev l)) k) i
theorem solveDiscFPKSIRC_def (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ : SIRCCompartment → ℝ)
    (m₀ : SIRCCompartment → ℝ → ℝ) (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) : solveDiscFPKSIRC T β μ ε γ δ σ m₀ α i k =
      (Fin.induction (motive := fun _ : Fin (M + 1) ↦ SIRCCompartment → Fin N → ℝ)
        (fun l j ↦ m₀ l (cellCenter N (j : ℤ)))
        (fun s prev l ↦ (shaydurovA (timeStep T M) (spaceStep N) (σ l))⁻¹ *ᵥ
          (shaydurovB (timeStep T M) (spaceStep N) (α l s.succ) *ᵥ prev l +
            discSIRCReaction β μ ε γ δ prev l)) k) i := by rfl
@[simp, grind =] theorem solveDiscFPKSIRC_zero (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) (i : SIRCCompartment) (j : Fin N) :
    solveDiscFPKSIRC T β μ ε γ δ σ m₀ α i 0 j = m₀ i (cellCenter N (j : ℤ)) := by
  simp only [solveDiscFPKSIRC_def, Fin.induction_zero]
@[simp, grind =] theorem solveDiscFPKSIRC_succ (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) (i : SIRCCompartment) (k : Fin M) :
    solveDiscFPKSIRC T β μ ε γ δ σ m₀ α i k.succ =
      (shaydurovA (timeStep T M) (spaceStep N) (σ i))⁻¹ *ᵥ
        (shaydurovB (timeStep T M) (spaceStep N) (α i k.succ) *ᵥ
            solveDiscFPKSIRC T β μ ε γ δ σ m₀ α i k.castSucc +
          discSIRCReaction β μ ε γ δ
            (fun l ↦ solveDiscFPKSIRC T β μ ε γ δ σ m₀ α l k.castSucc) i) := by
  simp only [solveDiscFPKSIRC_def, Fin.induction_succ]
private lemma timeStep_pos_of_pos {T : ℝ} (hT : 0 < T) (M : ℕ) [NeZero M] : 0 < timeStep T M := by
  rw [timeStep_def]; exact div_pos hT (Nat.cast_pos.mpr (NeZero.pos M))
private lemma isUnit_det_shaydurovA_of_cfl {T : ℝ} (hT : 0 < T) {M N : ℕ} [NeZero M] [NeZero N]
    {σ : ℝ} (hcfl : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ ^ 2) :
    IsUnit (shaydurovA (N := N) (timeStep T M) (spaceStep N) σ).det :=
  isUnit_iff_ne_zero.mpr
    (isNonsingularMMatrix_shaydurovA (timeStep_pos_of_pos hT M) (spaceStep_pos N) hcfl).det_ne_zero
/-- Under `0 < T` and `h^2 ≤ 4 τ σ_i^2`, `solveDiscFPKSIRC` satisfies `IsDiscFPKSIRCSolution`. -/
theorem isDiscFPKSIRCSolution_solveDiscFPKSIRC {T : ℝ} (hT : 0 < T) (β μ ε γ δ : ℝ)
    {M N : ℕ} [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ}
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    (m₀ : SIRCCompartment → ℝ → ℝ) (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ (solveDiscFPKSIRC T β μ ε γ δ σ m₀ α) α := by
  refine ⟨fun i j ↦ solveDiscFPKSIRC_zero T β μ ε γ δ σ m₀ α i j, fun i k ↦ ?_⟩
  rw [solveDiscFPKSIRC_succ, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_det_shaydurovA_of_cfl hT (hcfl_diff i)), Matrix.one_mulVec]
/-- Uniqueness of solutions to `IsDiscFPKSIRCSolution` under `0 < T` and `h^2 ≤ 4 τ σ_i^2`. -/
theorem eq_solveDiscFPKSIRC_of_isDiscFPKSIRCSolution {T β μ ε γ δ : ℝ} (hT : 0 < T)
    {M N : ℕ} [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ}
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    {m₀ : SIRCCompartment → ℝ → ℝ} {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) :
    m = solveDiscFPKSIRC T β μ ε γ δ σ m₀ α := by
  suffices hall : ∀ (k : Fin (M + 1)) (i : SIRCCompartment),
      m i k = solveDiscFPKSIRC T β μ ε γ δ σ m₀ α i k from funext fun i ↦ funext fun k ↦ hall k i
  refine Fin.induction (fun i ↦ funext fun j ↦ by rw [hm.1 i j, solveDiscFPKSIRC_zero])
    fun k ih i ↦ ?_
  have hinv := congrArg ((shaydurovA (timeStep T M) (spaceStep N) (σ i))⁻¹ *ᵥ ·) (hm.2 i k)
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_shaydurovA_of_cfl hT (hcfl_diff i)),
    Matrix.one_mulVec] at hinv
  rw [hinv, solveDiscFPKSIRC_succ, ih i, show (fun l ↦ m l k.castSucc) =
    fun l ↦ solveDiscFPKSIRC T β μ ε γ δ σ m₀ α l k.castSucc from funext ih]
/-- Unique solvability of the coupled four-compartment discrete FPK-SIRC system. -/
theorem existsUnique_isDiscFPKSIRCSolution {T : ℝ} (hT : 0 < T) (β μ ε γ δ : ℝ)
    {M N : ℕ} [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ}
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    (m₀ : SIRCCompartment → ℝ → ℝ) (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    ∃! m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ,
      IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α :=
  ⟨solveDiscFPKSIRC T β μ ε γ δ σ m₀ α,
    isDiscFPKSIRCSolution_solveDiscFPKSIRC hT β μ ε γ δ hcfl_diff m₀ α,
    fun _ hm ↦ eq_solveDiscFPKSIRC_of_isDiscFPKSIRCSolution hT hcfl_diff hm⟩

/-! ### 3. Discrete Total Population Mass Conservation -/

/-- Discrete conservation of total population mass across all four SIRC compartments under `0 < T`
and `SatisfiesDiscZeroBoundaryControl α`. -/
theorem IsDiscFPKSIRCSolution.sum_totalMass_eq_initial {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hbc : SatisfiesDiscZeroBoundaryControl α) (k : Fin (M + 1)) :
    ∑ i : SIRCCompartment, spaceStep N * ∑ j : Fin N, m i k j =
      ∑ i : SIRCCompartment, spaceStep N * ∑ j : Fin N, m i 0 j := by
  have hτ : 0 < timeStep T M := timeStep_pos_of_pos hT M
  refine Fin.induction rfl (fun s ih ↦ ?_) k
  rw [← ih, ← Finset.mul_sum, ← Finset.mul_sum]; congr 1
  have hsum_A : ∑ i : SIRCCompartment, (1 / timeStep T M) * ∑ j : Fin N, m i s.succ j =
      ∑ i : SIRCCompartment, (1 / timeStep T M) * ∑ j : Fin N, m i s.castSucc j := by
    have hcomp : ∀ i : SIRCCompartment, (1 / timeStep T M) * ∑ j : Fin N, m i s.succ j =
        (1 / timeStep T M) * (∑ j : Fin N, m i s.castSucc j) +
          ∑ j : Fin N, discSIRCReaction β μ ε γ δ (fun l ↦ m l s.castSucc) i j := fun i ↦ by
      obtain ⟨h0, hN⟩ := hbc i s.succ
      rw [← sum_shaydurovA_mulVec (timeStep T M) (spaceStep N) (σ i), hm.2 i s]
      simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [sum_shaydurovB_mulVec_of_zero_boundary hτ.ne' (spaceStep N) h0 hN]
    simp_rw [hcomp, Finset.sum_add_distrib]
    have hreact : (∑ i : SIRCCompartment,
        ∑ j : Fin N, discSIRCReaction β μ ε γ δ (fun l ↦ m l s.castSucc) i j) = 0 := by
      rw [Finset.sum_comm]; simp only [sum_discSIRCReaction, Finset.sum_const_zero]
    rw [hreact, add_zero]
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_A
  exact mul_left_cancel₀ (one_div_ne_zero hτ.ne') hsum_A
/-- Piecewise-linear spatial integral form of discrete total population conservation. -/
theorem IsDiscFPKSIRCSolution.integral_reconSpace_sum_eq_initial {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hbc : SatisfiesDiscZeroBoundaryControl α) (k : Fin (M + 1)) :
    (∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i k) x) =
      ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i 0) x := by
  have hint : ∀ s : Fin (M + 1), (∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i s) x) =
      ∑ i : SIRCCompartment, spaceStep N * ∑ j : Fin N, m i s j := fun s ↦ by
    rw [intervalIntegral.integral_finsetSum
      (fun i _ ↦ (continuous_reconSpace (m i s)).intervalIntegrable 0 1)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_reconSpace_eq_sum (m i s)
  rw [hint k, hint 0, hm.sum_totalMass_eq_initial hT hbc k]
/-- Discrete $L^1(0, 1)$ norm conservation across all four compartments for nonnegative profiles. -/
theorem IsDiscFPKSIRCSolution.sum_gridL1Norm_eq_initial {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hbc : SatisfiesDiscZeroBoundaryControl α)
    (hnonneg : ∀ (i : SIRCCompartment) (s : Fin (M + 1)) (j : Fin N), 0 ≤ m i s j)
    (k : Fin (M + 1)) : ∑ i : SIRCCompartment, gridL1Norm (spaceStep N) (m i k) =
      ∑ i : SIRCCompartment, gridL1Norm (spaceStep N) (m i 0) := by
  simp_rw [fun i ↦ gridL1Norm_of_nonneg (spaceStep N) (hnonneg i k),
    fun i ↦ gridL1Norm_of_nonneg (spaceStep N) (hnonneg i 0)]
  exact hm.sum_totalMass_eq_initial hT hbc k
/-- Counterexample to the unshifted same-cell Shaydurov weight sum identity under CFL-admissible
interface velocities, contrasted with `shaydurovGamma_shifted_sum`. -/
theorem exists_shaydurovGamma_cell_sum_ne_inv_tau :
    ∃ τ h αL αR : ℝ, 0 < τ ∧ 0 < h ∧ τ * |αL| ≤ h / 4 ∧ τ * |αR| ≤ h / 4 ∧
      shaydurovGamma1 τ h αL + shaydurovGamma2 τ h αL αR + shaydurovGamma3 τ h αR ≠ 1 / τ ∧
      shaydurovGamma3 τ h αL + shaydurovGamma2 τ h αL αR + shaydurovGamma1 τ h αR = 1 / τ := by
  refine ⟨1, 4, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
    shaydurovGamma_shifted_sum 1 4 1 0⟩
  rw [shaydurovGamma_cell_sum one_ne_zero 4 1 0]; norm_num

/-! ### 4. Discrete Nonnegativity Disproof and Sharp Repaired Positivity -/

private lemma mulVec_nonneg_of_isEntrywiseNonneg {ι : Type*} [Fintype ι] {A : Matrix ι ι ℝ}
    (hA : A.IsEntrywiseNonneg) {y : ι → ℝ} (hy : ∀ l : ι, 0 ≤ y l) (j : ι) : 0 ≤ (A *ᵥ y) j :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (hA.apply j l) (hy l)
/-- Disproof of discrete nonnegativity from `SatisfiesDiscCFL` alone (`m .I (Fin.last 1) 0 < 0`). -/
theorem exists_discFPKSIRC_neg_of_cfl_only :
    ∃ (T β μ ε γ δ : ℝ) (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
      (m : SIRCCompartment → Fin 2 → Fin 2 → ℝ) (α : SIRCCompartment → Fin 2 → Fin 3 → ℝ),
      0 < T ∧ 0 < β ∧ 0 < μ ∧ 0 < γ ∧ 0 < δ ∧ ε ∈ Set.Ioo 0 1 ∧
        (∀ (i : SIRCCompartment) (x : ℝ), 0 < m₀ i x) ∧ SatisfiesDiscCFL T 1 2 σ α ∧
        SatisfiesDiscZeroBoundaryControl α ∧ IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α ∧
        m .I (Fin.last 1) 0 < 0 := by
  let m : SIRCCompartment → Fin 2 → Fin 2 → ℝ := fun i k _ ↦
    if k = 0 then 1 / 10 else match i with | .S => 1 | .I => -3 / 4 | .R => 3 / 20 | .C => 0
  refine ⟨10, 1, 1, 1 / 2, 1, 1, fun _ ↦ 1, fun _ _ ↦ 1 / 10, m, 0,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩,
    fun _ _ ↦ by norm_num, ?_, satisfiesDiscZeroBoundaryControl_zero 1 2, ?_, ?_⟩
  · rw [satisfiesDiscCFL_iff]
    refine ⟨fun _ ↦ by rw [spaceStep_def, timeStep_def]; norm_num, fun _ _ _ ↦ ?_⟩
    rw [spaceStep_def, timeStep_def]; simp only [Pi.zero_apply, abs_zero, mul_zero]; positivity
  · refine ⟨fun _ _ ↦ rfl, fun i k ↦ ?_⟩
    have hk : k = 0 := Subsingleton.elim k 0; subst hk; ext j
    have hs : (0 : Fin 1).succ = (1 : Fin 2) := rfl
    have hc : (0 : Fin 1).castSucc = (0 : Fin 2) := rfl
    have h10 : ((1 : Fin 2) = 0) = False := eq_false (by decide)
    rw [hs, hc, Pi.add_apply, shaydurovA_mulVec, shaydurovB_mulVec, shaydurovGamma1_def,
      shaydurovGamma2_def, shaydurovGamma3_def, timeStep_def, spaceStep_def]
    cases i <;> simp only [m, h10, ↓reduceIte, Pi.zero_apply, discSIRCReaction_S,
      discSIRCReaction_I, discSIRCReaction_R, discSIRCReaction_C] <;> norm_num
  · have h10 : ((Fin.last 1 : Fin 2) = 0) = False := eq_false (by decide)
    simp only [m, h10, ↓reduceIte]; norm_num
/-- Sharp lower bound `1 / (2 * τ) ≤ shaydurovGamma2 τ h αL αR` under the advection CFL bound. -/
theorem shaydurovGamma2_ge_one_div_two_tau {τ h αL αR : ℝ} (hτ : 0 < τ) (hh : 0 < h)
    (hcflL : τ * |αL| ≤ h / 4) (hcflR : τ * |αR| ≤ h / 4) :
    1 / (2 * τ) ≤ shaydurovGamma2 τ h αL αR := by
  rw [shaydurovGamma2_def, ← mul_add]
  have hL : -1 ≤ 4 * τ / h * αL := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hh]; nlinarith [neg_abs_le αL]
  have hR : 4 * τ / h * αR ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hh]; nlinarith [le_abs_self αR]
  calc 1 / (2 * τ) = (1 / (8 * τ)) * 4 := by ring
    _ ≤ (1 / (8 * τ)) * ((3 + 4 * τ / h * αL) + (3 - 4 * τ / h * αR)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
/-- One-step nonnegativity propagation for `IsDiscFPKSIRCSolution` under `SatisfiesDiscCFL`,
`2 τ γ ≤ 1`, `2 τ δ ≤ 1`, and `∀ j, 2 τ (β m_{k,j}^I + μ) ≤ 1`. -/
theorem IsDiscFPKSIRCSolution.nonneg_succ_of_step_bound {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : ε ∈ Set.Icc 0 1)
    (hcfl : SatisfiesDiscCFL T M N σ α) {k : Fin M}
    (hprev : ∀ (i : SIRCCompartment) (j : Fin N), 0 ≤ m i k.castSucc j)
    (hγ_step : 2 * timeStep T M * γ ≤ 1) (hδ_step : 2 * timeStep T M * δ ≤ 1)
    (hβμ_step : ∀ j : Fin N, 2 * timeStep T M * (β * m .I k.castSucc j + μ) ≤ 1) :
    ∀ (i : SIRCCompartment) (j : Fin N), 0 ≤ m i k.succ j := by
  have hτ := timeStep_pos_of_pos hT M; have hh := spaceStep_pos N; intro i j
  have hinv := congrArg ((shaydurovA (timeStep T M) (spaceStep N) (σ i))⁻¹ *ᵥ ·) (hm.2 i k)
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_det_shaydurovA_of_cfl hT (hcfl.1 i)),
    Matrix.one_mulVec] at hinv
  rw [hinv]
  refine mulVec_nonneg_of_isEntrywiseNonneg
    (inv_shaydurovA_isEntrywiseNonneg (N := N) hτ hh (hcfl.1 i)) (fun l ↦ ?_) j
  rw [Pi.add_apply, shaydurovB_mulVec]
  have h1 := mul_nonneg (shaydurovGamma1_nonneg hτ hh (hcfl.2 i k l.castSucc))
    (hprev i (leftCellIdx l))
  have h3 := mul_nonneg (shaydurovGamma3_nonneg hτ hh (hcfl.2 i k l.succ))
    (hprev i (rightCellIdx l))
  have h2 := mul_le_mul_of_nonneg_right
    (shaydurovGamma2_ge_one_div_two_tau hτ hh (hcfl.2 i k l.castSucc) (hcfl.2 i k l.succ))
    (hprev i l)
  have h2τ : 0 < 2 * timeStep T M := by positivity
  cases i with
  | S =>
    have hrate : β * m .I k.castSucc l ≤ 1 / (2 * timeStep T M) := by
      rw [le_div_iff₀ h2τ]; nlinarith [hβμ_step l]
    rw [discSIRCReaction_S]
    linarith [mul_nonneg (sub_nonneg.mpr hrate) (hprev .S l), mul_nonneg hμ (hprev .C l)]
  | I =>
    rw [discSIRCReaction_I]
    have hrate : γ ≤ 1 / (2 * timeStep T M) := by rw [le_div_iff₀ h2τ]; linarith
    linarith [mul_nonneg (sub_nonneg.mpr hrate) (hprev .I l),
      mul_nonneg (mul_nonneg hβ (hprev .S l)) (hprev .I l),
      mul_nonneg (mul_nonneg (mul_nonneg hε.1 hβ) (hprev .C l)) (hprev .I l)]
  | R =>
    rw [discSIRCReaction_R]
    have hrate : δ ≤ 1 / (2 * timeStep T M) := by rw [le_div_iff₀ h2τ]; linarith
    linarith [mul_nonneg (sub_nonneg.mpr hrate) (hprev .R l),
      mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) hβ) (hprev .C l)) (hprev .I l),
      mul_nonneg hγ (hprev .I l)]
  | C =>
    rw [discSIRCReaction_C]
    have hrate : β * m .I k.castSucc l + μ ≤ 1 / (2 * timeStep T M) := by
      rw [le_div_iff₀ h2τ]; linarith [hβμ_step l]
    linarith [mul_nonneg (sub_nonneg.mpr hrate) (hprev .C l), mul_nonneg hδ (hprev .R l)]
/-- Sharp purely *a priori* global nonnegativity for `IsDiscFPKSIRCSolution` under explicit
time-step bounds in terms of initial grid mass. -/
theorem IsDiscFPKSIRCSolution.nonneg_of_apriori_cfl {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hβ : 0 ≤ β) (hμ : 0 ≤ μ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hε : ε ∈ Set.Icc 0 1)
    (hm₀ : ∀ (i : SIRCCompartment) (j : Fin N), 0 ≤ m₀ i (cellCenter N (j : ℤ)))
    (hcfl : SatisfiesDiscCFL T M N σ α) (hbc : SatisfiesDiscZeroBoundaryControl α)
    (hγ_step : 2 * timeStep T M * γ ≤ 1) (hδ_step : 2 * timeStep T M * δ ≤ 1)
    (hβμ_apriori : 2 * timeStep T M * (β * ((∑ i : SIRCCompartment,
      gridL1Norm (spaceStep N) (fun j : Fin N ↦ m₀ i (cellCenter N (j : ℤ)))) /
        spaceStep N) + μ) ≤ 1)
    (i : SIRCCompartment) (k : Fin (M + 1)) (j : Fin N) : 0 ≤ m i k j := by
  suffices hall : ∀ s : Fin (M + 1), ∀ (l : SIRCCompartment) (r : Fin N), 0 ≤ m l s r from
    hall k i j
  refine Fin.induction (fun l r ↦ by rw [hm.1 l r]; exact hm₀ l r) (fun s ih ↦ ?_)
  have hh : 0 < spaceStep N := spaceStep_pos N
  have hτ : 0 < timeStep T M := timeStep_pos_of_pos hT M
  refine hm.nonneg_succ_of_step_bound hT hβ hμ hγ hδ hε hcfl ih hγ_step hδ_step fun r ↦ ?_
  have hmass_init : ∑ l : SIRCCompartment, spaceStep N * ∑ q : Fin N, m l 0 q =
      ∑ l : SIRCCompartment,
        gridL1Norm (spaceStep N) (fun q : Fin N ↦ m₀ l (cellCenter N (q : ℤ))) :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [gridL1Norm_of_nonneg (spaceStep N) (hm₀ l)]
      exact congrArg (spaceStep N * ·) (Finset.sum_congr rfl fun q _ ↦ hm.1 l q)
  have hcell_le : m .I s.castSucc r * spaceStep N ≤ ∑ l : SIRCCompartment,
      gridL1Norm (spaceStep N) (fun q : Fin N ↦ m₀ l (cellCenter N (q : ℤ))) := by
    rw [← hmass_init, ← hm.sum_totalMass_eq_initial hT hbc s.castSucc]
    have h1 : m .I s.castSucc r * spaceStep N ≤ spaceStep N * ∑ q : Fin N, m .I s.castSucc q := by
      rw [mul_comm, Finset.mul_sum]
      exact Finset.single_le_sum (fun q _ ↦ mul_nonneg hh.le (ih .I q)) (Finset.mem_univ r)
    exact h1.trans (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg hh.le (Finset.sum_nonneg fun q _ ↦ ih l q))
      (Finset.mem_univ SIRCCompartment.I))
  exact (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left ((le_div_iff₀ hh).mpr hcell_le) hβ) μ)
    (by positivity)).trans hβμ_apriori

/-! ### 5. Discrete $L^1$ Bound Disproofs and Sharp Repaired $L^1$ Stability -/

private lemma two_cell_zero_react_sol_and_norm (α : SIRCCompartment → Fin 2 → Fin 3 → ℝ) :
    let m₀ : SIRCCompartment → ℝ → ℝ := fun i x ↦ if i = .S ∧ x < 1 / 2 then 1 else 0
    let u₀ : SIRCCompartment → Fin 2 → ℝ := fun i j ↦ m₀ i (cellCenter 2 (j : ℤ))
    let m : SIRCCompartment → Fin 2 → Fin 2 → ℝ :=
      fun i k ↦ if k = 0 then u₀ i else shaydurovB 1 (1 / 2) (α i 1) *ᵥ u₀ i
    (∀ (i : SIRCCompartment) (x : ℝ), 0 ≤ m₀ i x) ∧ IsDiscFPKSIRCSolution 1 0 0 0 0 0
      (fun _ ↦ 1 / 4) m₀ m α ∧ gridL1Norm (spaceStep 2) (m .S 0) = 1 / 2 ∧
      gridL1Norm (spaceStep 2) (m .S (Fin.last 1)) =
        |7 / 8 + α .S 1 0 * 2 - α .S 1 1| * (1 / 2) + |1 / 8 + α .S 1 1| * (1 / 2) := by
  intro m₀ u₀ m
  have hu0 : u₀ .S 0 = 1 := by dsimp only [u₀, m₀]; rw [cellCenter_def, spaceStep_def]; norm_num
  have hu1 : u₀ .S 1 = 0 := by dsimp only [u₀, m₀]; rw [cellCenter_def, spaceStep_def]; norm_num
  have h10 : ((Fin.last 1 : Fin 2) = 0) = False := eq_false (by decide)
  refine ⟨fun i x ↦ by dsimp only [m₀]; split_ifs <;> norm_num, ⟨fun _ _ ↦ rfl, fun i k ↦ ?_⟩,
    by rw [gridL1Norm_def, Fin.sum_univ_two, spaceStep_def]; simp [m, hu0, hu1], ?_⟩
  · have hk : k = 0 := Subsingleton.elim k 0; subst hk; ext j
    have hf0 : discSIRCReaction 0 0 0 0 0 (fun l ↦ m l 0) i j = 0 := by
      cases i <;> simp [discSIRCReaction_S, discSIRCReaction_I, discSIRCReaction_R,
        discSIRCReaction_C]
    rw [show (0 : Fin 1).succ = 1 from rfl, show (0 : Fin 1).castSucc = 0 from rfl,
      Pi.add_apply, hf0, add_zero, shaydurovA_mulVec, timeStep_def, spaceStep_def]
    simp only [m, show ((1 : Fin 2) = 0) = False from h10, ↓reduceIte]; norm_num
  · have hl0 : leftCellIdx (0 : Fin 2) = 0 := by decide
    have hr0 : rightCellIdx (0 : Fin 2) = 1 := by decide
    have hl1 : leftCellIdx (1 : Fin 2) = 0 := by decide
    have hr1 : rightCellIdx (1 : Fin 2) = 1 := by decide
    rw [gridL1Norm_def, Fin.sum_univ_two, spaceStep_def]
    simp only [m, h10, ↓reduceIte, shaydurovB_mulVec, hl0, hr0, hl1, hr1, hu0, hu1,
      shaydurovGamma1_def, shaydurovGamma2_def, shaydurovGamma3_def,
      show Fin.castSucc (0 : Fin 2) = 0 from rfl, show Fin.succ (0 : Fin 2) = 1 from rfl,
      show Fin.castSucc (1 : Fin 2) = 1 from rfl]
    ring_nf
/-- Disproof of the discrete $L^1(0, 1)$ bound when `SatisfiesDiscCFL` is omitted. -/
theorem exists_discFPKSIRC_violates_L1_bound_without_cfl :
    ∃ (T : ℝ) (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
      (m : SIRCCompartment → Fin 2 → Fin 2 → ℝ) (α : SIRCCompartment → Fin 2 → Fin 3 → ℝ),
      0 < T ∧ (∀ (i : SIRCCompartment) (x : ℝ), 0 ≤ m₀ i x) ∧
        SatisfiesDiscZeroBoundaryControl α ∧ ¬SatisfiesDiscCFL T 1 2 σ α ∧
        IsDiscFPKSIRCSolution T 0 0 0 0 0 σ m₀ m α ∧
        gridL1Norm (spaceStep 2) (m .S 0) + T * 0 <
          gridL1Norm (spaceStep 2) (m .S (Fin.last 1)) := by
  let α : SIRCCompartment → Fin 2 → Fin 3 → ℝ :=
    fun i k r ↦ if i = .S ∧ k = 1 ∧ r = 1 then 2 else 0
  obtain ⟨hm₀, hm, hn0, hn1⟩ := two_cell_zero_react_sol_and_norm α
  refine ⟨1, fun _ ↦ 1 / 4, _, _, α, one_pos, hm₀, ?_, ?_, hm, by rw [hn0, hn1]; simp [α]; norm_num⟩
  · intro i k; dsimp only [α]
    refine ⟨?_, ?_⟩ <;> split_ifs with h <;> first | rfl | exact absurd h.2.2 (by decide)
  · rw [satisfiesDiscCFL_iff]; intro hcfl; have hv := hcfl.2 .S 0 1
    rw [show α .S ((0 : Fin 1).succ) 1 = 2 from rfl, timeStep_def, spaceStep_def] at hv
    norm_num at hv
/-- Disproof of the discrete $L^1(0, 1)$ bound when zero boundary drift is omitted. -/
theorem exists_discFPKSIRC_violates_L1_bound_without_zero_boundary :
    ∃ (T : ℝ) (σ : SIRCCompartment → ℝ) (m₀ : SIRCCompartment → ℝ → ℝ)
      (m : SIRCCompartment → Fin 2 → Fin 2 → ℝ) (α : SIRCCompartment → Fin 2 → Fin 3 → ℝ),
      0 < T ∧ (∀ (i : SIRCCompartment) (x : ℝ), 0 ≤ m₀ i x) ∧
        SatisfiesDiscCFL T 1 2 σ α ∧ ¬SatisfiesDiscZeroBoundaryControl α ∧
        IsDiscFPKSIRCSolution T 0 0 0 0 0 σ m₀ m α ∧
        gridL1Norm (spaceStep 2) (m .S 0) + T * 0 <
          gridL1Norm (spaceStep 2) (m .S (Fin.last 1)) := by
  let α : SIRCCompartment → Fin 2 → Fin 3 → ℝ := fun _ _ _ ↦ 1 / 8
  obtain ⟨hm₀, hm, hn0, hn1⟩ := two_cell_zero_react_sol_and_norm α
  refine ⟨1, fun _ ↦ 1 / 4, _, _, α, one_pos, hm₀, ?_, ?_, hm, by rw [hn0, hn1]; simp [α]; norm_num⟩
  · rw [satisfiesDiscCFL_iff]
    exact ⟨fun _ ↦ by rw [spaceStep_def, timeStep_def]; norm_num,
      fun _ _ _ ↦ by rw [spaceStep_def, timeStep_def]; dsimp only [α]; norm_num⟩
  · intro hbc; have h0 := (hbc .S 0).1; dsimp only [α] at h0; norm_num at h0
/-- General discrete $L^1(0, 1)$ stability for a linear Shaydurov scheme of arbitrary sign via the
nonnegative M-matrix majorant recursion `uMaj 0 = |u 0|`,
`shaydurovA *ᵥ uMaj k.succ = shaydurovB *ᵥ uMaj k.castSucc + |f k|`. -/
theorem gridL1Norm_le_of_shaydurov_linear_step {T σ : ℝ} (hT : 0 < T) {M N : ℕ}
    [NeZero M] [NeZero N] {u : Fin (M + 1) → Fin N → ℝ} {f : Fin M → Fin N → ℝ}
    {α : Fin (M + 1) → Fin (N + 1) → ℝ} (hcfl_diff : (spaceStep N) ^ 2 ≤ 4 * timeStep T M * σ ^ 2)
    (hcfl_adv : ∀ (k : Fin M) (r : Fin (N + 1)), timeStep T M * |α k.succ r| ≤ spaceStep N / 4)
    (hbc : ∀ k : Fin M, α k.succ 0 = 0 ∧ α k.succ (Fin.last N) = 0)
    (hstep : ∀ k : Fin M, shaydurovA (timeStep T M) (spaceStep N) σ *ᵥ u k.succ =
      shaydurovB (timeStep T M) (spaceStep N) (α k.succ) *ᵥ u k.castSucc + f k)
    (k : Fin (M + 1)) : gridL1Norm (spaceStep N) (u k) ≤ gridL1Norm (spaceStep N) (u 0) +
      T * (Finset.univ.sup' Finset.univ_nonempty
        fun s : Fin M ↦ gridL1Norm (spaceStep N) (f s)) := by
  let τ := timeStep T M; let h := spaceStep N
  have hτ : 0 < τ := timeStep_pos_of_pos hT M; have hh : 0 < h := spaceStep_pos N
  have hunit := isUnit_det_shaydurovA_of_cfl hT hcfl_diff
  have hAinv_nn := inv_shaydurovA_isEntrywiseNonneg (N := N) hτ hh hcfl_diff
  let F := Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridL1Norm h (f s)
  have hF_ge : ∀ s : Fin M, gridL1Norm h (f s) ≤ F :=
    fun s ↦ Finset.le_sup' (fun q : Fin M ↦ gridL1Norm h (f q)) (Finset.mem_univ s)
  have hF_nn := (gridL1Norm_nonneg hh.le (f ⟨0, NeZero.pos M⟩)).trans (hF_ge _)
  let uMaj : Fin (M + 1) → Fin N → ℝ := Fin.induction (fun j ↦ |u 0 j|)
    (fun s prev ↦ (shaydurovA τ h σ)⁻¹ *ᵥ (shaydurovB τ h (α s.succ) *ᵥ prev + fun j ↦ |f s j|))
  have hmaj : ∀ s : Fin (M + 1), (∀ j : Fin N, |u s j| ≤ uMaj s j) ∧
      gridL1Norm h (uMaj s) ≤ gridL1Norm h (u 0) + (s.1 : ℝ) * τ * F := by
    refine Fin.induction ⟨fun _ ↦ le_rfl, ?_⟩ fun s ih ↦ ?_
    · simp [uMaj, gridL1Norm_def]
    · have hB_nn := isEntrywiseNonneg_shaydurovB hτ hh (hcfl_adv s)
      have hu_succ : u s.succ = (shaydurovA τ h σ)⁻¹ *ᵥ
          (shaydurovB τ h (α s.succ) *ᵥ u s.castSucc + f s) := by
        have hinv := congrArg ((shaydurovA τ h σ)⁻¹ *ᵥ ·) (hstep s)
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at hinv
      have hmaj_succ : uMaj s.succ = (shaydurovA τ h σ)⁻¹ *ᵥ
          (shaydurovB τ h (α s.succ) *ᵥ uMaj s.castSucc + fun j ↦ |f s j|) := by rfl
      have hsgn : ∀ (c : ℝ) (hc : |c| ≤ 1) (j : Fin N), 0 ≤ uMaj s.succ j + c * u s.succ j := by
        intro c hc j; have hc1 := abs_le.mp hc
        have hlin : uMaj s.succ j + c * u s.succ j = ((shaydurovA τ h σ)⁻¹ *ᵥ
            (shaydurovB τ h (α s.succ) *ᵥ (fun q ↦ uMaj s.castSucc q + c * u s.castSucc q) +
              fun l ↦ |f s l| + c * f s l)) j := by
          change (uMaj s.succ + c • u s.succ) j = _
          rw [hmaj_succ, hu_succ, ← Matrix.mulVec_smul, ← Matrix.mulVec_add]
          refine congrFun (congrArg ((shaydurovA τ h σ)⁻¹ *ᵥ ·) ?_) j
          ext l; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, shaydurovB_mulVec]; ring
        rw [hlin]
        exact mulVec_nonneg_of_isEntrywiseNonneg hAinv_nn (fun l ↦ add_nonneg
          (mulVec_nonneg_of_isEntrywiseNonneg hB_nn
            (fun q ↦ by nlinarith [(abs_le.mp (ih.1 q)).1, (abs_le.mp (ih.1 q)).2, hc1.1, hc1.2]) l)
          (by nlinarith [neg_abs_le (f s l), le_abs_self (f s l), hc1.1, hc1.2])) j
      have habs_succ : ∀ j : Fin N, |u s.succ j| ≤ uMaj s.succ j := fun j ↦
        abs_le.mpr ⟨by linarith [hsgn 1 (by norm_num) j], by linarith [hsgn (-1) (by norm_num) j]⟩
      have hsum_step : (1 / τ) * (∑ j : Fin N, uMaj s.succ j) =
          (1 / τ) * (∑ j : Fin N, uMaj s.castSucc j) + ∑ j : Fin N, |f s j| := by
        rw [← sum_shaydurovA_mulVec τ h σ, hmaj_succ, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        rw [sum_shaydurovB_mulVec_of_zero_boundary hτ.ne' h (hbc s).1 (hbc s).2]
      have hnorm_eq : gridL1Norm h (uMaj s.succ) =
          gridL1Norm h (uMaj s.castSucc) + τ * gridL1Norm h (f s) := by
        rw [gridL1Norm_of_nonneg h (fun j ↦ (abs_nonneg _).trans (habs_succ j)),
          gridL1Norm_of_nonneg h (fun j ↦ (abs_nonneg _).trans (ih.1 j)), gridL1Norm_def]
        have hmul := congrArg (fun z ↦ τ * h * z) hsum_step
        have hf_sum : h * (∑ j : Fin N, |f s j|) = ∑ j : Fin N, |f s j| * h := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        field_simp [hτ.ne'] at hmul; nlinarith [hmul, hf_sum]
      have hih2 := ih.2; rw [Fin.val_castSucc] at hih2
      exact ⟨habs_succ, by rw [hnorm_eq, Fin.val_succ]; push_cast; nlinarith [hih2, hF_ge s]⟩
  obtain ⟨habs_k, hbound_k⟩ := hmaj k
  have hle_maj : gridL1Norm h (u k) ≤ gridL1Norm h (uMaj k) := by
    rw [gridL1Norm_def, gridL1Norm_of_nonneg h (fun j ↦ (abs_nonneg _).trans (habs_k j)),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (habs_k j) hh.le
  have hkT : (k.1 : ℝ) * τ ≤ T := by
    have hkM : (k.1 : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ k.2)
    nlinarith [show (M : ℝ) * τ = T by
      dsimp only [τ]; rw [timeStep_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne M))]]
  exact hle_maj.trans (hbound_k.trans (by nlinarith))
/-- Repaired discrete $L^1(0, 1)$ bound at time level `k` for `IsDiscFPKSIRCSolution`. -/
theorem IsDiscFPKSIRCSolution.gridL1Norm_le {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hcfl : SatisfiesDiscCFL T M N σ α) (hbc : SatisfiesDiscZeroBoundaryControl α)
    (i : SIRCCompartment) (k : Fin (M + 1)) :
    gridL1Norm (spaceStep N) (m i k) ≤ gridL1Norm (spaceStep N) (m i 0) +
      T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
        gridL1Norm (spaceStep N) (discSIRCReaction β μ ε γ δ (fun l ↦ m l s.castSucc) i)) :=
  gridL1Norm_le_of_shaydurov_linear_step hT (hcfl.1 i) (hcfl.2 i) (fun s ↦ hbc i s.succ) (hm.2 i) k
/-- Repaired uniform-in-time discrete $L^1(0, 1)$ stability estimate for `IsDiscFPKSIRCSolution`. -/
theorem IsDiscFPKSIRCSolution.sup_gridL1Norm_le {T β μ ε γ δ : ℝ} {M N : ℕ} [NeZero M] [NeZero N]
    {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hcfl : SatisfiesDiscCFL T M N σ α) (hbc : SatisfiesDiscZeroBoundaryControl α)
    (i : SIRCCompartment) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridL1Norm (spaceStep N) (m i k)) ≤
      gridL1Norm (spaceStep N) (m i 0) + T * (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦
        gridL1Norm (spaceStep N) (discSIRCReaction β μ ε γ δ (fun l ↦ m l s.castSucc) i)) :=
  Finset.sup'_le _ _ fun k _ ↦ hm.gridL1Norm_le hT hcfl hbc i k
/-- Uniform-in-time discrete $L^1(0, 1)$ bound indexed over all levels `k : Fin (M + 1)`. -/
theorem IsDiscFPKSIRCSolution.sup_gridL1Norm_le_all {T β μ ε γ δ : ℝ} {M N : ℕ}
    [NeZero M] [NeZero N] {σ : SIRCCompartment → ℝ} {m₀ : SIRCCompartment → ℝ → ℝ}
    {m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hm : IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α) (hT : 0 < T)
    (hcfl : SatisfiesDiscCFL T M N σ α) (hbc : SatisfiesDiscZeroBoundaryControl α)
    (i : SIRCCompartment) :
    (Finset.univ.sup' Finset.univ_nonempty fun k : Fin (M + 1) ↦ gridL1Norm (spaceStep N) (m i k)) ≤
      gridL1Norm (spaceStep N) (m i 0) + T * (Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (M + 1) ↦ gridL1Norm (spaceStep N)
          (discSIRCReaction β μ ε γ δ (fun l ↦ m l k) i)) :=
  (hm.sup_gridL1Norm_le hT hcfl hbc i).trans <| add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sup'_le _ _ fun s _ ↦ Finset.le_sup' (f := fun k : Fin (M + 1) ↦
      gridL1Norm (spaceStep N) (discSIRCReaction β μ ε γ δ (fun l ↦ m l k) i))
      (Finset.mem_univ s.castSucc)) hT.le)

/-! ### 6. Remaining Novosibirsk Dataset and Joint Discrete FPK Benchmark -/

/-- Novosibirsk Period 2 (`06/30/20–08/08/20`) transmission rate `β = 0.3253`. -/
noncomputable def novosibirskBetaPeriod2 : ℝ := (3253 : ℝ) / 10000
/-- Novosibirsk Period 2 (`06/30/20–08/08/20`) recovery rate `γ = 0.3466`. -/
noncomputable def novosibirskGammaPeriod2 : ℝ := (3466 : ℝ) / 10000
/-- Novosibirsk Period 2 (`06/30/20–08/08/20`) immunity waning rate `δ = 0.0794`. -/
noncomputable def novosibirskDeltaPeriod2 : ℝ := (794 : ℝ) / 10000
/-- Novosibirsk Period 2 (`06/30/20–08/08/20`) cross-immunity loss rate `μ = 0.0376`. -/
noncomputable def novosibirskMuPeriod2 : ℝ := (376 : ℝ) / 10000
/-- Novosibirsk Period 2 (`06/30/20–08/08/20`) cross-immune reinfection probability `ε = 0.1446`. -/
noncomputable def novosibirskEpsPeriod2 : ℝ := (1446 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) transmission rate `β = 0.4145`. -/
noncomputable def novosibirskBetaPeriod3 : ℝ := (4145 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) recovery rate `γ = 0.4257`. -/
noncomputable def novosibirskGammaPeriod3 : ℝ := (4257 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) immunity waning rate `δ = 0.0889`. -/
noncomputable def novosibirskDeltaPeriod3 : ℝ := (889 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) cross-immunity loss rate `μ = 0.0267`. -/
noncomputable def novosibirskMuPeriod3 : ℝ := (267 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) cross-immune reinfection probability `ε = 0.0928`. -/
noncomputable def novosibirskEpsPeriod3 : ℝ := (928 : ℝ) / 10000
/-- Novosibirsk Period 3 (`12/01/20–03/10/21`) initial compartment proportions `A_i`. -/
noncomputable def novosibirskInitPropPeriod3 (i : SIRCCompartment) : ℝ :=
  match i with
  | .S => (991199 : ℝ) / 1000000 | .I => (1505 : ℝ) / 1000000
  | .R => (6937 : ℝ) / 1000000 | .C => (359 : ℝ) / 1000000
/-- Novosibirsk Period 3 Case (2) initial spatial density (`x_i^c = 0.2`, `σ_i^c = 0.1`). -/
noncomputable def novosibirskInitDensityCase2 (i : SIRCCompartment) (x : ℝ) : ℝ :=
  initDensity (novosibirskInitPropPeriod3 i) ((2 : ℝ) / 10) ((1 : ℝ) / 10) x
/-- Novosibirsk Period 3 Case (3) initial spatial density (`x_i^c = 0.5`, `σ_i^c = 0.2`). -/
noncomputable def novosibirskInitDensityCase3 (i : SIRCCompartment) (x : ℝ) : ℝ :=
  initDensity (novosibirskInitPropPeriod3 i) ((5 : ℝ) / 10) ((2 : ℝ) / 10) x
theorem novosibirskBetaPeriod2_def : novosibirskBetaPeriod2 = (3253 : ℝ) / 10000 := by rfl
theorem novosibirskGammaPeriod2_def : novosibirskGammaPeriod2 = (3466 : ℝ) / 10000 := by rfl
theorem novosibirskDeltaPeriod2_def : novosibirskDeltaPeriod2 = (794 : ℝ) / 10000 := by rfl
theorem novosibirskMuPeriod2_def : novosibirskMuPeriod2 = (376 : ℝ) / 10000 := by rfl
theorem novosibirskEpsPeriod2_def : novosibirskEpsPeriod2 = (1446 : ℝ) / 10000 := by rfl
theorem novosibirskBetaPeriod3_def : novosibirskBetaPeriod3 = (4145 : ℝ) / 10000 := by rfl
theorem novosibirskGammaPeriod3_def : novosibirskGammaPeriod3 = (4257 : ℝ) / 10000 := by rfl
theorem novosibirskDeltaPeriod3_def : novosibirskDeltaPeriod3 = (889 : ℝ) / 10000 := by rfl
theorem novosibirskMuPeriod3_def : novosibirskMuPeriod3 = (267 : ℝ) / 10000 := by rfl
theorem novosibirskEpsPeriod3_def : novosibirskEpsPeriod3 = (928 : ℝ) / 10000 := by rfl
theorem novosibirskInitPropPeriod3_def (i : SIRCCompartment) : novosibirskInitPropPeriod3 i =
    match i with
    | .S => (991199 : ℝ) / 1000000 | .I => (1505 : ℝ) / 1000000
    | .R => (6937 : ℝ) / 1000000 | .C => (359 : ℝ) / 1000000 := by rfl
@[simp, grind =] theorem novosibirskInitPropPeriod3_S :
    novosibirskInitPropPeriod3 .S = (991199 : ℝ) / 1000000 := by rfl
@[simp, grind =] theorem novosibirskInitPropPeriod3_I :
    novosibirskInitPropPeriod3 .I = (1505 : ℝ) / 1000000 := by rfl
@[simp, grind =] theorem novosibirskInitPropPeriod3_R :
    novosibirskInitPropPeriod3 .R = (6937 : ℝ) / 1000000 := by rfl
@[simp, grind =] theorem novosibirskInitPropPeriod3_C :
    novosibirskInitPropPeriod3 .C = (359 : ℝ) / 1000000 := by rfl
theorem novosibirskInitDensityCase2_def (i : SIRCCompartment) (x : ℝ) :
    novosibirskInitDensityCase2 i x =
      initDensity (novosibirskInitPropPeriod3 i) ((2 : ℝ) / 10) ((1 : ℝ) / 10) x := by rfl
theorem novosibirskInitDensityCase3_def (i : SIRCCompartment) (x : ℝ) :
    novosibirskInitDensityCase3 i x =
      initDensity (novosibirskInitPropPeriod3 i) ((5 : ℝ) / 10) ((2 : ℝ) / 10) x := by rfl
/-- The Novosibirsk Period 3 initial compartment proportions sum to `1`. -/
theorem sum_novosibirskInitPropPeriod3 :
    ∑ i : SIRCCompartment, novosibirskInitPropPeriod3 i = 1 := by rw [sum_sircCompartment]; norm_num
private lemma cellCenter_mem_Icc {N : ℕ} [NeZero N] (j : Fin N) :
    cellCenter N (j : ℤ) ∈ Set.Icc (0 : ℝ) 1 := by
  have hN : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hj1 : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
  rw [cellCenter_def, spaceStep_def, mul_one_div]
  exact ⟨div_nonneg (by positivity) hN.le, (div_le_one hN).mpr (by push_cast; linarith)⟩
private lemma initNormFactor_ge {xc σc : ℝ} (hxc : xc ∈ Set.Icc (0 : ℝ) 1) (hσ0 : 0 < σc)
    (hσ2 : σc ≤ 1 / 2) : (σc / 2) / (σc * √(2 * Real.pi)) ≤ initNormFactor xc σc := by
  have hpi := Real.pi_pos
  have hcA_nn : 0 ≤ initCoeffA xc σc := by
    rw [initCoeffA_def]; have := sub_nonneg.mpr hxc.2; positivity
  have hcB_nn : 0 ≤ initCoeffB xc σc := by rw [initCoeffB_def]; have := hxc.1; positivity
  let a : ℝ := if xc ≤ 1 / 2 then xc else xc - σc; let b : ℝ := if xc ≤ 1 / 2 then xc + σc else xc
  have ha0 : 0 ≤ a := by dsimp only [a]; split_ifs <;> linarith [hxc.1]
  have hab : a ≤ b := by dsimp only [a, b]; split_ifs <;> linarith
  have hb1 : b ≤ 1 := by dsimp only [b]; split_ifs <;> linarith [hxc.2]
  have hba : b - a = σc := by dsimp only [a, b]; split_ifs <;> ring
  have hg_cont : Continuous (initBracket xc σc) := by rw [funext (initBracket_def xc σc)]; fun_prop
  have hint := fun p q : ℝ ↦ hg_cont.intervalIntegrable (μ := MeasureTheory.volume) p q
  rw [initNormFactor_def,
    ← intervalIntegral.integral_add_adjacent_intervals (hint 0 a) (hint a 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a b) (hint b 1)]
  have h0a : 0 ≤ ∫ y in (0 : ℝ)..a, initBracket xc σc y := intervalIntegral.integral_nonneg ha0
    fun y hy ↦ (initBracket_pos hσ0 hxc y ⟨hy.1, hy.2.trans (hab.trans hb1)⟩).le
  have hb1_nn : 0 ≤ ∫ y in b..1, initBracket xc σc y := intervalIntegral.integral_nonneg hb1
    fun y hy ↦ (initBracket_pos hσ0 hxc y ⟨(ha0.trans hab).trans hy.1, hy.2⟩).le
  have hab_ge : ∫ _ in a..b, (1 / 2) / (σc * √(2 * Real.pi)) ≤
      ∫ y in a..b, initBracket xc σc y := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint a b) fun y hy ↦ ?_
    rw [initBracket_def]
    have hsq : (y - xc) ^ 2 ≤ σc ^ 2 := by
      dsimp only [a, b] at hy; split_ifs at hy <;> nlinarith [hy.1, hy.2]
    have harg : -1 / 2 ≤ -(y - xc) ^ 2 / (2 * σc ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hexp_ge := (by norm_num : (1 : ℝ) / 2 ≤ -1 / 2 + 1).trans
      ((Real.add_one_le_exp (-1 / 2)).trans (Real.exp_le_exp.mpr harg))
    have hgauss := div_le_div_of_nonneg_right hexp_ge (by positivity : 0 ≤ σc * √(2 * Real.pi))
    linarith [mul_nonneg hcA_nn (sq_nonneg y), mul_nonneg hcB_nn (sq_nonneg (1 - y))]
  rw [intervalIntegral.integral_const, smul_eq_mul, hba] at hab_ge
  linarith [show σc * ((1 / 2) / (σc * √(2 * Real.pi))) = (σc / 2) / (σc * √(2 * Real.pi)) by ring]
private lemma exp_neg_sq_div_le_one (a σc : ℝ) : Real.exp (-a ^ 2 / (2 * σc ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg a))
    (by positivity))
private lemma initBracket_le {xc σc x : ℝ} (hxc : xc ∈ Set.Icc (0 : ℝ) 1) (hσ0 : 0 < σc)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : initBracket xc σc x ≤
      (1 + (1 - xc) / (2 * σc ^ 2) + Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 2)) /
        (σc * √(2 * Real.pi)) := by
  have hpi := Real.pi_pos; let D : ℝ := σc * √(2 * Real.pi); have hD : 0 < D := by positivity
  rw [initBracket_def, initCoeffA_def, initCoeffB_def]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have h1x2 : (1 - x) ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  have ht1 := div_le_div_of_nonneg_right (exp_neg_sq_div_le_one (x - xc) σc) hD.le
  have htA : Real.exp (-(1 - xc) ^ 2 / (2 * σc ^ 2)) * (1 - xc) / (2 * σc ^ 2 * D) * x ^ 2 ≤
      ((1 - xc) / (2 * σc ^ 2)) / D := by
    have hnum := (mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos (-(1 - xc) ^ 2 / (2 * σc ^ 2))).le (sub_nonneg.mpr hxc.2))
      hx2).trans (mul_le_of_le_one_left (sub_nonneg.mpr hxc.2) (exp_neg_sq_div_le_one (1 - xc) σc))
    rw [div_mul_eq_mul_div, div_div (1 - xc) (2 * σc ^ 2) D]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  have htB : Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 2 * D) * (1 - x) ^ 2 ≤
      (Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 2)) / D := by
    have hnum := mul_le_of_le_one_right
      (mul_nonneg (Real.exp_pos (-xc ^ 2 / (2 * σc ^ 2))).le hxc.1) h1x2
    rw [div_mul_eq_mul_div, div_div (Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc) (2 * σc ^ 2) D]
    exact div_le_div_of_nonneg_right hnum (by positivity)
  rw [show 2 * σc ^ 3 * √(2 * Real.pi) = 2 * σc ^ 2 * D by dsimp only [D]; ring]
  linarith [show 1 / D + ((1 - xc) / (2 * σc ^ 2)) / D +
    (Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 2)) / D =
    (1 + (1 - xc) / (2 * σc ^ 2) + Real.exp (-xc ^ 2 / (2 * σc ^ 2)) * xc / (2 * σc ^ 2)) / D by
    ring]
private lemma novosibirskInitDensityPeriod1_sum_le {N : ℕ} [NeZero N] :
    (∑ i : SIRCCompartment, gridL1Norm (spaceStep N)
      (fun j : Fin N ↦ novosibirskInitDensityPeriod1 i (cellCenter N (j : ℤ)))) ≤ 263 := by
  let B : SIRCCompartment → ℝ := fun i ↦ if i = .S then 260 else 1
  have hpt : ∀ (i : SIRCCompartment) (x : ℝ), x ∈ Set.Icc (0 : ℝ) 1 →
      novosibirskInitDensityPeriod1 i x ≤ B i := fun i x hx ↦ by
    have hpi := Real.pi_pos; have hA := novosibirskInitPropPeriod1_nonneg i
    have hxc := novosibirskInitCenter_mem_Icc i; have hσ0 := novosibirskInitSpread_pos i
    have hσ2 : novosibirskInitSpread i ≤ 1 / 2 := by cases i <;> norm_num
    let D : ℝ := novosibirskInitSpread i * √(2 * Real.pi); have hD : 0 < D := by positivity
    rw [novosibirskInitDensityPeriod1_def, initDensity_def]
    refine (mul_le_mul (div_le_div_of_nonneg_left hA (div_pos (half_pos hσ0) hD)
      (initNormFactor_ge hxc hσ0 hσ2)) (initBracket_le hxc hσ0 hx)
      (initBracket_pos hσ0 hxc x hx).le (by positivity)).trans ?_
    rw [div_div_eq_mul_div, div_mul_div_comm, mul_right_comm _ D, mul_div_mul_right _ _ hD.ne']
    have hexp : Real.exp (-(novosibirskInitCenter i) ^ 2 / (2 * (novosibirskInitSpread i) ^ 2)) ≤
        if i = .S then 1 / 33 else 1 := by
      split_ifs with hi
      · subst hi; rw [novosibirskInitCenter_S, novosibirskInitSpread_S,
          show -(8 / 10 : ℝ) ^ 2 / (2 * (1 / 10) ^ 2) = -32 by norm_num, Real.exp_neg]
        simpa only [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 33)
          (by linarith [Real.add_one_le_exp 32])
      · exact exp_neg_sq_div_le_one _ _
    cases i <;>
      · dsimp only [B]; simp only [reduceCtorEq, ↓reduceIte] at hexp ⊢
        simp only [novosibirskInitPropPeriod1_S, novosibirskInitPropPeriod1_I,
          novosibirskInitPropPeriod1_R, novosibirskInitPropPeriod1_C, novosibirskInitCenter_S,
          novosibirskInitCenter_I, novosibirskInitCenter_R, novosibirskInitCenter_C,
          novosibirskInitSpread_S, novosibirskInitSpread_I, novosibirskInitSpread_R,
          novosibirskInitSpread_C] at hexp ⊢
        ring_nf at hexp ⊢; linarith
  have hcomp : ∀ i : SIRCCompartment, gridL1Norm (spaceStep N)
      (fun j : Fin N ↦ novosibirskInitDensityPeriod1 i (cellCenter N (j : ℤ))) ≤ B i := fun i ↦ by
    rw [gridL1Norm_of_nonneg (spaceStep N)
      (fun _ ↦ (novosibirskInitDensityPeriod1_benchmark i).2.1 _)]
    refine (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ hpt i _ (cellCenter_mem_Icc j)) (spaceStep_pos N).le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, spaceStep_def,
      one_div_mul_eq_div, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne N))]
  exact (Finset.sum_le_sum fun i _ ↦ hcomp i).trans_eq
    (by rw [sum_sircCompartment]; dsimp only [B]; norm_num)
private lemma discFPK_novosibirsk_of_grid {M N : ℕ} [NeZero M] [NeZero N] (hN2 : 2 ≤ N)
    (hcfl_d : (spaceStep N) ^ 2 ≤ 4 * timeStep novosibirskHorizonT M * novosibirskSigma ^ 2)
    (hcfl_a : timeStep novosibirskHorizonT M * (1 / 10) ≤ spaceStep N / 4)
    (hγ_s : 2 * timeStep novosibirskHorizonT M * novosibirskGammaPeriod1 ≤ 1)
    (hδ_s : 2 * timeStep novosibirskHorizonT M * novosibirskDeltaPeriod1 ≤ 1)
    (hβμ_s : 2 * timeStep novosibirskHorizonT M *
      (novosibirskBetaPeriod1 * (263 / spaceStep N) + novosibirskMuPeriod1) ≤ 1) :
    ∃ (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
      (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ),
      α .S ⟨1, Nat.succ_lt_succ (NeZero.pos M)⟩ ⟨1, Nat.succ_lt_succ (NeZero.pos N)⟩ ≠ 0 ∧
      SatisfiesDiscCFL novosibirskHorizonT M N (fun _ ↦ novosibirskSigma) α ∧
      SatisfiesDiscZeroBoundaryControl α ∧
      IsDiscFPKSIRCSolution novosibirskHorizonT novosibirskBetaPeriod1 novosibirskMuPeriod1
        novosibirskEpsPeriod1 novosibirskGammaPeriod1 novosibirskDeltaPeriod1
        (fun _ ↦ novosibirskSigma) novosibirskInitDensityPeriod1 m α ∧
      (∀ m', IsDiscFPKSIRCSolution novosibirskHorizonT novosibirskBetaPeriod1 novosibirskMuPeriod1
        novosibirskEpsPeriod1 novosibirskGammaPeriod1 novosibirskDeltaPeriod1
        (fun _ ↦ novosibirskSigma) novosibirskInitDensityPeriod1 m' α → m' = m) ∧
      (∀ (i : SIRCCompartment) (k : Fin (M + 1)) (j : Fin N), 0 ≤ m i k j) ∧
      (∀ k : Fin (M + 1), (∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i k) x) =
        ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i 0) x) ∧
      (∀ i : SIRCCompartment,
        (Finset.univ.sup' Finset.univ_nonempty
          fun k : Fin (M + 1) ↦ gridL1Norm (spaceStep N) (m i k)) ≤
          gridL1Norm (spaceStep N) (m i 0) + novosibirskHorizonT *
            (Finset.univ.sup' Finset.univ_nonempty fun s : Fin M ↦ gridL1Norm (spaceStep N)
              (discSIRCReaction novosibirskBetaPeriod1 novosibirskMuPeriod1 novosibirskEpsPeriod1
                novosibirskGammaPeriod1 novosibirskDeltaPeriod1 (fun l ↦ m l s.castSucc) i))) := by
  let α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ :=
    fun _ _ r ↦ if r = 0 ∨ r = Fin.last N then 0 else 1 / 10
  have hT : 0 < novosibirskHorizonT := by rw [novosibirskHorizonT_def]; norm_num
  have hτ := timeStep_pos_of_pos hT M; have hh := spaceStep_pos N
  have hbc : SatisfiesDiscZeroBoundaryControl α := fun _ _ ↦ by simp [α]
  have hcfl : SatisfiesDiscCFL novosibirskHorizonT M N (fun _ ↦ novosibirskSigma) α := by
    refine ⟨fun _ ↦ hcfl_d, fun _ _ r ↦ ?_⟩; dsimp only [α]; split_ifs
    · simp only [abs_zero, mul_zero]; positivity
    · rwa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
  obtain ⟨m, hm, huniq⟩ := existsUnique_isDiscFPKSIRCSolution hT
    novosibirskBetaPeriod1 novosibirskMuPeriod1 novosibirskEpsPeriod1
    novosibirskGammaPeriod1 novosibirskDeltaPeriod1 hcfl.1 novosibirskInitDensityPeriod1 α
  have hβ : 0 ≤ novosibirskBetaPeriod1 := by rw [novosibirskBetaPeriod1_def]; norm_num
  have hdiv := div_le_div_of_nonneg_right (novosibirskInitDensityPeriod1_sum_le (N := N)) hh.le
  have hapriori := (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_mul_of_nonneg_left hdiv hβ) _) (by positivity)).trans hβμ_s
  refine ⟨α, m, ?_, hcfl, hbc, hm, huniq, ?_,
    hm.integral_reconSpace_sum_eq_initial hT hbc, hm.sup_gridL1Norm_le hT hcfl hbc⟩
  · have hne : ¬((⟨1, Nat.succ_lt_succ (NeZero.pos N)⟩ : Fin (N + 1)) = 0 ∨
        (⟨1, Nat.succ_lt_succ (NeZero.pos N)⟩ : Fin (N + 1)) = Fin.last N) := by
      rintro (h | h) <;> [exact absurd (congrArg Fin.val h) (by simp);
        { have hv := congrArg Fin.val h; simp at hv; omega }]
    simp only [α, hne, ↓reduceIte]; exact one_div_ne_zero (by norm_num)
  · exact hm.nonneg_of_apriori_cfl hT hβ (by rw [novosibirskMuPeriod1_def]; norm_num)
      (by rw [novosibirskGammaPeriod1_def]; norm_num)
      (by rw [novosibirskDeltaPeriod1_def]; norm_num)
      ⟨by rw [novosibirskEpsPeriod1_def]; norm_num, by rw [novosibirskEpsPeriod1_def]; norm_num⟩
      (fun i _ ↦ (novosibirskInitDensityPeriod1_benchmark i).2.1 _) hcfl hbc hγ_s hδ_s hapriori
/-- Joint discrete FPK-SIRC benchmark on the Novosibirsk Period 1 regional COVID-19 dataset
(`T = 100`, `σ^2 = 0.2`, `novosibirskInitDensityPeriod1`) over the concrete grid
`M = 3200000`, `N = 200` with nonzero interior drift `α`: unique solvability, purely *a priori*
global nonnegativity, exact reconstructed total mass conservation, and the uniform-in-time discrete
$L^1(0, 1)$ stability bound all hold simultaneously. -/
theorem novosibirskDiscFPK_benchmark :
    ∃ (α : SIRCCompartment → Fin (3200000 + 1) → Fin (200 + 1) → ℝ)
      (m : SIRCCompartment → Fin (3200000 + 1) → Fin 200 → ℝ),
      α .S ⟨1, Nat.succ_lt_succ (NeZero.pos 3200000)⟩
        ⟨1, Nat.succ_lt_succ (NeZero.pos 200)⟩ ≠ 0 ∧
      SatisfiesDiscCFL novosibirskHorizonT 3200000 200 (fun _ ↦ novosibirskSigma) α ∧
      SatisfiesDiscZeroBoundaryControl α ∧
      IsDiscFPKSIRCSolution novosibirskHorizonT novosibirskBetaPeriod1 novosibirskMuPeriod1
        novosibirskEpsPeriod1 novosibirskGammaPeriod1 novosibirskDeltaPeriod1
        (fun _ ↦ novosibirskSigma) novosibirskInitDensityPeriod1 m α ∧
      (∀ m', IsDiscFPKSIRCSolution novosibirskHorizonT novosibirskBetaPeriod1 novosibirskMuPeriod1
        novosibirskEpsPeriod1 novosibirskGammaPeriod1 novosibirskDeltaPeriod1
        (fun _ ↦ novosibirskSigma) novosibirskInitDensityPeriod1 m' α → m' = m) ∧
      (∀ (i : SIRCCompartment) (k : Fin (3200000 + 1)) (j : Fin 200), 0 ≤ m i k j) ∧
      (∀ k : Fin (3200000 + 1),
        (∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i k) x) =
          ∫ x in (0 : ℝ)..1, ∑ i : SIRCCompartment, reconSpace (m i 0) x) ∧
      (∀ i : SIRCCompartment,
        (Finset.univ.sup' Finset.univ_nonempty
          fun k : Fin (3200000 + 1) ↦ gridL1Norm (spaceStep 200) (m i k)) ≤
          gridL1Norm (spaceStep 200) (m i 0) + novosibirskHorizonT *
            (Finset.univ.sup' Finset.univ_nonempty fun s : Fin 3200000 ↦ gridL1Norm (spaceStep 200)
              (discSIRCReaction novosibirskBetaPeriod1 novosibirskMuPeriod1 novosibirskEpsPeriod1
                novosibirskGammaPeriod1 novosibirskDeltaPeriod1 (fun l ↦ m l s.castSucc) i))) :=
  discFPK_novosibirsk_of_grid (by omega)
    (by rw [spaceStep_def, timeStep_def, novosibirskHorizonT_def, novosibirskSigma_sq]; norm_num)
    (by rw [spaceStep_def, timeStep_def, novosibirskHorizonT_def]; norm_num)
    (by rw [timeStep_def, novosibirskHorizonT_def, novosibirskGammaPeriod1_def]; norm_num)
    (by rw [timeStep_def, novosibirskHorizonT_def, novosibirskDeltaPeriod1_def]; norm_num)
    (by rw [timeStep_def, spaceStep_def, novosibirskHorizonT_def, novosibirskBetaPeriod1_def,
          novosibirskMuPeriod1_def]; norm_num)

end Papers.arxiv_2112_12313
