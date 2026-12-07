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

public import Papers.arxiv_2112_12313.DiscreteFPK
public import Papers.arxiv_2112_12313.DiscreteHJB

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Discrete External Corrective Control, Iterative Optimality Step, and Regional Benchmarks

Lean 4 formalization (under standard Lean axioms) of Section 4.3 (Eqs. (61)–(64),
lines 726–753), the iterative forward-backward optimal-control step (`Section 4.2` steps 1–7,
lines 715–724 & `Section 4.3` line 752), and concrete Novosibirsk regional benchmarks
(`Section 4.4`–`Section 4.5`) from Petrakova and Krivorotko, *Mean field game for modeling of
COVID-19 spread* (`ArticleMFG_COVID.tex`).

## Main declarations

- **Discrete external corrective control (Eq. (61))**:
  `discTotalControlWithExternal`, `discTotalControlWithExternal_correctiveControl_of_nonpos`,
  `discTotalControlWithExternal_correctiveControl_of_pos`,
  `SatisfiesDiscZeroBoundaryControl.discTotalControlWithExternal_correctiveControl`,
  `SatisfiesDiscCFL.discTotalControlWithExternal_correctiveControl`.
- **Discrete external objective, Lagrangian, and optimality (Eqs. (62)–(64))**:
  `discExternalMfgCostFunctional`, `discExternalMfgLagrangian`,
  `SatisfiesDiscExternalControlOptimality`, `discExternalOptimality_correctiveControl_of_neg`,
  `discExternalOptimality_correctiveControl_of_pos`.
- **Iterative forward-backward policy update (`Section 4.2` steps 1–7, `Section 4.3`)**:
  `discMfgIteratePolicy`, `discMfgIteratePolicy_fixed_iff`.
- **Novosibirsk continuous and discrete benchmarks (`Sections 4.4–4.5`)**:
  `novosibirskTestMultiplier`, `novosibirskTestMultiplier_benchmark`,
  `novosibirskDiscExternal_benchmark`.

## Source correspondence

- `ArticleMFG_COVID.tex`, Section 4.2 (steps 1–7), Section 4.3
  (Eqs. (61)–(64)), and Sections 4.4–4.5 (Cases (1)–(3)).

## Formalization Notes

None.
-/

public section

open scoped ContDiff

namespace Papers.arxiv_2112_12313

/-! ### 1. Discrete Total Control with External Influence (Eq. (61)) -/

section DiscreteExternal

/-- Total discrete interface control
$\alpha_{k,r}^{i,h} = \hat{\alpha}_{k,r}^{i,h} + \rho^i(\hat{\alpha}_{k,r}^{i,h}, t_k, x_r)$
from Eq. (61). -/
noncomputable def discTotalControlWithExternal {M N : ℕ}
    (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (T : ℝ) (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) : ℝ :=
  αHat i k r + ρ i (αHat i k r) (timeNode T M k.1) (spaceInterface N r.1)

theorem discTotalControlWithExternal_def {M N : ℕ}
    (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (T : ℝ) (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) :
    discTotalControlWithExternal ρ αHat T i k r =
      αHat i k r + ρ i (αHat i k r) (timeNode T M k.1) (spaceInterface N r.1) := by rfl

@[simp, grind =]
theorem discTotalControlWithExternal_zero_external {M N : ℕ}
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (T : ℝ) (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) :
    discTotalControlWithExternal 0 αHat T i k r = αHat i k r := by
  simp [discTotalControlWithExternal_def]

/-- Piecewise evaluation of `discTotalControlWithExternal (correctiveControl c₃)` when
`αHat i k r ≤ 0`. -/
theorem discTotalControlWithExternal_correctiveControl_of_nonpos {M N : ℕ}
    (c₃ : SIRCCompartment → ℝ) (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (T : ℝ) (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1))
    (hnonpos : αHat i k r ≤ 0) :
    discTotalControlWithExternal (correctiveControl c₃) αHat T i k r = αHat i k r := by
  rw [discTotalControlWithExternal_def, correctiveControl_of_nonpos c₃ i _ _ hnonpos, add_zero]

/-- Piecewise evaluation of `discTotalControlWithExternal (correctiveControl c₃)` when
`0 < αHat i k r`. -/
theorem discTotalControlWithExternal_correctiveControl_of_pos {M N : ℕ}
    (c₃ : SIRCCompartment → ℝ) (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (T : ℝ) (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1))
    (hpos : 0 < αHat i k r) :
    discTotalControlWithExternal (correctiveControl c₃) αHat T i k r =
      (1 - c₃ i) * αHat i k r := by
  rw [discTotalControlWithExternal_def, correctiveControl_of_pos c₃ i _ _ hpos]
  ring

/-- Homogeneous zero boundary drift is preserved under `discTotalControlWithExternal` with
`correctiveControl c₃`. -/
theorem SatisfiesDiscZeroBoundaryControl.discTotalControlWithExternal_correctiveControl {M N : ℕ}
    {αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hbc : SatisfiesDiscZeroBoundaryControl αHat) (c₃ : SIRCCompartment → ℝ) (T : ℝ) :
    SatisfiesDiscZeroBoundaryControl
      (discTotalControlWithExternal (correctiveControl c₃) αHat T) := by
  rw [satisfiesDiscZeroBoundaryControl_iff]
  have hbc' := satisfiesDiscZeroBoundaryControl_iff.mp hbc
  intro i k
  refine ⟨?_, ?_⟩
  · rw [discTotalControlWithExternal_correctiveControl_of_nonpos c₃ αHat T i k 0
      (le_of_eq (hbc' i k).1), (hbc' i k).1]
  · rw [discTotalControlWithExternal_correctiveControl_of_nonpos c₃ αHat T i k (Fin.last N)
      (le_of_eq (hbc' i k).2), (hbc' i k).2]

/-- Discrete Courant–Friedrichs–Lewy stability `SatisfiesDiscCFL` is preserved under
`discTotalControlWithExternal (correctiveControl c₃)` whenever `0 < T` and `c₃ i ∈ [0, 2]`. -/
theorem SatisfiesDiscCFL.discTotalControlWithExternal_correctiveControl {T : ℝ} {M N : ℕ}
    {σ : SIRCCompartment → ℝ}
    {αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hcfl : SatisfiesDiscCFL T M N σ αHat) (hT : 0 < T) (c₃ : SIRCCompartment → ℝ)
    (hc₃ : ∀ i : SIRCCompartment, c₃ i ∈ Set.Icc (0 : ℝ) 2) :
    SatisfiesDiscCFL T M N σ (discTotalControlWithExternal (correctiveControl c₃) αHat T) := by
  rw [satisfiesDiscCFL_iff]
  have hcfl' := satisfiesDiscCFL_iff.mp hcfl
  refine ⟨hcfl'.1, fun i k r ↦ ?_⟩
  have hτ : 0 ≤ timeStep T M := by
    rw [timeStep_def]; exact div_nonneg hT.le (Nat.cast_nonneg M)
  have habs_le :
      |discTotalControlWithExternal (correctiveControl c₃) αHat T i k.succ r| ≤
        |αHat i k.succ r| := by
    by_cases hpos : 0 < αHat i k.succ r
    · rw [discTotalControlWithExternal_correctiveControl_of_pos c₃ αHat T i k.succ r hpos,
        abs_mul, abs_of_pos hpos]
      have hc1 : |1 - c₃ i| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [(hc₃ i).1, (hc₃ i).2]
      exact mul_le_of_le_one_left hpos.le hc1
    · push Not at hpos
      rw [discTotalControlWithExternal_correctiveControl_of_nonpos c₃ αHat T i k.succ r hpos]
  exact (mul_le_mul_of_nonneg_left habs_le hτ).trans (hcfl'.2 i k r)

/-! ### 2. Discrete External Objective, Lagrangian, and Optimality (Eqs. (62)–(64))
-/

/-- Discrete Mean Field Game cost functional `J^h(m^h, \hat{\alpha}^h)` under external influence
(Eqs. (62)–(63)), evaluating the strategy cost on the individual policy
`\hat{\alpha}^h` while the density `m^h` evolves under the total controlled drift. -/
noncomputable def discExternalMfgCostFunctional (T : ℝ) {M N : ℕ} (c₁ c₂ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) : ℝ :=
  discMfgCostFunctional T c₁ c₂ m αHat

theorem discExternalMfgCostFunctional_def (T : ℝ) {M N : ℕ} (c₁ c₂ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    discExternalMfgCostFunctional T c₁ c₂ m αHat = discMfgCostFunctional T c₁ c₂ m αHat := by rfl

@[simp, grind =]
theorem discExternalMfgCostFunctional_apply (T : ℝ) {M N : ℕ} (c₁ c₂ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ) :
    discExternalMfgCostFunctional T c₁ c₂ m αHat =
      (∑ i : SIRCCompartment, ∑ k : Fin M, ∑ j : Fin N,
        (discRunningCost T αHat i k j * m i k.castSucc j +
          statePayment c₁ c₂ i (timeNode T M k.1) (cellCenter N (j : ℤ))
            (m i k.castSucc j)) * timeStep T M * spaceStep N) +
        ∑ j : Fin N, spaceStep N * ((m .I (Fin.last M) j) ^ 2 / 2) := by
  rw [discExternalMfgCostFunctional_def, discMfgCostFunctional_def]

/-- Discrete Mean Field Game saddle-point Lagrangian under external corrective control `\rho`
(Eq. (64)): the individual cost depends on `\hat{\alpha}^h`, while the weak FPK constraint
uses `\alpha^h = \hat{\alpha}^h + \rho(\hat{\alpha}^h)`. -/
noncomputable def discExternalMfgLagrangian (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (σ c₁ c₂ : SIRCCompartment → ℝ) (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) : ℝ :=
  discExternalMfgCostFunctional T c₁ c₂ m αHat -
    ∑ i : SIRCCompartment,
      discWeakResidual T β μ ε γ δ σ m (discTotalControlWithExternal ρ αHat T) v i

theorem discExternalMfgLagrangian_def (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (σ c₁ c₂ : SIRCCompartment → ℝ) (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    discExternalMfgLagrangian T β μ ε γ δ σ c₁ c₂ ρ m αHat v =
      discExternalMfgCostFunctional T c₁ c₂ m αHat -
        ∑ i : SIRCCompartment,
          discWeakResidual T β μ ε γ δ σ m (discTotalControlWithExternal ρ αHat T) v i := by rfl

@[simp, grind =]
theorem discExternalMfgLagrangian_zero_external (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N]
    (σ c₁ c₂ : SIRCCompartment → ℝ)
    (m : SIRCCompartment → Fin (M + 1) → Fin N → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    discExternalMfgLagrangian T β μ ε γ δ σ c₁ c₂ 0 m αHat v =
      discMfgLagrangian T β μ ε γ δ σ c₁ c₂ m αHat v := by
  have htot : discTotalControlWithExternal (0 : SIRCCompartment → ℝ → ℝ → ℝ → ℝ) αHat T =
      αHat := by
    ext i k r; simp [discTotalControlWithExternal_def]
  rw [discExternalMfgLagrangian_def, discExternalMfgCostFunctional_def, htot,
    discMfgLagrangian_def]

/-- First-order discrete external control optimality condition (Eqs. (29), (60), (64)):
$\partial_{\hat{\alpha}} F_i(\hat{\alpha}_{k+1, r}^i) +
  (1 + \partial_{\hat{\alpha}} \rho_i(\hat{\alpha}_{k+1, r}^i, t_{k+1}, x_r))
  (v_{k+1, r + 1/2}^i - v_{k+1, r - 1/2}^i) / h = 0$ at interior interfaces `1 ≤ r < N`. -/
def SatisfiesDiscExternalControlOptimality (T : ℝ) {M N : ℕ}
    (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) : Prop :=
  ∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
    DifferentiableAt ℝ (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
      (αHat i k.succ r) ∧
    strategyCostDeriv (αHat i k.succ r) +
      (1 + deriv (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
        (αHat i k.succ r)) *
      ((v i k.succ ⟨r.1, hrN⟩ -
        v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
        spaceStep N) = 0

theorem satisfiesDiscExternalControlOptimality_def (T : ℝ) {M N : ℕ}
    (ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ)
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    SatisfiesDiscExternalControlOptimality T ρ αHat v =
      (∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
        DifferentiableAt ℝ (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
          (αHat i k.succ r) ∧
        strategyCostDeriv (αHat i k.succ r) +
          (1 + deriv (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
            (αHat i k.succ r)) *
          ((v i k.succ ⟨r.1, hrN⟩ -
            v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
            spaceStep N) = 0) := by rfl

@[simp, grind =]
theorem satisfiesDiscExternalControlOptimality_iff (T : ℝ) {M N : ℕ}
    {ρ : SIRCCompartment → ℝ → ℝ → ℝ → ℝ}
    {αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ} :
    SatisfiesDiscExternalControlOptimality T ρ αHat v ↔
      ∀ (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N),
        DifferentiableAt ℝ (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
          (αHat i k.succ r) ∧
        strategyCostDeriv (αHat i k.succ r) +
          (1 + deriv (fun a ↦ ρ i a (timeNode T M k.succ.1) (spaceInterface N r.1))
            (αHat i k.succ r)) *
          ((v i k.succ ⟨r.1, hrN⟩ -
            v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
            spaceStep N) = 0 := Iff.rfl

theorem satisfiesDiscExternalControlOptimality_zero (T : ℝ) {M N : ℕ}
    (αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ) :
    SatisfiesDiscExternalControlOptimality T 0 αHat v ↔
      SatisfiesDiscControlOptimality αHat v := by
  simp [satisfiesDiscExternalControlOptimality_iff, satisfiesDiscControlOptimality_iff]

/-- Piecewise characterization of discrete external optimality with `correctiveControl c₃` in the
compliant regime `αHat i k.succ r < 0`: `αHat` coincides with `discOptimalControl v`. -/
theorem discExternalOptimality_correctiveControl_of_neg (T : ℝ) {M N : ℕ}
    (c₃ : SIRCCompartment → ℝ)
    {αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    (hopt : SatisfiesDiscExternalControlOptimality T (correctiveControl c₃) αHat v)
    (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N)
    (hneg : αHat i k.succ r < 0) :
    αHat i k.succ r = discOptimalControl v i k.succ r := by
  have heq := (hopt i k r hr0 hrN).2
  rw [(hasDerivAt_correctiveControl_of_neg c₃ i _ _ hneg).deriv] at heq
  have hval : strategyCostDeriv (αHat i k.succ r) =
      -(v i k.succ ⟨r.1, hrN⟩ -
          v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
        spaceStep N := by rw [neg_div]; linarith
  simp only [discOptimalControl_def, hr0, hrN, and_self, ↓reduceDIte, ← hval,
    invStrategyCostDeriv_strategyCostDeriv]

/-- Piecewise characterization of discrete external optimality with `correctiveControl c₃` in the
non-compliant regime `0 < αHat i k.succ r`: `αHat` solves
`strategyCostDeriv (αHat) + (1 - c₃ i) (v_{r+1/2} - v_{r-1/2}) / h = 0`. -/
theorem discExternalOptimality_correctiveControl_of_pos (T : ℝ) {M N : ℕ}
    (c₃ : SIRCCompartment → ℝ)
    {αHat : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    {v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ}
    (hopt : SatisfiesDiscExternalControlOptimality T (correctiveControl c₃) αHat v)
    (i : SIRCCompartment) (k : Fin M) (r : Fin (N + 1)) (hr0 : 1 ≤ r.1) (hrN : r.1 < N)
    (hpos : 0 < αHat i k.succ r) :
    αHat i k.succ r =
      invStrategyCostDeriv (-(1 - c₃ i) *
        ((v i k.succ ⟨r.1, hrN⟩ -
          v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
          spaceStep N)) := by
  have heq := (hopt i k r hr0 hrN).2
  rw [(hasDerivAt_correctiveControl_of_pos c₃ i _ _ hpos).deriv] at heq
  have hval : strategyCostDeriv (αHat i k.succ r) =
      -(1 - c₃ i) *
        ((v i k.succ ⟨r.1, hrN⟩ -
          v i k.succ ⟨r.1 - 1, Nat.lt_trans (Nat.sub_lt hr0 Nat.one_pos) hrN⟩) /
          spaceStep N) := by linarith
  rw [← hval, invStrategyCostDeriv_strategyCostDeriv]

end DiscreteExternal

/-! ### 3. Forward-Backward Discrete MFG Iterative Step (`Section 4.2` Steps 1–7) -/

section IterativeStep

variable (T β μ ε γ δ : ℝ) {M N : ℕ} [NeZero N] (σ c₁ c₂ : SIRCCompartment → ℝ)
  (m₀ : SIRCCompartment → ℝ → ℝ)

/-- One forward-backward policy-update step of the iterative algorithm (`Section 4.2` steps 1–7,
lines 715–724): starting from `α i 0 r = 0` at `k = 0`, compute the forward discrete FPK density
`m = solveDiscFPKSIRC ... α`, solve the backward scaled adjoint HJB system
`v = solveDiscHJBScaled ... m α`, and update `α i k r` (`k ≥ 1`) to `discOptimalControl v i k r`. -/
noncomputable def discMfgIteratePolicy
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) : ℝ :=
  if k = 0 then 0
  else
    let m := solveDiscFPKSIRC T β μ ε γ δ σ m₀ α
    let v := solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂ m α
    discOptimalControl v i k r

theorem discMfgIteratePolicy_def
    (α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ)
    (i : SIRCCompartment) (k : Fin (M + 1)) (r : Fin (N + 1)) :
    discMfgIteratePolicy T β μ ε γ δ σ c₁ c₂ m₀ α i k r =
      if k = 0 then 0
      else discOptimalControl
        (solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂
          (solveDiscFPKSIRC T β μ ε γ δ σ m₀ α) α) i k r := by rfl

/-- Fixed-point characterization of `discMfgIteratePolicy`: under `0 < T` and the diffusion
Courant–Friedrichs–Lewy condition `h^2 ≤ 4 τ σ_i^2`, a policy `α` satisfying `α i 0 r = 0` is a
fixed point of `discMfgIteratePolicy` if and only if there exist `m` and `v` jointly solving the
discrete FPK-SIRC scheme (`IsDiscFPKSIRCSolution`), the scaled discrete adjoint HJB system
(`IsDiscHJBScaledSolution`), discrete control optimality (`SatisfiesDiscControlOptimality`), and
zero boundary drift (`SatisfiesDiscZeroBoundaryControl`). -/
theorem discMfgIteratePolicy_fixed_iff [NeZero M] (hT : 0 < T)
    (hcfl_diff : ∀ i : SIRCCompartment, (spaceStep N) ^ 2 ≤ 4 * timeStep T M * (σ i) ^ 2)
    {α : SIRCCompartment → Fin (M + 1) → Fin (N + 1) → ℝ}
    (hinit : ∀ (i : SIRCCompartment) (r : Fin (N + 1)), α i 0 r = 0) :
    discMfgIteratePolicy T β μ ε γ δ σ c₁ c₂ m₀ α = α ↔
      ∃ (m v : SIRCCompartment → Fin (M + 1) → Fin N → ℝ),
        IsDiscFPKSIRCSolution T β μ ε γ δ σ m₀ m α ∧
        IsDiscHJBScaledSolution T β μ ε γ δ σ c₁ c₂ m α v ∧
        SatisfiesDiscControlOptimality α v ∧
        SatisfiesDiscZeroBoundaryControl α := by
  constructor
  · intro hfix
    let m := solveDiscFPKSIRC T β μ ε γ δ σ m₀ α
    let v := solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂ m α
    refine ⟨m, v, isDiscFPKSIRCSolution_solveDiscFPKSIRC hT β μ ε γ δ hcfl_diff m₀ α,
      isDiscHJBScaledSolution_solveDiscHJBScaled β μ ε γ δ c₁ c₂ m α hT hcfl_diff, ?_, ?_⟩
    · rw [satisfiesDiscControlOptimality_iff]
      intro i k r hr0 hrN
      have hα := congrFun (congrFun (congrFun hfix i) k.succ) r
      rw [discMfgIteratePolicy_def, ite_eq_right (Fin.succ_ne_zero k)] at hα
      rw [← hα]
      exact satisfiesDiscControlOptimality_iff.mp
        (satisfiesDiscControlOptimality_discOptimalControl v) i k r hr0 hrN
    · rw [satisfiesDiscZeroBoundaryControl_iff]
      intro i k
      rcases k with ⟨_ | q, hk⟩
      · have hk0 : (⟨0, hk⟩ : Fin (M + 1)) = 0 := rfl
        rw [hk0]; exact ⟨hinit i 0, hinit i (Fin.last N)⟩
      · have hk_ne : (⟨q + 1, hk⟩ : Fin (M + 1)) ≠ 0 := by
          intro h0; exact Nat.succ_ne_zero q (congrArg Fin.val h0)
        have h0 := congrFun (congrFun (congrFun hfix i) ⟨q + 1, hk⟩) 0
        have hN := congrFun (congrFun (congrFun hfix i) ⟨q + 1, hk⟩) (Fin.last N)
        rw [discMfgIteratePolicy_def, ite_eq_right hk_ne, discOptimalControl_zero_interface] at h0
        rw [discMfgIteratePolicy_def, ite_eq_right hk_ne, discOptimalControl_last_interface] at hN
        exact ⟨h0.symm, hN.symm⟩
  · rintro ⟨m, v, hm, hv, hopt, hbc⟩
    have hm_eq := eq_solveDiscFPKSIRC_of_isDiscFPKSIRCSolution hT hcfl_diff hm
    obtain ⟨_, _, hv_uniq⟩ := existsUnique_isDiscHJBScaledSolution β μ ε γ δ c₁ c₂ m α hT hcfl_diff
    have hv_eq : v = solveDiscHJBScaled T β μ ε γ δ σ c₁ c₂ m α :=
      (hv_uniq v hv).trans (hv_uniq _
        (isDiscHJBScaledSolution_solveDiscHJBScaled β μ ε γ δ c₁ c₂ m α hT hcfl_diff)).symm
    ext i k r
    rw [discMfgIteratePolicy_def, ← hm_eq, ← hv_eq]
    rcases k with ⟨_ | q, hk⟩
    · have hk0 : (⟨0, hk⟩ : Fin (M + 1)) = 0 := rfl
      rw [hk0, ite_eq_left rfl, hinit i r]
    · let s : Fin M := ⟨q, Nat.lt_of_succ_lt_succ hk⟩
      have hs_eq : (⟨q + 1, hk⟩ : Fin (M + 1)) = s.succ := rfl
      rw [hs_eq, ite_eq_right (Fin.succ_ne_zero s)]
      exact ((existsUnique_discControlOptimality_and_zeroBoundary v).2.2 α hopt
        (fun l j ↦ satisfiesDiscZeroBoundaryControl_iff.mp hbc l j.succ) i s r).symm

end IterativeStep

/-! ### 4. Novosibirsk Continuous and Discrete External-Control Benchmarks (`Sections 4.4–4.5`) -/

section RegionalBenchmarks

/-- Spatially non-constant smooth test multiplier on `[0, novosibirskHorizonT] × [0, 1]` built from
the Novosibirsk Period 1 benchmark spatial densities and vanishing at the terminal horizon
`t = novosibirskHorizonT`. -/
noncomputable def novosibirskTestMultiplier (i : SIRCCompartment) (t x : ℝ) : ℝ :=
  (novosibirskHorizonT - t) * novosibirskInitDensityPeriod1 i x

theorem novosibirskTestMultiplier_def (i : SIRCCompartment) (t x : ℝ) :
    novosibirskTestMultiplier i t x =
      (novosibirskHorizonT - t) * novosibirskInitDensityPeriod1 i x := by rfl

/-- Joint Novosibirsk benchmark verification: `novosibirskTestMultiplier` is smooth (`C^∞`) on
`ℝ × ℝ`, vanishes identically at `t = novosibirskHorizonT`, satisfies homogeneous Neumann boundary
conditions `SatisfiesNeumannBC`, and induces a unique optimal feedback control `optimalControl`
that satisfies both `SatisfiesControlOptimality` and `SatisfiesZeroBoundaryControl` (preserved
under external `correctiveControl novosibirskC3`). -/
theorem novosibirskTestMultiplier_benchmark :
    (∀ i : SIRCCompartment, ContDiff ℝ ⊤ (Function.uncurry (novosibirskTestMultiplier i))) ∧
    (∀ i : SIRCCompartment, ∀ x : ℝ, novosibirskTestMultiplier i novosibirskHorizonT x = 0) ∧
    SatisfiesNeumannBC novosibirskTestMultiplier novosibirskHorizonT ∧
    SatisfiesControlOptimality (optimalControl novosibirskTestMultiplier)
      novosibirskTestMultiplier novosibirskHorizonT ∧
    SatisfiesZeroBoundaryControl (optimalControl novosibirskTestMultiplier)
      novosibirskHorizonT ∧
    SatisfiesZeroBoundaryControl
      (totalControlWithExternal (correctiveControl novosibirskC3)
        (optimalControl novosibirskTestMultiplier))
      novosibirskHorizonT := by
  have hneumann : SatisfiesNeumannBC novosibirskTestMultiplier novosibirskHorizonT := by
    rw [satisfiesNeumannBC_iff]
    intro i t _
    have hbench := novosibirskInitDensityPeriod1_benchmark i
    have hd0 : HasDerivAt (novosibirskInitDensityPeriod1 i) 0 0 :=
      (hbench.1.differentiable (by simp) 0).hasDerivAt.congr_deriv hbench.2.2.1
    have hd1 : HasDerivAt (novosibirskInitDensityPeriod1 i) 0 1 :=
      (hbench.1.differentiable (by simp) 1).hasDerivAt.congr_deriv hbench.2.2.2.1
    refine ⟨?_, ?_⟩
    · simpa only [novosibirskTestMultiplier_def, mul_zero] using
        hd0.const_mul (novosibirskHorizonT - t)
    · simpa only [novosibirskTestMultiplier_def, mul_zero] using
        hd1.const_mul (novosibirskHorizonT - t)
  have hv_diff : ∀ i : SIRCCompartment, ∀ t ∈ Set.Icc 0 novosibirskHorizonT,
      ∀ x ∈ Set.Icc 0 1, DifferentiableAt ℝ (fun y ↦ novosibirskTestMultiplier i t y) x := by
    intro i t _ x _
    exact (((novosibirskInitDensityPeriod1_benchmark i).1.differentiable (by simp) x).const_mul
      (novosibirskHorizonT - t))
  have hzeroBC := satisfiesZeroBoundaryControl_optimalControl hneumann
  refine ⟨?_, ?_, hneumann,
    satisfiesControlOptimality_optimalControl novosibirskTestMultiplier novosibirskHorizonT hv_diff,
    hzeroBC, hzeroBC.totalControlWithExternal_correctiveControl novosibirskC3⟩
  · intro i
    have h : Function.uncurry (novosibirskTestMultiplier i) =
        fun p : ℝ × ℝ ↦ (novosibirskHorizonT - p.1) * novosibirskInitDensityPeriod1 i p.2 := by rfl
    rw [h]
    exact (contDiff_const.sub contDiff_fst).mul
      ((novosibirskInitDensityPeriod1_benchmark i).1.comp contDiff_snd)
  · intro i x
    simp [novosibirskTestMultiplier_def]

/-- Joint discrete external-control benchmark for the Novosibirsk Period 3 Case (3) dataset
(`T = 100`, `σ^2 = 0.5`, `c_{3i} = 0.7`, `novosibirskInitDensityCase3` with `x_i^c = 0.5`,
`σ_i^c = 0.2`) on `M = 2000`, `N = 20`: the initial spatial densities are smooth, nonnegative,
satisfy homogeneous Neumann boundary conditions, and integrate to `1` across compartments, while
`discTotalControlWithExternal (correctiveControl novosibirskC3)` preserves both discrete zero
boundary drift and the discrete Courant–Friedrichs–Lewy stability condition. -/
theorem novosibirskDiscExternal_benchmark :
    (∀ i : SIRCCompartment, ContDiff ℝ ⊤ (novosibirskInitDensityCase3 i)) ∧
    (∀ i : SIRCCompartment, ∀ x : ℝ, 0 ≤ novosibirskInitDensityCase3 i x) ∧
    (∀ i : SIRCCompartment,
      deriv (novosibirskInitDensityCase3 i) 0 = 0 ∧
      deriv (novosibirskInitDensityCase3 i) 1 = 0) ∧
    (∑ i : SIRCCompartment, ∫ x in (0 : ℝ)..1, novosibirskInitDensityCase3 i x) = 1 ∧
    ∀ αHat : SIRCCompartment → Fin (2000 + 1) → Fin (20 + 1) → ℝ,
      SatisfiesDiscCFL novosibirskHorizonT 2000 20 (fun _ ↦ Real.sqrt (1 / 2)) αHat →
      SatisfiesDiscZeroBoundaryControl αHat →
      SatisfiesDiscCFL novosibirskHorizonT 2000 20 (fun _ ↦ Real.sqrt (1 / 2))
        (discTotalControlWithExternal (correctiveControl novosibirskC3) αHat
          novosibirskHorizonT) ∧
      SatisfiesDiscZeroBoundaryControl
        (discTotalControlWithExternal (correctiveControl novosibirskC3) αHat
          novosibirskHorizonT) := by
  have hprop_nn : ∀ i : SIRCCompartment, 0 ≤ novosibirskInitPropPeriod3 i := fun i ↦ by
    cases i <;> simp only [novosibirskInitPropPeriod3_S, novosibirskInitPropPeriod3_I,
      novosibirskInitPropPeriod3_R, novosibirskInitPropPeriod3_C] <;> norm_num
  have hxc : ((5 : ℝ) / 10) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hσc : (0 : ℝ) < (2 : ℝ) / 10 := by norm_num
  have hT : 0 < novosibirskHorizonT := by rw [novosibirskHorizonT_def]; norm_num
  have hc3 : ∀ i : SIRCCompartment, novosibirskC3 i ∈ Set.Icc (0 : ℝ) 2 := fun i ↦ by
    rw [novosibirskC3_apply]; exact ⟨by norm_num, by norm_num⟩
  have hcase3 : ∀ i : SIRCCompartment, novosibirskInitDensityCase3 i =
      initDensity (novosibirskInitPropPeriod3 i) ((5 : ℝ) / 10) ((2 : ℝ) / 10) :=
    fun i ↦ funext (novosibirskInitDensityCase3_def i)
  refine ⟨fun i ↦ by rw [hcase3]; exact contDiff_initDensity _ _ _,
    fun i ↦ by rw [hcase3]; exact initDensity_nonneg (hprop_nn i) hσc hxc,
    fun i ↦ by rw [hcase3]; exact ⟨deriv_initDensity_zero _ _ _, deriv_initDensity_one _ _ _⟩, ?_,
    fun αHat hcfl hbc ↦ ⟨hcfl.discTotalControlWithExternal_correctiveControl hT novosibirskC3 hc3,
      hbc.discTotalControlWithExternal_correctiveControl novosibirskC3 novosibirskHorizonT⟩⟩
  have hint : ∀ i : SIRCCompartment,
      ∫ x in (0 : ℝ)..1, novosibirskInitDensityCase3 i x = novosibirskInitPropPeriod3 i :=
    fun i ↦ by rw [hcase3]; exact integral_initDensity _ hσc hxc
  simp only [hint, sum_novosibirskInitPropPeriod3]

end RegionalBenchmarks

end Papers.arxiv_2112_12313
