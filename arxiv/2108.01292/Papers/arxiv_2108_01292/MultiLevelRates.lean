module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behzad Chitsaz, Ahmad Khonsari, Masoumeh
   Moradian, Aresh Dadlani, Mohammad Sadegh Talebi, "Scaling Power Management in Cloud Data
   Centers: A Multi-Level Continuous-Time MDP Approach", arXiv:2108.01292 (v2),
   https://arxiv.org/abs/2108.01292, DOI: https://doi.org/10.1109/TSC.2024.3354202. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.AverageCost
public import Papers.arxiv_2108_01292.LevelProbabilities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2108_01292.BasicCTMDP

/-!
# Multi-Level Transition Rates, Dwell-Scaled Rewards, and Unit-Level Recovery

Directional level transition rates, aggregated transition rate kernel, strict output-rate
positivity, dwell-scaled penalty reward, finite-state uniformization, exact unit-level recovery of
the basic CTMDP, and uniform state-aggregation baseline for cloud data center power management.

## Main declarations

- `rateBusyUp`, `rateBusyDown`, `rateIWUp`, `rateIWDown`, `rateBusyUpIWDown`, `rateBusyDownIWUp`,
  `rateBusyUpIWUp`: directional level transition rates $h_{+,\circ}, h_{-,\circ}, h_{\circ,+},
  h_{\circ,-}, h_{+,-}, h_{-,+}, h_{+,+}$, positive-part action invariance, nonnegativity, and
  boundary-conservation identities.
- `mlRate`, `mlNeighborSet`, `mlOutRate`, `mlOutRate_pos`, `mlReward`, `mlReward_nonpos`:
  aggregated transition rate $q^{\mathrm{ml}}(S' \mid S, A)$, total output rate
  $\Psi^{\mathrm{ml}}(S, A) > 0$, and dwell-scaled reward $r^{\mathrm{ml}}(S, A) \le 0$.
- `MLStateSub`, `mlActionRateKernel`, `isNonnegOffDiag_mlPolicyRate`,
  `outgoingRate_mlActionRateKernel_le`, `isRowStochasticKernel_uniformized_mlPolicy`: restriction
  of `mlRate` to `mlStateSpace` and Puterman uniformization into a row-stochastic kernel.
- `unitBusyEndpoint`, `isValidBusyPartition_unitBusyEndpoint`, `mlOutRate_unit_eq_basicOutRate`,
  `mlReward_unit_eq_basicReward`, `mlRate_unit_eq_basicRate`, `uniformAggRate`,
  `benchmarkDataCenter_joint_nonvacuity`: exact unit-level recovery ($K_{\mathrm{B}} =
  K_{\mathrm{I}} = 1$), uniform state aggregation, and intended-domain joint non-vacuity.

## Source correspondence

Formalizes Sections 5.2, 5.3, and the model-validation / uniform-aggregation constructions of
Section 6 (``, ``, ``) of `ArXiv_TSC_submission.tex`
(`arXiv:2108.01292v2`), including `\eqref{eq19}`, `\eqref{eq20}`, `\eqref{eq21}`, `\eqref{eq23}`,
`\eqref{eq24}`, `\eqref{eq25}`, `\eqref{eq26}`, and ``.

## Formalization Notes

None.
-/

public section
noncomputable section
open Finset ProbabilityTheory
open scoped BigOperators NNReal

namespace Papers.arxiv_2108_01292

/-! ### Directional Multi-Level Transition Rates and Boundary Conservation -/

section DirectionalDefs
variable (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)

/-- Upward busy-level rate $h_{+,\circ}(S, A^+)$ from $S = (B, I)$ to $(B + 1, I + A^-)$. -/
def rateBusyUp (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then
    lam * busyUpperBoundaryProb rho U S.1.toNat * (1 - iwLowerBoundaryProb lam mu gam rho U KI S A)
  else gam * max A 0 * (KI : ℝ) * busyUpperBoundaryProb rho U S.1.toNat *
    (1 - iwUpperBoundaryProb lam mu gam rho U KI S A)
/-- Definitional equation for `rateBusyUp`. -/
theorem rateBusyUp_def (S : ℤ × ℤ) (A : ℝ) : rateBusyUp lam mu gam rho U KI S A =
    if 0 ≤ S.2 then lam * busyUpperBoundaryProb rho U S.1.toNat *
      (1 - iwLowerBoundaryProb lam mu gam rho U KI S A)
    else gam * max A 0 * (KI : ℝ) * busyUpperBoundaryProb rho U S.1.toNat *
      (1 - iwUpperBoundaryProb lam mu gam rho U KI S A) := by rfl
/-- Evaluation of `rateBusyUp` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateBusyUp_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateBusyUp lam mu gam rho U KI S A = lam * busyUpperBoundaryProb rho U S.1.toNat *
      (1 - iwLowerBoundaryProb lam mu gam rho U KI S A) := by rw [rateBusyUp_def, ite_eq_left hI]
/-- Evaluation of `rateBusyUp` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateBusyUp_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateBusyUp lam mu gam rho U KI S A = gam * max A 0 * (KI : ℝ) *
      busyUpperBoundaryProb rho U S.1.toNat *
        (1 - iwUpperBoundaryProb lam mu gam rho U KI S A) := by
  rw [rateBusyUp_def, ite_eq_right (not_le.mpr hI)]
/-- Downward busy-level rate $h_{-,\circ}(S, A^+)$ from $S = (B, I)$ to $(B - 1, I + A^-)$. -/
def rateBusyDown (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then mu * (U S.1.toNat : ℝ) * busyLowerBoundaryProb rho U S.1.toNat *
    (1 - iwUpperBoundaryProb lam mu gam rho U KI S A) else 0
/-- Definitional equation for `rateBusyDown`. -/
theorem rateBusyDown_def (S : ℤ × ℤ) (A : ℝ) : rateBusyDown lam mu gam rho U KI S A =
    if 0 ≤ S.2 then mu * (U S.1.toNat : ℝ) * busyLowerBoundaryProb rho U S.1.toNat *
      (1 - iwUpperBoundaryProb lam mu gam rho U KI S A) else 0 := by rfl
/-- Evaluation of `rateBusyDown` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateBusyDown_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateBusyDown lam mu gam rho U KI S A = mu * (U S.1.toNat : ℝ) *
      busyLowerBoundaryProb rho U S.1.toNat *
        (1 - iwUpperBoundaryProb lam mu gam rho U KI S A) := by
  rw [rateBusyDown_def, ite_eq_left hI]
/-- Evaluation of `rateBusyDown` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateBusyDown_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateBusyDown lam mu gam rho U KI S A = 0 := by
  rw [rateBusyDown_def, ite_eq_right (not_le.mpr hI)]
/-- Upward I/W-level rate $h_{\circ,+}(S, A^+)$ from $S = (B, I)$ to $(B, I + 1 + A^-)$. -/
def rateIWUp (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then iwUpperBoundaryProb lam mu gam rho U KI S A * (gam * max A 0 * (KI : ℝ) +
    (1 - busyLowerBoundaryProb rho U S.1.toNat) * mu * busyMeanServersExclLower rho U S.1.toNat)
  else iwUpperBoundaryProb lam mu gam rho U KI S A * (mu * busyMeanServers rho U S.1.toNat +
    (1 - busyUpperBoundaryProb rho U S.1.toNat) * gam * max A 0 * (KI : ℝ))
/-- Definitional equation for `rateIWUp`. -/
theorem rateIWUp_def (S : ℤ × ℤ) (A : ℝ) : rateIWUp lam mu gam rho U KI S A =
    if 0 ≤ S.2 then iwUpperBoundaryProb lam mu gam rho U KI S A * (gam * max A 0 * (KI : ℝ) +
      (1 - busyLowerBoundaryProb rho U S.1.toNat) * mu * busyMeanServersExclLower rho U S.1.toNat)
    else iwUpperBoundaryProb lam mu gam rho U KI S A * (mu * busyMeanServers rho U S.1.toNat +
      (1 - busyUpperBoundaryProb rho U S.1.toNat) * gam * max A 0 * (KI : ℝ)) := by rfl
/-- Evaluation of `rateIWUp` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateIWUp_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateIWUp lam mu gam rho U KI S A = iwUpperBoundaryProb lam mu gam rho U KI S A *
      (gam * max A 0 * (KI : ℝ) + (1 - busyLowerBoundaryProb rho U S.1.toNat) * mu *
        busyMeanServersExclLower rho U S.1.toNat) := by rw [rateIWUp_def, ite_eq_left hI]
/-- Evaluation of `rateIWUp` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateIWUp_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateIWUp lam mu gam rho U KI S A = iwUpperBoundaryProb lam mu gam rho U KI S A *
      (mu * busyMeanServers rho U S.1.toNat +
        (1 - busyUpperBoundaryProb rho U S.1.toNat) * gam * max A 0 * (KI : ℝ)) := by
  rw [rateIWUp_def, ite_eq_right (not_le.mpr hI)]
/-- Downward I/W-level rate $h_{\circ,-}(S, A^+)$ from $S = (B, I)$ to $(B, I - 1 + A^-)$. -/
def rateIWDown (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then
    (1 - busyUpperBoundaryProb rho U S.1.toNat) * lam * iwLowerBoundaryProb lam mu gam rho U KI S A
  else lam * iwLowerBoundaryProb lam mu gam rho U KI S A
/-- Definitional equation for `rateIWDown`. -/
theorem rateIWDown_def (S : ℤ × ℤ) (A : ℝ) : rateIWDown lam mu gam rho U KI S A =
    if 0 ≤ S.2 then (1 - busyUpperBoundaryProb rho U S.1.toNat) * lam *
      iwLowerBoundaryProb lam mu gam rho U KI S A
    else lam * iwLowerBoundaryProb lam mu gam rho U KI S A := by rfl
/-- Evaluation of `rateIWDown` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateIWDown_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateIWDown lam mu gam rho U KI S A = (1 - busyUpperBoundaryProb rho U S.1.toNat) * lam *
      iwLowerBoundaryProb lam mu gam rho U KI S A := by rw [rateIWDown_def, ite_eq_left hI]
/-- Evaluation of `rateIWDown` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateIWDown_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateIWDown lam mu gam rho U KI S A = lam * iwLowerBoundaryProb lam mu gam rho U KI S A := by
  rw [rateIWDown_def, ite_eq_right (not_le.mpr hI)]
/-- Joint transition rate $h_{+,-}(S, A^+)$ from $S = (B, I)$ to $(B + 1, I - 1 + A^-)$. -/
def rateBusyUpIWDown (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then
    lam * busyUpperBoundaryProb rho U S.1.toNat * iwLowerBoundaryProb lam mu gam rho U KI S A
  else 0
/-- Definitional equation for `rateBusyUpIWDown`. -/
theorem rateBusyUpIWDown_def (S : ℤ × ℤ) (A : ℝ) : rateBusyUpIWDown lam mu gam rho U KI S A =
    if 0 ≤ S.2 then
      lam * busyUpperBoundaryProb rho U S.1.toNat * iwLowerBoundaryProb lam mu gam rho U KI S A
    else 0 := by rfl
/-- Evaluation of `rateBusyUpIWDown` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateBusyUpIWDown_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateBusyUpIWDown lam mu gam rho U KI S A = lam * busyUpperBoundaryProb rho U S.1.toNat *
      iwLowerBoundaryProb lam mu gam rho U KI S A := by rw [rateBusyUpIWDown_def, ite_eq_left hI]
/-- Evaluation of `rateBusyUpIWDown` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateBusyUpIWDown_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateBusyUpIWDown lam mu gam rho U KI S A = 0 := by
  rw [rateBusyUpIWDown_def, ite_eq_right (not_le.mpr hI)]
/-- Joint transition rate $h_{-,+}(S, A^+)$ from $S = (B, I)$ to $(B - 1, I + 1 + A^-)$. -/
def rateBusyDownIWUp (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if 0 ≤ S.2 then (U S.1.toNat : ℝ) * mu * busyLowerBoundaryProb rho U S.1.toNat *
    iwUpperBoundaryProb lam mu gam rho U KI S A else 0
/-- Definitional equation for `rateBusyDownIWUp`. -/
theorem rateBusyDownIWUp_def (S : ℤ × ℤ) (A : ℝ) : rateBusyDownIWUp lam mu gam rho U KI S A =
    if 0 ≤ S.2 then (U S.1.toNat : ℝ) * mu * busyLowerBoundaryProb rho U S.1.toNat *
      iwUpperBoundaryProb lam mu gam rho U KI S A else 0 := by rfl
/-- Evaluation of `rateBusyDownIWUp` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateBusyDownIWUp_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateBusyDownIWUp lam mu gam rho U KI S A = (U S.1.toNat : ℝ) * mu *
      busyLowerBoundaryProb rho U S.1.toNat * iwUpperBoundaryProb lam mu gam rho U KI S A := by
  rw [rateBusyDownIWUp_def, ite_eq_left hI]
/-- Evaluation of `rateBusyDownIWUp` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateBusyDownIWUp_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateBusyDownIWUp lam mu gam rho U KI S A = 0 := by
  rw [rateBusyDownIWUp_def, ite_eq_right (not_le.mpr hI)]
/-- Joint transition rate $h_{+,+}(S, A^+)$ from $S = (B, I)$ to $(B + 1, I + 1 + A^-)$. -/
def rateBusyUpIWUp (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  if S.2 < 0 then gam * max A 0 * (KI : ℝ) * busyUpperBoundaryProb rho U S.1.toNat *
    iwUpperBoundaryProb lam mu gam rho U KI S A else 0
/-- Definitional equation for `rateBusyUpIWUp`. -/
theorem rateBusyUpIWUp_def (S : ℤ × ℤ) (A : ℝ) : rateBusyUpIWUp lam mu gam rho U KI S A =
    if S.2 < 0 then gam * max A 0 * (KI : ℝ) * busyUpperBoundaryProb rho U S.1.toNat *
      iwUpperBoundaryProb lam mu gam rho U KI S A else 0 := by rfl
/-- Evaluation of `rateBusyUpIWUp` on waiting levels $S_2 < 0$. -/
@[simp] theorem rateBusyUpIWUp_of_neg {S : ℤ × ℤ} (A : ℝ) (hI : S.2 < 0) :
    rateBusyUpIWUp lam mu gam rho U KI S A = gam * max A 0 * (KI : ℝ) *
      busyUpperBoundaryProb rho U S.1.toNat * iwUpperBoundaryProb lam mu gam rho U KI S A := by
  rw [rateBusyUpIWUp_def, ite_eq_left hI]
/-- Evaluation of `rateBusyUpIWUp` on idle levels $S_2 \ge 0$. -/
@[simp] theorem rateBusyUpIWUp_of_nonneg {S : ℤ × ℤ} (A : ℝ) (hI : 0 ≤ S.2) :
    rateBusyUpIWUp lam mu gam rho U KI S A = 0 := by
  rw [rateBusyUpIWUp_def, ite_eq_right (not_lt.mpr hI)]
end DirectionalDefs

/-! ### Positive-Part Action Dependence, Conservation, and Nonnegativity -/

section ActionMaxZero
variable (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ)
private lemma iwLower_max_zero : iwLowerBoundaryProb lam mu gam rho U KI S A =
    iwLowerBoundaryProb lam mu gam rho U KI S (max A 0) := by
  rw [iwLowerBoundaryProb_def, iwLowerBoundaryProb_def, ← levelTrafficRatio_eq_of_max_zero]
private lemma iwUpper_max_zero : iwUpperBoundaryProb lam mu gam rho U KI S A =
    iwUpperBoundaryProb lam mu gam rho U KI S (max A 0) := by
  rw [iwUpperBoundaryProb_def, iwUpperBoundaryProb_def, ← levelTrafficRatio_eq_of_max_zero]
/-- `rateBusyUp` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateBusyUp_eq_of_max_zero :
    rateBusyUp lam mu gam rho U KI S A = rateBusyUp lam mu gam rho U KI S (max A 0) := by
  rw [rateBusyUp_def, rateBusyUp_def, max_eq_left (le_max_right A 0), ← iwLower_max_zero,
    ← iwUpper_max_zero]
/-- `rateBusyDown` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateBusyDown_eq_of_max_zero :
    rateBusyDown lam mu gam rho U KI S A = rateBusyDown lam mu gam rho U KI S (max A 0) := by
  rw [rateBusyDown_def, rateBusyDown_def, ← iwUpper_max_zero]
/-- `rateIWUp` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateIWUp_eq_of_max_zero :
    rateIWUp lam mu gam rho U KI S A = rateIWUp lam mu gam rho U KI S (max A 0) := by
  rw [rateIWUp_def, rateIWUp_def, max_eq_left (le_max_right A 0), ← iwUpper_max_zero]
/-- `rateIWDown` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateIWDown_eq_of_max_zero :
    rateIWDown lam mu gam rho U KI S A = rateIWDown lam mu gam rho U KI S (max A 0) := by
  rw [rateIWDown_def, rateIWDown_def, ← iwLower_max_zero]
/-- `rateBusyUpIWDown` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateBusyUpIWDown_eq_of_max_zero : rateBusyUpIWDown lam mu gam rho U KI S A =
    rateBusyUpIWDown lam mu gam rho U KI S (max A 0) := by
  rw [rateBusyUpIWDown_def, rateBusyUpIWDown_def, ← iwLower_max_zero]
/-- `rateBusyDownIWUp` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateBusyDownIWUp_eq_of_max_zero : rateBusyDownIWUp lam mu gam rho U KI S A =
    rateBusyDownIWUp lam mu gam rho U KI S (max A 0) := by
  rw [rateBusyDownIWUp_def, rateBusyDownIWUp_def, ← iwUpper_max_zero]
/-- `rateBusyUpIWUp` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem rateBusyUpIWUp_eq_of_max_zero :
    rateBusyUpIWUp lam mu gam rho U KI S A = rateBusyUpIWUp lam mu gam rho U KI S (max A 0) := by
  rw [rateBusyUpIWUp_def, rateBusyUpIWUp_def, max_eq_left (le_max_right A 0), ← iwUpper_max_zero]
/-- Arrival-rate boundary conservation for `rateIWDown + rateBusyUpIWDown`. -/
theorem rateIWDown_add_rateBusyUpIWDown :
    rateIWDown lam mu gam rho U KI S A + rateBusyUpIWDown lam mu gam rho U KI S A =
      lam * iwLowerBoundaryProb lam mu gam rho U KI S A := by
  rw [rateIWDown_def, rateBusyUpIWDown_def]; split_ifs <;> ring
/-- Service-rate boundary conservation for `rateBusyDown + rateBusyDownIWUp`. -/
theorem rateBusyDown_add_rateBusyDownIWUp :
    rateBusyDown lam mu gam rho U KI S A + rateBusyDownIWUp lam mu gam rho U KI S A =
      if 0 ≤ S.2 then mu * (U S.1.toNat : ℝ) * busyLowerBoundaryProb rho U S.1.toNat else 0 := by
  rw [rateBusyDown_def, rateBusyDownIWUp_def]; split_ifs <;> ring
end ActionMaxZero
section DirectionalNonneg
variable {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ} {S : ℤ × ℤ}
private lemma bnd_facts (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ busyLowerBoundaryProb rho U S.1.toNat ∧ 0 ≤ 1 - busyLowerBoundaryProb rho U S.1.toNat ∧
      0 ≤ busyUpperBoundaryProb rho U S.1.toNat ∧ 0 ≤ 1 - busyUpperBoundaryProb rho U S.1.toNat ∧
      0 ≤ iwLowerBoundaryProb lam mu gam rho U KI S A ∧
      0 ≤ 1 - iwLowerBoundaryProb lam mu gam rho U KI S A ∧
      0 ≤ iwUpperBoundaryProb lam mu gam rho U KI S A ∧
      0 ≤ 1 - iwUpperBoundaryProb lam mu gam rho U KI S A := by
  have heta := levelTrafficRatio_nonneg rho U S A hlam hmu hgam (Nat.cast_nonneg KI)
  exact ⟨(busyLowerBoundaryProb_pos hrho hU).le, sub_nonneg.mpr (busyLowerBoundaryProb_le_one
    hrho hU), (busyUpperBoundaryProb_pos hrho hU).le, sub_nonneg.mpr
    (busyUpperBoundaryProb_le_one hrho hU), (iwLowerBoundaryProb_pos hKI heta).le,
    sub_nonneg.mpr (iwLowerBoundaryProb_le_one hKI heta), iwUpperBoundaryProb_nonneg hKI heta,
    sub_nonneg.mpr (iwUpperBoundaryProb_le_one hKI heta)⟩
/-- Nonnegativity of `rateBusyUp` for $\lambda, \mu, \gamma \ge 0, \rho > 0, K_{\mathrm{I}} \ge 1,
U_B < U_{B+1}$. -/
theorem rateBusyUp_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateBusyUp lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateBusyUp_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateBusyDown` for $\lambda, \mu, \gamma \ge 0, \rho > 0, K_{\mathrm{I}} \ge 1,
U_B < U_{B+1}$. -/
theorem rateBusyDown_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateBusyDown lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateBusyDown_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateIWUp` for $\lambda, \mu, \gamma \ge 0, \rho > 0, K_{\mathrm{I}} \ge 1,
U_B < U_{B+1}$. -/
theorem rateIWUp_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateIWUp lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  have hN := busyMeanServers_nonneg rho U S.1.toNat
  have hNe := busyMeanServersExclLower_nonneg rho U S.1.toNat
  rw [rateIWUp_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateIWDown` for $\lambda, \mu, \gamma \ge 0, \rho > 0, K_{\mathrm{I}} \ge 1,
U_B < U_{B+1}$. -/
theorem rateIWDown_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateIWDown lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateIWDown_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateBusyUpIWDown` for $\lambda, \mu, \gamma \ge 0, \rho > 0,
K_{\mathrm{I}} \ge 1, U_B < U_{B+1}$. -/
theorem rateBusyUpIWDown_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateBusyUpIWDown lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateBusyUpIWDown_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateBusyDownIWUp` for $\lambda, \mu, \gamma \ge 0, \rho > 0,
K_{\mathrm{I}} \ge 1, U_B < U_{B+1}$. -/
theorem rateBusyDownIWUp_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateBusyDownIWUp lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateBusyDownIWUp_def]; split_ifs <;> positivity
/-- Nonnegativity of `rateBusyUpIWUp` for $\lambda, \mu, \gamma \ge 0, \rho > 0,
K_{\mathrm{I}} \ge 1, U_B < U_{B+1}$. -/
theorem rateBusyUpIWUp_nonneg (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho)
    (hKI : 1 ≤ KI) (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    0 ≤ rateBusyUpIWUp lam mu gam rho U KI S A := by
  rcases bnd_facts hlam hmu hgam hrho hKI hU A with ⟨_, _, _, _, _, _, _, _⟩
  rw [rateBusyUpIWUp_def]; split_ifs <;> positivity
end DirectionalNonneg

/-! ### Aggregated Transition Kernel, Output Rate, Reward, and Uniformization -/

/-- Aggregated multi-level transition rate $q^{\mathrm{ml}}(S' \mid S, A)$ shifting $I$ by
$A^- = \lfloor \min(A, 0) \rfloor$ and applying the seven directional rates of $A^+$. -/
def mlRate (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ)
    (S' : ℤ × ℤ) : ℝ :=
  if S' = (S.1 + 1, S.2 + ⌊min A 0⌋) then rateBusyUp lam mu gam rho U KI S A
  else if S' = (S.1 - 1, S.2 + ⌊min A 0⌋) then rateBusyDown lam mu gam rho U KI S A
  else if S' = (S.1, S.2 + 1 + ⌊min A 0⌋) then rateIWUp lam mu gam rho U KI S A
  else if S' = (S.1, S.2 - 1 + ⌊min A 0⌋) then rateIWDown lam mu gam rho U KI S A
  else if S' = (S.1 + 1, S.2 + 1 + ⌊min A 0⌋) then rateBusyUpIWUp lam mu gam rho U KI S A
  else if S' = (S.1 + 1, S.2 - 1 + ⌊min A 0⌋) then rateBusyUpIWDown lam mu gam rho U KI S A
  else if S' = (S.1 - 1, S.2 + 1 + ⌊min A 0⌋) then rateBusyDownIWUp lam mu gam rho U KI S A
  else 0
/-- Definitional equation for `mlRate`. -/
theorem mlRate_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ)
    (S' : ℤ × ℤ) : mlRate lam mu gam rho U KI S A S' =
      if S' = (S.1 + 1, S.2 + ⌊min A 0⌋) then rateBusyUp lam mu gam rho U KI S A
      else if S' = (S.1 - 1, S.2 + ⌊min A 0⌋) then rateBusyDown lam mu gam rho U KI S A
      else if S' = (S.1, S.2 + 1 + ⌊min A 0⌋) then rateIWUp lam mu gam rho U KI S A
      else if S' = (S.1, S.2 - 1 + ⌊min A 0⌋) then rateIWDown lam mu gam rho U KI S A
      else if S' = (S.1 + 1, S.2 + 1 + ⌊min A 0⌋) then rateBusyUpIWUp lam mu gam rho U KI S A
      else if S' = (S.1 + 1, S.2 - 1 + ⌊min A 0⌋) then rateBusyUpIWDown lam mu gam rho U KI S A
      else if S' = (S.1 - 1, S.2 + 1 + ⌊min A 0⌋) then rateBusyDownIWUp lam mu gam rho U KI S A
      else 0 := by rfl

/-- Finite set of the seven directional target states from $S$ under action $A$. -/
def mlNeighborSet (S : ℤ × ℤ) (A : ℝ) : Finset (ℤ × ℤ) :=
  {(S.1 + 1, S.2 + ⌊min A 0⌋), (S.1 - 1, S.2 + ⌊min A 0⌋), (S.1, S.2 + 1 + ⌊min A 0⌋),
   (S.1, S.2 - 1 + ⌊min A 0⌋), (S.1 + 1, S.2 + 1 + ⌊min A 0⌋), (S.1 + 1, S.2 - 1 + ⌊min A 0⌋),
   (S.1 - 1, S.2 + 1 + ⌊min A 0⌋)}
/-- Definitional equation for `mlNeighborSet`. -/
theorem mlNeighborSet_def (S : ℤ × ℤ) (A : ℝ) : mlNeighborSet S A =
    {(S.1 + 1, S.2 + ⌊min A 0⌋), (S.1 - 1, S.2 + ⌊min A 0⌋), (S.1, S.2 + 1 + ⌊min A 0⌋),
     (S.1, S.2 - 1 + ⌊min A 0⌋), (S.1 + 1, S.2 + 1 + ⌊min A 0⌋), (S.1 + 1, S.2 - 1 + ⌊min A 0⌋),
     (S.1 - 1, S.2 + 1 + ⌊min A 0⌋)} := by rfl
/-- Membership characterization of `mlNeighborSet S A`. -/
@[simp] theorem mem_mlNeighborSet_iff {S S' : ℤ × ℤ} {A : ℝ} : S' ∈ mlNeighborSet S A ↔
    S' = (S.1 + 1, S.2 + ⌊min A 0⌋) ∨ S' = (S.1 - 1, S.2 + ⌊min A 0⌋) ∨
    S' = (S.1, S.2 + 1 + ⌊min A 0⌋) ∨ S' = (S.1, S.2 - 1 + ⌊min A 0⌋) ∨
    S' = (S.1 + 1, S.2 + 1 + ⌊min A 0⌋) ∨ S' = (S.1 + 1, S.2 - 1 + ⌊min A 0⌋) ∨
    S' = (S.1 - 1, S.2 + 1 + ⌊min A 0⌋) := by simp [mlNeighborSet]
/-- The seven directional target states in `mlNeighborSet S A` are always pairwise distinct. -/
@[simp] theorem card_mlNeighborSet (S : ℤ × ℤ) (A : ℝ) : (mlNeighborSet S A).card = 7 := by
  rw [mlNeighborSet_def]
  repeat rw [Finset.card_insert_of_notMem
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  simp

section MlRateEval
variable (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ)
/-- Evaluation of `mlRate` at `(S.1 + 1, S.2 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_busyUp : mlRate lam mu gam rho U KI S A (S.1 + 1, S.2 + ⌊min A 0⌋) =
    rateBusyUp lam mu gam rho U KI S A := by rw [mlRate_def, ite_eq_left rfl]
/-- Evaluation of `mlRate` at `(S.1 - 1, S.2 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_busyDown : mlRate lam mu gam rho U KI S A (S.1 - 1, S.2 + ⌊min A 0⌋) =
    rateBusyDown lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Evaluation of `mlRate` at `(S.1, S.2 + 1 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_iwUp : mlRate lam mu gam rho U KI S A (S.1, S.2 + 1 + ⌊min A 0⌋) =
    rateIWUp lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Evaluation of `mlRate` at `(S.1, S.2 - 1 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_iwDown : mlRate lam mu gam rho U KI S A (S.1, S.2 - 1 + ⌊min A 0⌋) =
    rateIWDown lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Evaluation of `mlRate` at `(S.1 + 1, S.2 + 1 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_busyUpIWUp : mlRate lam mu gam rho U KI S A (S.1 + 1, S.2 + 1 + ⌊min A 0⌋) =
    rateBusyUpIWUp lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Evaluation of `mlRate` at `(S.1 + 1, S.2 - 1 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_busyUpIWDown :
    mlRate lam mu gam rho U KI S A (S.1 + 1, S.2 - 1 + ⌊min A 0⌋) =
      rateBusyUpIWDown lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Evaluation of `mlRate` at `(S.1 - 1, S.2 + 1 + ⌊min A 0⌋)`. -/
@[simp] theorem mlRate_busyDownIWUp :
    mlRate lam mu gam rho U KI S A (S.1 - 1, S.2 + 1 + ⌊min A 0⌋) =
      rateBusyDownIWUp lam mu gam rho U KI S A := by
  rw [mlRate_def]; simp only [Prod.mk.injEq]; split_ifs <;> first | (exfalso; omega) | rfl
/-- Outside `mlNeighborSet S A`, `mlRate` vanishes. -/
theorem mlRate_eq_zero_of_notMem {S' : ℤ × ℤ} (h : S' ∉ mlNeighborSet S A) :
    mlRate lam mu gam rho U KI S A S' = 0 := by
  rw [mem_mlNeighborSet_iff] at h; rw [mlRate_def]; split_ifs <;> tauto
/-- Diagonal transition rate `mlRate`: equals `rateIWUp` when $\lfloor \min(A, 0) \rfloor = -1$ and
$0$ otherwise. -/
theorem mlRate_self : mlRate lam mu gam rho U KI S A S =
    if ⌊min A 0⌋ = -1 then rateIWUp lam mu gam rho U KI S A else 0 := by
  have hle : ⌊min A 0⌋ ≤ 0 := Int.floor_nonpos (min_le_right A 0)
  rcases S with ⟨b, i⟩; rw [mlRate_def]; dsimp only; simp only [Prod.mk.injEq, true_and]
  split_ifs <;> first | (exfalso; omega) | rfl
end MlRateEval
/-- For every nonnegative action $A \ge 0$, the diagonal self-rate `mlRate` vanishes. -/
theorem mlRate_self_eq_zero_of_nonneg (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)
    (S : ℤ × ℤ) {A : ℝ} (hA : 0 ≤ A) : mlRate lam mu gam rho U KI S A S = 0 := by
  rw [mlRate_self, min_eq_right hA, Int.floor_zero]; norm_num
/-- Nonnegativity of `mlRate` for $\lambda, \mu, \gamma \ge 0$, $\rho > 0$, $K_{\mathrm{I}} \ge 1$,
and $U_B < U_{B+1}$. -/
theorem mlRate_nonneg {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ} {S : ℤ × ℤ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho) (hKI : 1 ≤ KI)
    (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) (S' : ℤ × ℤ) :
    0 ≤ mlRate lam mu gam rho U KI S A S' := by
  rw [mlRate_def]; split_ifs; exacts [rateBusyUp_nonneg hlam hmu hgam hrho hKI hU A,
    rateBusyDown_nonneg hlam hmu hgam hrho hKI hU A, rateIWUp_nonneg hlam hmu hgam hrho hKI hU A,
    rateIWDown_nonneg hlam hmu hgam hrho hKI hU A, rateBusyUpIWUp_nonneg hlam hmu hgam hrho hKI
      hU A, rateBusyUpIWDown_nonneg hlam hmu hgam hrho hKI hU A,
    rateBusyDownIWUp_nonneg hlam hmu hgam hrho hKI hU A, le_rfl]
/-- Total multi-level output rate $\Psi^{\mathrm{ml}}(S, A) = h_{+,\circ} + h_{-,\circ} +
h_{\circ,+} + h_{\circ,-} + h_{-,+} + h_{+,-} + h_{+,+}$. -/
def mlOutRate (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  rateBusyUp lam mu gam rho U KI S A + rateBusyDown lam mu gam rho U KI S A +
    rateIWUp lam mu gam rho U KI S A + rateIWDown lam mu gam rho U KI S A +
    rateBusyDownIWUp lam mu gam rho U KI S A + rateBusyUpIWDown lam mu gam rho U KI S A +
    rateBusyUpIWUp lam mu gam rho U KI S A
/-- Definitional equation for `mlOutRate`. -/
theorem mlOutRate_def (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ) (A : ℝ) :
    mlOutRate lam mu gam rho U KI S A =
      rateBusyUp lam mu gam rho U KI S A + rateBusyDown lam mu gam rho U KI S A +
        rateIWUp lam mu gam rho U KI S A + rateIWDown lam mu gam rho U KI S A +
        rateBusyDownIWUp lam mu gam rho U KI S A + rateBusyUpIWDown lam mu gam rho U KI S A +
        rateBusyUpIWUp lam mu gam rho U KI S A := by rfl
/-- `mlOutRate` depends on $A$ solely through $A^+ = \max(A, 0)$. -/
theorem mlOutRate_eq_of_max_zero (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (S : ℤ × ℤ)
    (A : ℝ) : mlOutRate lam mu gam rho U KI S A = mlOutRate lam mu gam rho U KI S (max A 0) := by
  rw [mlOutRate_def, mlOutRate_def, ← rateBusyUp_eq_of_max_zero, ← rateBusyDown_eq_of_max_zero,
    ← rateIWUp_eq_of_max_zero, ← rateIWDown_eq_of_max_zero, ← rateBusyDownIWUp_eq_of_max_zero,
    ← rateBusyUpIWDown_eq_of_max_zero, ← rateBusyUpIWUp_eq_of_max_zero]
/-- Summing `mlRate` over `mlNeighborSet S A` yields `mlOutRate`. -/
theorem sum_mlNeighborSet_mlRate_eq_mlOutRate (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)
    (S : ℤ × ℤ) (A : ℝ) : ∑ S' ∈ mlNeighborSet S A, mlRate lam mu gam rho U KI S A S' =
      mlOutRate lam mu gam rho U KI S A := by
  rw [mlNeighborSet_def]
  repeat rw [Finset.sum_insert
    (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
  rw [Finset.sum_singleton, mlRate_busyUp, mlRate_busyDown, mlRate_iwUp, mlRate_iwDown,
    mlRate_busyUpIWUp, mlRate_busyUpIWDown, mlRate_busyDownIWUp, mlOutRate_def]; ring
/-- Strict positivity $\Psi^{\mathrm{ml}}(S, A) > 0$ for $\lambda > 0$, $\mu, \gamma \ge 0$,
$\rho > 0$, $K_{\mathrm{I}} \ge 1$, and $U_B < U_{B+1}$. -/
theorem mlOutRate_pos {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ} {S : ℤ × ℤ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho) (hKI : 1 ≤ KI)
    (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) : 0 < mlOutRate lam mu gam rho U KI S A := by
  have heta := levelTrafficRatio_nonneg rho U S A hlam.le hmu hgam (Nat.cast_nonneg KI)
  have hpos := mul_pos hlam (iwLowerBoundaryProb_pos hKI heta)
  rw [mlOutRate_def]
  linarith [rateBusyUp_nonneg hlam.le hmu hgam hrho hKI hU A,
    rateBusyDown_nonneg hlam.le hmu hgam hrho hKI hU A,
    rateIWUp_nonneg hlam.le hmu hgam hrho hKI hU A,
    rateBusyDownIWUp_nonneg hlam.le hmu hgam hrho hKI hU A,
    rateBusyUpIWUp_nonneg hlam.le hmu hgam hrho hKI hU A,
    rateIWDown_add_rateBusyUpIWDown lam mu gam rho U KI S A]
/-- Dwell-time-scaled reward $r^{\mathrm{ml}}(S, A) = -\Psi^{\mathrm{ml}}(S, A)^{-1}
(c_{\mathrm{perf}} |\min(\overline{I}(S, A), 0)| + c_{\mathrm{power}} \max(\overline{I}(S, A), 0)
+ c'_{\mathrm{power}} K_{\mathrm{I}} A^+)$. -/
def mlReward (lam mu gam cPerf cPower cPowerSetup : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)
    (S : ℤ × ℤ) (A : ℝ) : ℝ :=
  (-1 / mlOutRate lam mu gam rho U KI S A) *
    (cPerf * |min (iwMeanValue lam mu gam rho U KI S A) 0| +
      cPower * max (iwMeanValue lam mu gam rho U KI S A) 0 + cPowerSetup * (KI : ℝ) * max A 0)
/-- Definitional equation for `mlReward`. -/
theorem mlReward_def (lam mu gam cPerf cPower cPowerSetup : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)
    (S : ℤ × ℤ) (A : ℝ) : mlReward lam mu gam cPerf cPower cPowerSetup rho U KI S A =
      (-1 / mlOutRate lam mu gam rho U KI S A) *
        (cPerf * |min (iwMeanValue lam mu gam rho U KI S A) 0| +
          cPower * max (iwMeanValue lam mu gam rho U KI S A) 0 +
          cPowerSetup * (KI : ℝ) * max A 0) := by rfl
/-- Nonpositivity of `mlReward` under $\lambda > 0$, $\rho > 0$, $K_{\mathrm{I}} \ge 1$,
$U_B < U_{B+1}$, and nonnegative rates and penalty weights. -/
theorem mlReward_nonpos {lam mu gam cPerf cPower cPowerSetup : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ}
    {KI : ℕ} {S : ℤ × ℤ} (hlam : 0 < lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hcPerf : 0 ≤ cPerf)
    (hcPower : 0 ≤ cPower) (hcPowerSetup : 0 ≤ cPowerSetup) (hrho : 0 < rho) (hKI : 1 ≤ KI)
    (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) :
    mlReward lam mu gam cPerf cPower cPowerSetup rho U KI S A ≤ 0 := by
  have hPsi := mlOutRate_pos hlam hmu hgam hrho hKI hU A; rw [mlReward_def]
  exact mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hPsi.le) (by positivity)
/-- Finite subtype `{S : ℤ × ℤ // S ∈ mlStateSpace Q L KI}` of valid multi-level states. -/
abbrev MLStateSub (Q L : ℕ) (KI : ℝ) : Type := {S : ℤ × ℤ // S ∈ mlStateSpace Q L KI}
/-- Action-indexed transition rate kernel on `MLStateSub Q L (KI : ℝ)` induced by `mlRate`. -/
def mlActionRateKernel {Q L : ℕ} (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ) (A : ℝ)
    (x y : MLStateSub Q L (KI : ℝ)) : ℝ := mlRate lam mu gam rho U KI x.1 A y.1
/-- Definitional equation for `mlActionRateKernel`. -/
theorem mlActionRateKernel_def {Q L : ℕ} (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ) (KI : ℕ)
    (A : ℝ) (x y : MLStateSub Q L (KI : ℝ)) :
    mlActionRateKernel lam mu gam rho U KI A x y = mlRate lam mu gam rho U KI x.1 A y.1 := by rfl
/-- Evaluation of `mlActionRateKernel` on state subtypes $x, y$. -/
@[simp] theorem mlActionRateKernel_apply {Q L : ℕ} (lam mu gam : ℝ) (rho : ℝ≥0) (U : ℕ → ℕ)
    (KI : ℕ) (A : ℝ) (x y : MLStateSub Q L (KI : ℝ)) :
    mlActionRateKernel lam mu gam rho U KI A x y = mlRate lam mu gam rho U KI x.1 A y.1 := by rfl
private lemma sum_mlRate_le_mlOutRate {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ}
    {S : ℤ × ℤ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hrho : 0 < rho) (hKI : 1 ≤ KI)
    (hU : U S.1.toNat < U (S.1.toNat + 1)) (A : ℝ) (E : Finset (ℤ × ℤ)) :
    ∑ S' ∈ E, mlRate lam mu gam rho U KI S A S' ≤ mlOutRate lam mu gam rho U KI S A := by
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun S' _ _ ↦ mlRate_nonneg hlam hmu hgam hrho hKI hU A S')).trans_eq
    ((Finset.sum_subset Finset.subset_union_right
      (fun _ _ hnot ↦ mlRate_eq_zero_of_notMem lam mu gam rho U KI S A hnot)).symm.trans
      (sum_mlNeighborSet_mlRate_eq_mlOutRate lam mu gam rho U KI S A))
private lemma busyLt_of_mem_mlStateSpace {C Q L : ℕ} {KI : ℝ} {U : ℕ → ℕ}
    (hU : IsValidBusyPartition C L U) {S : ℤ × ℤ} (hS : S ∈ mlStateSpace Q L KI) :
    U S.1.toNat < U (S.1.toNat + 1) := by
  have hm := mem_mlStateSpace_iff.mp hS; exact hU.lt_succ (by omega)
section MlUniformization
variable {C Q L : ℕ} {lam mu gam : ℝ} {rho : ℝ≥0} {U : ℕ → ℕ} {KI : ℕ}
/-- Under `IsValidBusyPartition C L U`, any policy $\pi$ induces a nonnegative off-diagonal rate
kernel on `MLStateSub Q L (KI : ℝ)`. -/
theorem isNonnegOffDiag_mlPolicyRate (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hrho : 0 < rho) (hKI : 1 ≤ KI) (hU : IsValidBusyPartition C L U)
    (π : MLStateSub Q L (KI : ℝ) → ℝ) : ProbabilityTheory.IsNonnegOffDiag
      (fun x y : MLStateSub Q L (KI : ℝ) ↦ mlRate lam mu gam rho U KI x.1 (π x) y.1) := by
  rw [ProbabilityTheory.isNonnegOffDiag_iff]
  exact fun x y _ ↦ mlRate_nonneg hlam hmu hgam hrho hKI
    (busyLt_of_mem_mlStateSpace hU x.2) (π x) y.1
/-- On `MLStateSub Q L (KI : ℝ)`, `outgoingRate` of `mlActionRateKernel` is at most `mlOutRate`. -/
theorem outgoingRate_mlActionRateKernel_le (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hrho : 0 < rho) (hKI : 1 ≤ KI) (hU : IsValidBusyPartition C L U) (A : ℝ)
    (x : MLStateSub Q L (KI : ℝ)) :
    ProbabilityTheory.outgoingRate (mlActionRateKernel lam mu gam rho U KI A) x ≤
      mlOutRate lam mu gam rho U KI x.1 A := by
  simp only [ProbabilityTheory.outgoingRate_def, mlActionRateKernel_apply]
  exact (Finset.sum_map (Finset.univ.erase x) (Function.Embedding.subtype _)
    (mlRate lam mu gam rho U KI x.1 A)).symm.trans_le
    (sum_mlRate_le_mlOutRate hlam hmu hgam hrho hKI (busyLt_of_mem_mlStateSpace hU x.2) A _)
/-- Any $\nu > 0$ dominating `mlOutRate` across all states under policy $\pi$ is a valid
uniformization bound. -/
theorem isUniformizationBound_mlPolicyRate {ν : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hgam : 0 ≤ gam)
    (hrho : 0 < rho) (hKI : 1 ≤ KI) (hU : IsValidBusyPartition C L U)
    (π : MLStateSub Q L (KI : ℝ) → ℝ) (hν_pos : 0 < ν)
    (hν : ∀ x : MLStateSub Q L (KI : ℝ), mlOutRate lam mu gam rho U KI x.1 (π x) ≤ ν) :
    ProbabilityTheory.IsUniformizationBound
      (fun x y : MLStateSub Q L (KI : ℝ) ↦ mlRate lam mu gam rho U KI x.1 (π x) y.1) ν := by
  rw [ProbabilityTheory.isUniformizationBound_iff]; refine ⟨hν_pos, fun x ↦ ?_⟩
  rw [show ProbabilityTheory.outgoingRate
      (fun u y : MLStateSub Q L (KI : ℝ) ↦ mlRate lam mu gam rho U KI u.1 (π u) y.1) x =
      ProbabilityTheory.outgoingRate (mlActionRateKernel lam mu gam rho U KI (π x)) x by
    simp only [ProbabilityTheory.outgoingRate_def, mlActionRateKernel_apply]]
  exact (outgoingRate_mlActionRateKernel_le hlam hmu hgam hrho hKI hU (π x) x).trans (hν x)
/-- Under a valid busy partition and any uniformization bound $\nu$, `uniformizedMatrix` of policy
$\pi$ on `MLStateSub Q L (KI : ℝ)` is row-stochastic. -/
theorem isRowStochasticKernel_uniformized_mlPolicy {ν : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu)
    (hgam : 0 ≤ gam) (hrho : 0 < rho) (hKI : 1 ≤ KI) (hU : IsValidBusyPartition C L U)
    (π : MLStateSub Q L (KI : ℝ) → ℝ) (hν : ProbabilityTheory.IsUniformizationBound
      (fun x y : MLStateSub Q L (KI : ℝ) ↦ mlRate lam mu gam rho U KI x.1 (π x) y.1) ν) :
    ProbabilityTheory.IsRowStochasticKernel (ProbabilityTheory.uniformizedMatrix
      (fun x y : MLStateSub Q L (KI : ℝ) ↦ mlRate lam mu gam rho U KI x.1 (π x) y.1) ν) := by
  exact ProbabilityTheory.isRowStochasticKernel_uniformizedMatrix
    (isNonnegOffDiag_mlPolicyRate hlam hmu hgam hrho hKI hU π) hν
end MlUniformization

/-! ### Exact Unit-Level Recovery and Uniform State Aggregation -/

/-- Unit-width busy-level boundary sequence $U_B = \min(B, C + 1)$ partitioning $\{0, \ldots, C\}$
into $C + 1$ singleton busy levels of width $K_{\mathrm{B}} = 1$. -/
def unitBusyEndpoint (C B : ℕ) : ℕ := min B (C + 1)
/-- Definitional equation for `unitBusyEndpoint`. -/
theorem unitBusyEndpoint_def (C B : ℕ) : unitBusyEndpoint C B = min B (C + 1) := by rfl
/-- On $B \le C + 1$, `unitBusyEndpoint C B` equals $B$. -/
@[simp] theorem unitBusyEndpoint_of_le {C B : ℕ} (hB : B ≤ C + 1) : unitBusyEndpoint C B = B := by
  rw [unitBusyEndpoint_def, min_eq_left hB]
/-- `unitBusyEndpoint C` forms a valid $(C + 1)$-level busy partition of $\{0, \ldots, C\}$. -/
theorem isValidBusyPartition_unitBusyEndpoint (C : ℕ) :
    IsValidBusyPartition C (C + 1) (unitBusyEndpoint C) := by
  rw [isValidBusyPartition_iff]; refine ⟨by omega, by simp, by simp, ?_⟩
  intro i hi j hj hij; simp only [Set.mem_Iic] at hi hj
  rw [unitBusyEndpoint_of_le hi, unitBusyEndpoint_of_le hj]; exact hij

/-- Exact unit-level output-rate recovery: when $\rho > 0$, $K_{\mathrm{I}} = 1$, and
$U_{B+1} = U_B + 1$, `mlOutRate` at $((B : \mathbb{Z}), I)$ under $a$ equals `basicOutRate`. -/
theorem mlOutRate_unit_eq_basicOutRate (lam mu gam : ℝ) {rho : ℝ≥0} (hrho : 0 < rho)
    {U : ℕ → ℕ} {B : ℕ} (hU : U (B + 1) = U B + 1) (I a : ℤ) :
    mlOutRate lam mu gam rho U 1 ((B : ℤ), I) (a : ℝ) =
      basicOutRate lam mu gam ((U B : ℤ), I) a := by
  rw [mlOutRate_def, rateBusyUp_def, rateBusyDown_def, rateIWUp_def, rateIWDown_def,
    rateBusyDownIWUp_def, rateBusyUpIWDown_def, rateBusyUpIWUp_def, basicOutRate_def]
  simp only [Int.toNat_natCast, iwLowerBoundaryProb_one, iwUpperBoundaryProb_one,
    busyLowerBoundaryProb_of_succ_eq hrho hU, busyUpperBoundaryProb_of_succ_eq hrho hU,
    busyMeanServersExclLower_of_succ_eq rho hU, busyMeanServers_of_succ_eq hrho hU, Nat.cast_one,
    Int.cast_max, Int.cast_zero, Int.cast_natCast]
  by_cases hI : 0 ≤ I
  · simp only [hI, not_lt.mpr hI, ↓reduceIte]; ring
  · simp only [hI, not_le.mp hI, ↓reduceIte]; ring

/-- Exact unit-level reward recovery: when $\rho > 0$, $K_{\mathrm{I}} = 1$, and
$U_{B+1} = U_B + 1$, `mlReward` at $((B : \mathbb{Z}), I)$ under $a$ equals `basicReward`. -/
theorem mlReward_unit_eq_basicReward (lam mu gam cPerf cPower cPowerSetup : ℝ) {rho : ℝ≥0}
    (hrho : 0 < rho) {U : ℕ → ℕ} {B : ℕ} (hU : U (B + 1) = U B + 1) (I a : ℤ) :
    mlReward lam mu gam cPerf cPower cPowerSetup rho U 1 ((B : ℤ), I) (a : ℝ) =
      basicReward lam mu gam cPerf cPower cPowerSetup ((U B : ℤ), I) a := by
  rw [mlReward_def, basicReward_def, mlOutRate_unit_eq_basicOutRate lam mu gam hrho hU I a,
    iwMeanValue_one]
  simp only [Nat.cast_one, mul_one, Int.cast_min, Int.cast_max, Int.cast_zero]

private lemma mlRate_unit_eq_basicRate_of_nonneg (Q : ℕ) (lam mu gam : ℝ) {rho : ℝ≥0}
    (hrho : 0 < rho) {U : ℕ → ℕ} {B : ℕ} (hUB : U B = B) (hUB1 : U (B + 1) = B + 1) {I a : ℤ}
    (ha : 0 ≤ a) (hI : 0 < I ∨ (-(Q : ℤ) < I ∧ I < 0)) (s' : ℤ × ℤ) :
    mlRate lam mu gam rho U 1 ((B : ℤ), I) (a : ℝ) s' =
      basicRate Q lam mu gam ((B : ℤ), I) a s' := by
  have hU : U (B + 1) = U B + 1 := by omega
  have ha0 : 0 ≤ (a : ℝ) := by exact_mod_cast ha
  rcases s' with ⟨b', i'⟩
  rw [mlRate_def, basicRate_def, ite_eq_right (not_lt.mpr ha), min_eq_right ha0, Int.floor_zero,
    rateBusyUp_def, rateBusyDown_def, rateIWUp_def, rateIWDown_def, rateBusyUpIWUp_def,
    rateBusyUpIWDown_def, rateBusyDownIWUp_def]; dsimp only
  simp only [Int.toNat_natCast, iwLowerBoundaryProb_one, iwUpperBoundaryProb_one,
    busyLowerBoundaryProb_of_succ_eq hrho hU, busyUpperBoundaryProb_of_succ_eq hrho hU,
    busyMeanServersExclLower_of_succ_eq rho hU, busyMeanServers_of_succ_eq hrho hU, hUB,
    max_eq_left ha0, Nat.cast_one, Int.cast_natCast, add_zero, sub_self, mul_zero, mul_one,
    one_mul, zero_mul, Prod.mk.injEq]
  rcases hI with hIpos | ⟨hIQ, hIneg⟩
  · simp only [hIpos, hIpos.le, not_lt.mpr hIpos.le, show I ≠ -(Q : ℤ) by omega, true_and,
      false_and, ↓reduceIte]; split_ifs <;> first | (exfalso; omega) | ring
  · simp only [show ¬ 0 < I by omega, show ¬ 0 ≤ I by omega, show I ≠ -(Q : ℤ) by omega, hIQ,
      hIneg, hIneg.le, true_and, false_and, ↓reduceIte]
    split_ifs <;> first | (exfalso; omega) | ring
private lemma mlRate_unit_eq_basicRate_of_neg (Q : ℕ) (lam mu gam : ℝ) {rho : ℝ≥0} (hrho : 0 < rho)
    {U : ℕ → ℕ} {B : ℕ} (hUB : U B = B) (hUB1 : U (B + 1) = B + 1) {I a : ℤ} (ha : a < 0)
    (hIa : 0 < I + a) (s' : ℤ × ℤ) :
    mlRate lam mu gam rho U 1 ((B : ℤ), I) (a : ℝ) s' =
      basicRate Q lam mu gam ((B : ℤ), I) a s' := by
  have hU : U (B + 1) = U B + 1 := by omega
  have ha0 : (a : ℝ) ≤ 0 := by exact_mod_cast ha.le
  have hIle : 0 ≤ I := by omega
  rcases s' with ⟨b', i'⟩
  rw [mlRate_def, basicRate_def, ite_eq_left ha, min_eq_left ha0, Int.floor_intCast,
    rateBusyUp_def, rateBusyDown_def, rateIWUp_def, rateIWDown_def, rateBusyUpIWUp_def,
    rateBusyUpIWDown_def, rateBusyDownIWUp_def]; dsimp only
  simp only [Int.toNat_natCast, iwLowerBoundaryProb_one, iwUpperBoundaryProb_one,
    busyLowerBoundaryProb_of_succ_eq hrho hU, busyUpperBoundaryProb_of_succ_eq hrho hU,
    busyMeanServersExclLower_of_succ_eq rho hU, hUB, max_eq_right ha0, hIle, not_lt.mpr hIle,
    hIa, show I + a ≠ 0 by omega, Nat.cast_one, Int.cast_natCast, sub_self, mul_zero, mul_one,
    zero_mul, add_zero, true_and, false_and, ↓reduceIte, Prod.mk.injEq]
  rcases eq_or_lt_of_le (Nat.zero_le B) with rfl | hBpos
  · simp only [Nat.cast_zero, lt_irrefl, false_and, ↓reduceIte, zero_mul]
    split_ifs <;> first | (exfalso; omega) | rfl
  · simp only [Nat.cast_pos.mpr hBpos, true_and]; split_ifs <;> first | (exfalso; omega) | ring
/-- Exact unit-level transition-rate recovery at $K_{\mathrm{B}} = K_{\mathrm{I}} = 1$ across both
nonnegative actions ($a \ge 0$ with $I > 0$ or $-Q < I < 0$) and power-off actions ($a < 0$ with
$I + a > 0$). -/
theorem mlRate_unit_eq_basicRate (Q : ℕ) (lam mu gam : ℝ) {rho : ℝ≥0} (hrho : 0 < rho)
    {U : ℕ → ℕ} {B : ℕ} (hUB : U B = B) (hUB1 : U (B + 1) = B + 1) {I a : ℤ}
    (h : (0 ≤ a ∧ (0 < I ∨ (-(Q : ℤ) < I ∧ I < 0))) ∨ (a < 0 ∧ 0 < I + a)) (s' : ℤ × ℤ) :
    mlRate lam mu gam rho U 1 ((B : ℤ), I) (a : ℝ) s' =
      basicRate Q lam mu gam ((B : ℤ), I) a s' := by
  rcases h with ⟨ha, hI⟩ | ⟨ha, hIa⟩
  · exact mlRate_unit_eq_basicRate_of_nonneg Q lam mu gam hrho hUB hUB1 ha hI s'
  · exact mlRate_unit_eq_basicRate_of_neg Q lam mu gam hrho hUB hUB1 ha hIa s'
/-- Uniform state-aggregation transition rate $K^{-4} \sum_{w,x,y,z=0}^{K-1} q((B' K + w, I' K + x)
\mid (B K + y, I K + z), A K)$ averaging `basicRate` over $K \times K$ state blocks. -/
def uniformAggRate (Q K : ℕ) (lam mu gam : ℝ) (S : ℤ × ℤ) (A : ℤ) (S' : ℤ × ℤ) : ℝ :=
  (1 / (K : ℝ) ^ 4) * ∑ w ∈ Finset.range K, ∑ x ∈ Finset.range K,
    ∑ y ∈ Finset.range K, ∑ z ∈ Finset.range K, basicRate Q lam mu gam
      (S.1 * (K : ℤ) + (y : ℤ), S.2 * (K : ℤ) + (z : ℤ)) (A * (K : ℤ))
      (S'.1 * (K : ℤ) + (w : ℤ), S'.2 * (K : ℤ) + (x : ℤ))
/-- Definitional equation for `uniformAggRate`. -/
theorem uniformAggRate_def (Q K : ℕ) (lam mu gam : ℝ) (S : ℤ × ℤ) (A : ℤ) (S' : ℤ × ℤ) :
    uniformAggRate Q K lam mu gam S A S' = (1 / (K : ℝ) ^ 4) *
      ∑ w ∈ Finset.range K, ∑ x ∈ Finset.range K, ∑ y ∈ Finset.range K, ∑ z ∈ Finset.range K,
        basicRate Q lam mu gam (S.1 * (K : ℤ) + (y : ℤ), S.2 * (K : ℤ) + (z : ℤ)) (A * (K : ℤ))
          (S'.1 * (K : ℤ) + (w : ℤ), S'.2 * (K : ℤ) + (x : ℤ)) := by rfl
/-- Nonnegativity of `uniformAggRate` for nonnegative transition rates and $S_1 \ge 0$. -/
theorem uniformAggRate_nonneg (Q K : ℕ) {lam mu gam : ℝ} {S : ℤ × ℤ} (hlam : 0 ≤ lam)
    (hmu : 0 ≤ mu) (hgam : 0 ≤ gam) (hB : 0 ≤ S.1) (A : ℤ) (S' : ℤ × ℤ) :
    0 ≤ uniformAggRate Q K lam mu gam S A S' := by
  rw [uniformAggRate_def]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ ↦ Finset.sum_nonneg fun x _ ↦
    Finset.sum_nonneg fun y _ ↦ Finset.sum_nonneg fun z _ ↦ ?_)
  exact basicRate_nonneg Q hlam hmu hgam
    (add_nonneg (mul_nonneg hB (Nat.cast_nonneg K)) (Nat.cast_nonneg y)) (A * (K : ℤ)) _
/-- At unit block width $K = 1$, `uniformAggRate` coincides with `basicRate`. -/
@[simp] theorem uniformAggRate_one (Q : ℕ) (lam mu gam : ℝ) (S : ℤ × ℤ) (A : ℤ) (S' : ℤ × ℤ) :
    uniformAggRate Q 1 lam mu gam S A S' = basicRate Q lam mu gam S A S' := by
  simp [uniformAggRate_def]

/-! ### Intended-Domain Joint Non-Vacuity on the Benchmark Data Center -/
/-- Joint intended-domain instantiation on the $100$-server data center ($C = 100$, $Q = 100$,
$L = 20$, $K_{\mathrm{I}} = 5$, $\lambda = 30$, $\mu = 1$, $\gamma = 2$, $\rho = 30$,
$K_{\mathrm{B}} = 2$, $\underline{\beta} = 10$, $c_{\mathrm{perf}} = 50$, $c_{\mathrm{power}} = 1$,
$c'_{\mathrm{power}} = 2$), simultaneously verifying busy-partition validity, interior basic and
multi-level state membership, strict positivity of basic and multi-level output rates, strictly
negative multi-level penalty reward, and meta-state birth-death global balance on both idle and
waiting levels. -/
theorem benchmarkDataCenter_joint_nonvacuity :
    let U := busyEndpoint 100 20 2 10
    betaLower 30 2 20 = 10 ∧ IsValidBusyPartition 100 20 U ∧
      ((30 : ℤ), (5 : ℤ)) ∈ basicStateSpace 100 100 ∧
      ((10 : ℤ), (1 : ℤ)) ∈ mlStateSpace 100 20 5 ∧
      ((10 : ℤ), (-1 : ℤ)) ∈ mlStateSpace 100 20 5 ∧
      0 < basicOutRate 30 1 2 (30, 5) 0 ∧ 0 < mlOutRate 30 1 2 30 U 5 (10, 1) 0 ∧
      0 < mlOutRate 30 1 2 30 U 5 (10, -1) 2 ∧ mlReward 30 1 2 50 1 2 30 U 5 (10, -1) 2 < 0 ∧
      ProbabilityTheory.IsCTMCGlobalBalance
        (metaBirthDeathRate (1 * busyMeanServers 30 U 10 + max (0 : ℝ) 0 * ((5 : ℕ) : ℝ) * 2)
          30 5 1) (fun x ↦ iwConditionalProb 30 1 2 30 U 5 (10, 1) 0 x.1) ∧
      ProbabilityTheory.IsCTMCGlobalBalance
        (metaBirthDeathRate (1 * busyMeanServers 30 U 10 + max (2 : ℝ) 0 * ((5 : ℕ) : ℝ) * 2)
          30 5 (-1)) (fun x ↦ iwConditionalProb 30 1 2 30 U 5 (10, -1) 2 x.1) := by
  dsimp only
  have hvalid : IsValidBusyPartition 100 20 (busyEndpoint 100 20 2 10) :=
    isValidBusyPartition_busyEndpoint (by omega) (by omega) (by omega) (by norm_num)
  have hs_basic : ((30 : ℤ), (5 : ℤ)) ∈ basicStateSpace 100 100 := by
    rw [mem_basicStateSpace_iff]; omega
  have hceil : ⌈((100 : ℕ) : ℝ) / 5⌉ = 20 := by norm_num
  have hU10 : busyEndpoint 100 20 2 10 10 < busyEndpoint 100 20 2 10 11 := hvalid.lt_succ (by omega)
  have hpsi_neg : 0 < mlOutRate 30 1 2 30 (busyEndpoint 100 20 2 10) 5 (10, -1) 2 :=
    mlOutRate_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) hU10 2
  have hrew : mlReward 30 1 2 50 1 2 30 (busyEndpoint 100 20 2 10) 5 (10, -1) 2 < 0 := by
    rw [mlReward_def]; exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hpsi_neg)
      (by positivity)
  have hN10 := busyMeanServers_nonneg 30 (busyEndpoint 100 20 2 10) 10
  have hbal1 := isCTMCGlobalBalance_iwConditionalProb (lam := 30) (mu := 1) (gam := 2) (rho := 30)
    (U := busyEndpoint 100 20 2 10) (KI := 5) (by omega) (10, 1) 0 (by norm_num)
    (by change 0 ≤ 1 * busyMeanServers 30 _ 10 + max (0 : ℝ) 0 * ((5 : ℕ) : ℝ) * 2; positivity)
  have hbal2 := isCTMCGlobalBalance_iwConditionalProb (lam := 30) (mu := 1) (gam := 2) (rho := 30)
    (U := busyEndpoint 100 20 2 10) (KI := 5) (by omega) (10, -1) 2 (by norm_num)
    (by change 0 ≤ 1 * busyMeanServers 30 _ 10 + max (2 : ℝ) 0 * ((5 : ℕ) : ℝ) * 2; positivity)
  exact ⟨by rw [betaLower_def]; norm_num, hvalid, hs_basic,
    by rw [mem_mlStateSpace_iff, hceil]; omega, by rw [mem_mlStateSpace_iff, hceil]; omega,
    basicOutRate_pos (by norm_num) (by norm_num) (by norm_num) hs_basic 0,
    mlOutRate_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega) hU10 0,
    hpsi_neg, hrew, hbal1, hbal2⟩
end Papers.arxiv_2108_01292
