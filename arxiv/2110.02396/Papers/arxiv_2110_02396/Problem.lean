module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Tucker, Mahnoosh Alizadeh, "An
   Online Scheduling Algorithm for a Community Energy Storage System", arXiv:2110.02396 (v3),
   https://arxiv.org/abs/2110.02396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.PostedPricing
public import Mathlib.Algebra.Algebra.Bilinear
public import Papers.arxiv_2110_02396.Defs
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Community Energy Storage Scheduling: Operational Costs, Fenchel Conjugates, and Weak Duality

Operational box-indicator cost functions, Fenchel conjugates (both restricted to nonnegative primal
domain and unrestricted), weak Fenchel duality for the offline integer and relaxed primal programs,
KKT best-response dual utilities, complementary slackness, and a concrete multi-slot optimality
witness for `arXiv:2110.02396v3` ("An Online Scheduling Algorithm for a Community Energy Storage
System" by Nathaniel Tucker and Mahnoosh Alizadeh).

## Main declarations

- **Operational indicator costs and linear conjugates**: `energyCost`, `chargeCost`,
  `dischargeCost`, `energyConjugate`, `chargeConjugate`, `dischargeConjugate`,
  `nonnegFenchelConjugate_energyCost`, `nonnegFenchelConjugate_chargeCost`,
  `nonnegFenchelConjugate_dischargeCost`, `fenchelConjugate_energyCost`,
  `fenchelConjugate_chargeCost`, `fenchelConjugate_dischargeCost`, `dualObj_eq_sum_conjugates`.
- **Weak duality and duality gap**: `sum_schedulePrice_mul`, `dualObj_sub_primalWelfare_eq`,
  `primalWelfare_le_dualObj`, `integerPrimalWelfare_le_dualObj`, `offlineOpt_le_dualObj`.
- **KKT best-response dual variables and complementary slackness**: `kktDualVars`,
  `isDualFeasible_kktDualVars`, `bestUtility_le_of_isDualFeasible`, `dualObj_kktDualVars_le`,
  `primalWelfare_eq_dualObj_iff`, `primalWelfare_eq_dualObj_of_kkt`,
  `primalWelfare_eq_dualObj_kktDualVars`.
- **Witness**: `problem_nondegenerate_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2110.02396v3`):

- Section 2.3 and Appendix operational costs: `energyCost`,
  `chargeCost`, `dischargeCost` as zero-infinity box indicator functions.
- Section 2.5: Fenchel conjugate definition
  (Eq. (6)) and explicit conjugates (Eqs. (8)-(10)) via `nonnegFenchelConjugate_energyCost`,
  `nonnegFenchelConjugate_chargeCost`, `nonnegFenchelConjugate_dischargeCost`,
  `fenchelConjugate_energyCost`, `fenchelConjugate_chargeCost`, `fenchelConjugate_dischargeCost`,
  and `dualObj_eq_sum_conjugates`; offline primal (Eqs. (5a)-(5f)) vs. Fenchel dual
  (Eqs. (7a)-(7d)) weak duality via `primalWelfare_le_dualObj`, `integerPrimalWelfare_le_dualObj`,
  and `offlineOpt_le_dualObj`.
- Section 2.6: KKT best-response dual utilities
  (Eq. (11)) via `kktDualVars`, `isDualFeasible_kktDualVars`, `dualObj_kktDualVars_le`, and
  complementary slackness `primalWelfare_eq_dualObj_of_kkt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2110_02396

/-! ### Operational indicator cost functions and Fenchel conjugates -/

/-- Operational indicator cost for reserved energy capacity on `[0, b.eCap]`. -/
noncomputable def energyCost (b : BatteryParams) : ℝ → EReal :=
  Optimization.nonnegBoxIndicator b.eCap

/-- Definitional unfolding of `energyCost`. -/
theorem energyCost_def (b : BatteryParams) :
    energyCost b = Optimization.nonnegBoxIndicator b.eCap :=
  rfl

/-- Applied definitional unfolding of `energyCost`. -/
theorem energyCost_apply (b : BatteryParams) (y : ℝ) :
    energyCost b y = Optimization.nonnegBoxIndicator b.eCap y :=
  rfl

@[simp]
theorem energyCost_of_mem {b : BatteryParams} {y : ℝ} (hy : y ∈ Set.Icc 0 b.eCap) :
    energyCost b y = 0 :=
  Optimization.nonnegBoxIndicator_of_mem hy

@[simp]
theorem energyCost_of_notMem {b : BatteryParams} {y : ℝ} (hy : y ∉ Set.Icc 0 b.eCap) :
    energyCost b y = ⊤ :=
  Optimization.nonnegBoxIndicator_of_notMem hy

@[simp]
theorem energyCost_ne_bot (b : BatteryParams) (y : ℝ) : energyCost b y ≠ ⊥ :=
  Optimization.nonnegBoxIndicator_ne_bot b.eCap y

/-- Operational indicator cost for net charging power on `[-b.pDischargeCap, b.pChargeCap]`. -/
noncomputable def chargeCost (b : BatteryParams) : ℝ → EReal :=
  Optimization.boxIndicator (-b.pDischargeCap) b.pChargeCap

/-- Definitional unfolding of `chargeCost`. -/
theorem chargeCost_def (b : BatteryParams) :
    chargeCost b = Optimization.boxIndicator (-b.pDischargeCap) b.pChargeCap :=
  rfl

/-- Applied definitional unfolding of `chargeCost`. -/
theorem chargeCost_apply (b : BatteryParams) (y : ℝ) :
    chargeCost b y = Optimization.boxIndicator (-b.pDischargeCap) b.pChargeCap y :=
  rfl

@[simp]
theorem chargeCost_of_mem {b : BatteryParams} {y : ℝ}
    (hy : y ∈ Set.Icc (-b.pDischargeCap) b.pChargeCap) :
    chargeCost b y = 0 :=
  Optimization.boxIndicator_of_mem hy

@[simp]
theorem chargeCost_of_notMem {b : BatteryParams} {y : ℝ}
    (hy : y ∉ Set.Icc (-b.pDischargeCap) b.pChargeCap) :
    chargeCost b y = ⊤ :=
  Optimization.boxIndicator_of_notMem hy

@[simp]
theorem chargeCost_ne_bot (b : BatteryParams) (y : ℝ) : chargeCost b y ≠ ⊥ :=
  Optimization.boxIndicator_ne_bot (-b.pDischargeCap) b.pChargeCap y

/-- Operational indicator cost for net discharging power on `[-b.pChargeCap, b.pDischargeCap]`. -/
noncomputable def dischargeCost (b : BatteryParams) : ℝ → EReal :=
  Optimization.boxIndicator (-b.pChargeCap) b.pDischargeCap

/-- Definitional unfolding of `dischargeCost`. -/
theorem dischargeCost_def (b : BatteryParams) :
    dischargeCost b = Optimization.boxIndicator (-b.pChargeCap) b.pDischargeCap :=
  rfl

/-- Applied definitional unfolding of `dischargeCost`. -/
theorem dischargeCost_apply (b : BatteryParams) (y : ℝ) :
    dischargeCost b y = Optimization.boxIndicator (-b.pChargeCap) b.pDischargeCap y :=
  rfl

@[simp]
theorem dischargeCost_of_mem {b : BatteryParams} {y : ℝ}
    (hy : y ∈ Set.Icc (-b.pChargeCap) b.pDischargeCap) :
    dischargeCost b y = 0 :=
  Optimization.boxIndicator_of_mem hy

@[simp]
theorem dischargeCost_of_notMem {b : BatteryParams} {y : ℝ}
    (hy : y ∉ Set.Icc (-b.pChargeCap) b.pDischargeCap) :
    dischargeCost b y = ⊤ :=
  Optimization.boxIndicator_of_notMem hy

@[simp]
theorem dischargeCost_ne_bot (b : BatteryParams) (y : ℝ) : dischargeCost b y ≠ ⊥ :=
  Optimization.boxIndicator_ne_bot (-b.pChargeCap) b.pDischargeCap y

/-- Real-valued linear Fenchel conjugate of the energy capacity constraint at dual price `p`. -/
def energyConjugate (b : BatteryParams) (p : ℝ) : ℝ :=
  b.eCap * p

/-- Definitional unfolding of `energyConjugate`. -/
theorem energyConjugate_def (b : BatteryParams) (p : ℝ) :
    energyConjugate b p = b.eCap * p :=
  rfl

/-- Simplification of `energyConjugate` to `b.eCap * p`. -/
@[simp, grind =]
theorem energyConjugate_eq (b : BatteryParams) (p : ℝ) :
    energyConjugate b p = b.eCap * p :=
  rfl

/-- Real-valued linear Fenchel conjugate of the charging power constraint at dual price `p`. -/
def chargeConjugate (b : BatteryParams) (p : ℝ) : ℝ :=
  b.pChargeCap * p

/-- Definitional unfolding of `chargeConjugate`. -/
theorem chargeConjugate_def (b : BatteryParams) (p : ℝ) :
    chargeConjugate b p = b.pChargeCap * p :=
  rfl

/-- Simplification of `chargeConjugate` to `b.pChargeCap * p`. -/
@[simp, grind =]
theorem chargeConjugate_eq (b : BatteryParams) (p : ℝ) :
    chargeConjugate b p = b.pChargeCap * p :=
  rfl

/-- Real-valued linear Fenchel conjugate of the discharging power constraint at dual price `p`. -/
def dischargeConjugate (b : BatteryParams) (p : ℝ) : ℝ :=
  b.pDischargeCap * p

/-- Definitional unfolding of `dischargeConjugate`. -/
theorem dischargeConjugate_def (b : BatteryParams) (p : ℝ) :
    dischargeConjugate b p = b.pDischargeCap * p :=
  rfl

/-- Simplification of `dischargeConjugate` to `b.pDischargeCap * p`. -/
@[simp, grind =]
theorem dischargeConjugate_eq (b : BatteryParams) (p : ℝ) :
    dischargeConjugate b p = b.pDischargeCap * p :=
  rfl

/-- Nonnegative-domain Fenchel conjugate of `energyCost` equals `energyConjugate`. -/
theorem nonnegFenchelConjugate_energyCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    Optimization.nonnegFenchelConjugate (energyCost b) p =
      ((energyConjugate b p : ℝ) : EReal) := by
  rw [energyCost_def, energyConjugate_def]
  have hfun : Optimization.nonnegBoxIndicator b.eCap = Optimization.boxIndicator 0 b.eCap := by
    ext y
    exact Optimization.nonnegBoxIndicator_def b.eCap y
  rw [hfun]
  exact Optimization.nonnegFenchelConjugate_boxIndicator le_rfl (BatteryParams.eCap_nonneg hb) hp

/-- Nonnegative-domain Fenchel conjugate of `chargeCost` equals `chargeConjugate`. -/
theorem nonnegFenchelConjugate_chargeCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    Optimization.nonnegFenchelConjugate (chargeCost b) p =
      ((chargeConjugate b p : ℝ) : EReal) := by
  rw [chargeCost_def, chargeConjugate_def]
  exact Optimization.nonnegFenchelConjugate_boxIndicator
    (neg_nonpos.mpr (BatteryParams.pDischargeCap_nonneg hb))
    (BatteryParams.pChargeCap_nonneg hb) hp

/-- Nonnegative-domain Fenchel conjugate of `dischargeCost` equals `dischargeConjugate`. -/
theorem nonnegFenchelConjugate_dischargeCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    Optimization.nonnegFenchelConjugate (dischargeCost b) p =
      ((dischargeConjugate b p : ℝ) : EReal) := by
  rw [dischargeCost_def, dischargeConjugate_def]
  exact Optimization.nonnegFenchelConjugate_boxIndicator
    (neg_nonpos.mpr (BatteryParams.pChargeCap_nonneg hb))
    (BatteryParams.pDischargeCap_nonneg hb) hp

/-- Unrestricted Fenchel conjugate of `energyCost` equals `energyConjugate`. -/
theorem fenchelConjugate_energyCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (energyCost b) p =
      ((energyConjugate b p : ℝ) : EReal) := by
  rw [energyCost_def, energyConjugate_def]
  exact Optimization.fenchelConjugate_nonnegBoxIndicator (BatteryParams.eCap_nonneg hb) hp

/-- Unrestricted Fenchel conjugate of `chargeCost` equals `chargeConjugate`. -/
theorem fenchelConjugate_chargeCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (chargeCost b) p =
      ((chargeConjugate b p : ℝ) : EReal) := by
  rw [chargeCost_def, chargeConjugate_def]
  exact Optimization.fenchelConjugate_boxIndicator_of_nonneg
    ((neg_nonpos.mpr (BatteryParams.pDischargeCap_nonneg hb)).trans
      (BatteryParams.pChargeCap_nonneg hb)) hp

/-- Unrestricted Fenchel conjugate of `dischargeCost` equals `dischargeConjugate`. -/
theorem fenchelConjugate_dischargeCost {b : BatteryParams} {p : ℝ}
    (hb : b.Nonneg) (hp : 0 ≤ p) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (dischargeCost b) p =
      ((dischargeConjugate b p : ℝ) : EReal) := by
  rw [dischargeCost_def, dischargeConjugate_def]
  exact Optimization.fenchelConjugate_boxIndicator_of_nonneg
    ((neg_nonpos.mpr (BatteryParams.pChargeCap_nonneg hb)).trans
      (BatteryParams.pDischargeCap_nonneg hb)) hp

/-- Decomposition of the dual objective into user utilities and resource Fenchel conjugates. -/
theorem dualObj_eq_sum_conjugates {N T : ℕ} (b : BatteryParams) (d : DualVars N T) :
    dualObj b d =
      ∑ n : Fin N, d.u n +
        ∑ t : Fin T,
          (energyConjugate b (d.pE t) + chargeConjugate b (d.pC t) +
            dischargeConjugate b (d.pD t)) := by
  rw [dualObj_def]
  simp only [energyConjugate_def, chargeConjugate_def, dischargeConjugate_def]

/-! ### Weak duality and duality gap -/

/-- Weighted sum of option payments equals the time-sum of resource usages priced by `pE`, `pC`,
and `pD`. -/
theorem sum_schedulePrice_mul {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (pE pC pD : Fin T → ℝ) :
    ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
        schedulePrice pE pC pD ((reqs n).optionAt s) * x n s =
      ∑ t : Fin T,
        (totalEnergy reqs x t * pE t + totalCharge reqs x t * pC t +
          totalDischarge reqs x t * pD t) := by
  have hterm :
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
          schedulePrice pE pC pD ((reqs n).optionAt s) * x n s =
        ∑ t : Fin T, ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
          ((((reqs n).optionAt s).capProfile t * x n s) * pE t +
            (((reqs n).optionAt s).chargeProfile t * x n s) * pC t +
            (((reqs n).optionAt s).dischargeProfile t * x n s) * pD t) := by
    calc
      ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
          schedulePrice pE pC pD ((reqs n).optionAt s) * x n s
          = ∑ n : Fin N, ∑ s : Fin (reqs n).options.length, ∑ t : Fin T,
              ((((reqs n).optionAt s).capProfile t * pE t +
                ((reqs n).optionAt s).chargeProfile t * pC t +
                ((reqs n).optionAt s).dischargeProfile t * pD t) * x n s) := by
            refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
            rw [schedulePrice_eq_discharge, Finset.sum_mul]
      _ = ∑ n : Fin N, ∑ t : Fin T, ∑ s : Fin (reqs n).options.length,
            ((((reqs n).optionAt s).capProfile t * pE t +
              ((reqs n).optionAt s).chargeProfile t * pC t +
              ((reqs n).optionAt s).dischargeProfile t * pD t) * x n s) := by
          refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm
      _ = ∑ t : Fin T, ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
            ((((reqs n).optionAt s).capProfile t * pE t +
              ((reqs n).optionAt s).chargeProfile t * pC t +
              ((reqs n).optionAt s).dischargeProfile t * pD t) * x n s) :=
          Finset.sum_comm
      _ = ∑ t : Fin T, ∑ n : Fin N, ∑ s : Fin (reqs n).options.length,
            ((((reqs n).optionAt s).capProfile t * x n s) * pE t +
              (((reqs n).optionAt s).chargeProfile t * x n s) * pC t +
              (((reqs n).optionAt s).dischargeProfile t * x n s) * pD t) := by
          refine Finset.sum_congr rfl fun t _ ↦
            Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          ring
  rw [hterm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, totalEnergy_def, totalCharge_def,
    totalDischarge_def]

/-- Exact algebraic decomposition of the duality gap `dualObj b d - primalWelfare reqs x` into
nonnegative complementary slackness products. -/
theorem dualObj_sub_primalWelfare_eq {N T : ℕ} (b : BatteryParams)
    (reqs : Fin N → StorageRequest T)
    (x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ) (d : DualVars N T) :
    dualObj b d - primalWelfare reqs x =
      ∑ n : Fin N,
        (d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) +
          ∑ s : Fin (reqs n).options.length,
            (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s) +
      ∑ t : Fin T,
        ((b.eCap - totalEnergy reqs x t) * d.pE t +
          (b.pChargeCap - totalCharge reqs x t) * d.pC t +
          (b.pDischargeCap - totalDischarge reqs x t) * d.pD t) := by
  have hN :
      ∑ n : Fin N,
          (d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) +
            ∑ s : Fin (reqs n).options.length,
              (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s) =
        ∑ n : Fin N, d.u n - primalWelfare reqs x +
          ∑ t : Fin T,
            (totalEnergy reqs x t * d.pE t + totalCharge reqs x t * d.pC t +
              totalDischarge reqs x t * d.pD t) := by
    have hinner : ∀ n : Fin N,
        d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) +
          ∑ s : Fin (reqs n).options.length,
            (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s =
          d.u n -
            ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s +
            ∑ s : Fin (reqs n).options.length,
              schedulePrice d.pE d.pC d.pD ((reqs n).optionAt s) * x n s := by
      intro n
      have hs :
          ∑ s : Fin (reqs n).options.length,
              (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s =
            d.u n * (∑ s : Fin (reqs n).options.length, x n s) -
              ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s +
              ∑ s : Fin (reqs n).options.length,
                schedulePrice d.pE d.pC d.pD ((reqs n).optionAt s) * x n s := by
        calc
          ∑ s : Fin (reqs n).options.length,
              (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s
              = ∑ s : Fin (reqs n).options.length,
                  (d.u n * x n s - ((reqs n).optionAt s).valuation * x n s +
                    schedulePrice d.pE d.pC d.pD ((reqs n).optionAt s) * x n s) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [scheduleUtility_def]
                ring
          _ = (∑ s : Fin (reqs n).options.length, d.u n * x n s) -
                (∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s) +
                ∑ s : Fin (reqs n).options.length,
                  schedulePrice d.pE d.pC d.pD ((reqs n).optionAt s) * x n s := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          _ = d.u n * (∑ s : Fin (reqs n).options.length, x n s) -
                ∑ s : Fin (reqs n).options.length, ((reqs n).optionAt s).valuation * x n s +
                ∑ s : Fin (reqs n).options.length,
                  schedulePrice d.pE d.pC d.pD ((reqs n).optionAt s) * x n s := by
                rw [← Finset.mul_sum]
      rw [hs]
      ring
    simp_rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← primalWelfare_def,
      sum_schedulePrice_mul]
  have hT :
      ∑ t : Fin T,
          ((b.eCap - totalEnergy reqs x t) * d.pE t +
            (b.pChargeCap - totalCharge reqs x t) * d.pC t +
            (b.pDischargeCap - totalDischarge reqs x t) * d.pD t) =
        ∑ t : Fin T, (b.eCap * d.pE t + b.pChargeCap * d.pC t + b.pDischargeCap * d.pD t) -
          ∑ t : Fin T,
            (totalEnergy reqs x t * d.pE t + totalCharge reqs x t * d.pC t +
              totalDischarge reqs x t * d.pD t) := by
    calc
      ∑ t : Fin T,
          ((b.eCap - totalEnergy reqs x t) * d.pE t +
            (b.pChargeCap - totalCharge reqs x t) * d.pC t +
            (b.pDischargeCap - totalDischarge reqs x t) * d.pD t)
          = ∑ t : Fin T,
              ((b.eCap * d.pE t + b.pChargeCap * d.pC t + b.pDischargeCap * d.pD t) -
                (totalEnergy reqs x t * d.pE t + totalCharge reqs x t * d.pC t +
                  totalDischarge reqs x t * d.pD t)) := by
            refine Finset.sum_congr rfl fun t _ ↦ ?_
            ring
      _ = ∑ t : Fin T, (b.eCap * d.pE t + b.pChargeCap * d.pC t + b.pDischargeCap * d.pD t) -
            ∑ t : Fin T,
              (totalEnergy reqs x t * d.pE t + totalCharge reqs x t * d.pC t +
                totalDischarge reqs x t * d.pD t) := by
            rw [Finset.sum_sub_distrib]
  rw [hN, hT, dualObj_def]
  ring

/-- Weak duality for the LP relaxation: every relaxed primal-feasible assignment has social welfare
at most the objective of any dual-feasible point. -/
theorem primalWelfare_le_dualObj {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ} {d : DualVars N T}
    (hx : IsRelaxedPrimalFeasible b reqs x) (hd : IsDualFeasible reqs d) :
    primalWelfare reqs x ≤ dualObj b d := by
  rcases (isRelaxedPrimalFeasible_def b reqs x).mp hx with ⟨hx0, hxsum, hxE, hxC, _⟩
  rcases (isDualFeasible_def reqs d).mp hd with ⟨hu0, hpE0, hpC0, hpD0, hutil⟩
  have hgap : 0 ≤ dualObj b d - primalWelfare reqs x := by
    rw [dualObj_sub_primalWelfare_eq]
    refine add_nonneg (Finset.sum_nonneg fun n _ ↦ add_nonneg ?_ ?_)
      (Finset.sum_nonneg fun t _ ↦ ?_)
    · exact mul_nonneg (hu0 n) (sub_nonneg.mpr (hxsum n))
    · refine Finset.sum_nonneg fun s _ ↦ ?_
      exact mul_nonneg (sub_nonneg.mpr (hutil n s)) (hx0 n s)
    · refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact mul_nonneg (sub_nonneg.mpr (hxE t)) (hpE0 t)
      · exact mul_nonneg (sub_nonneg.mpr (hxC t)) (hpC0 t)
      · exact mul_nonneg (sub_nonneg.mpr (hx.totalDischarge_le t)) (hpD0 t)
  exact sub_nonneg.mp hgap

/-- Weak duality for integer primal-feasible assignments. -/
theorem integerPrimalWelfare_le_dualObj {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ} {d : DualVars N T}
    (hx : IsIntegerPrimalFeasible b reqs x) (hd : IsDualFeasible reqs d) :
    primalWelfare reqs x ≤ dualObj b d :=
  primalWelfare_le_dualObj hx.toRelaxed hd

/-- Weak duality for the offline integer optimum under nonnegative battery parameters. -/
theorem offlineOpt_le_dualObj {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T} {d : DualVars N T}
    (hb : b.Nonneg) (hd : IsDualFeasible reqs d) :
    offlineOpt b reqs ≤ dualObj b d :=
  offlineOpt_le_of_all_le hb fun _ hx ↦ integerPrimalWelfare_le_dualObj hx hd

/-! ### KKT best-response dual utilities and complementary slackness -/

/-- Construct dual variables from posted resource prices `pE`, `pC`, `pD` by setting each user's
utility `u n` to the best-response utility `bestUtility (reqs n) pE pC pD`. -/
noncomputable def kktDualVars {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (pE pC pD : Fin T → ℝ) : DualVars N T :=
  ⟨fun n ↦ bestUtility (reqs n) pE pC pD, pE, pC, pD⟩

/-- Definitional unfolding of `kktDualVars`. -/
theorem kktDualVars_def {N T : ℕ} (reqs : Fin N → StorageRequest T)
    (pE pC pD : Fin T → ℝ) :
    kktDualVars reqs pE pC pD = ⟨fun n ↦ bestUtility (reqs n) pE pC pD, pE, pC, pD⟩ :=
  rfl

@[simp, grind =]
theorem kktDualVars_u {N T : ℕ} (reqs : Fin N → StorageRequest T) (pE pC pD : Fin T → ℝ) :
    (kktDualVars reqs pE pC pD).u = fun n ↦ bestUtility (reqs n) pE pC pD :=
  rfl

@[simp, grind =]
theorem kktDualVars_pE {N T : ℕ} (reqs : Fin N → StorageRequest T) (pE pC pD : Fin T → ℝ) :
    (kktDualVars reqs pE pC pD).pE = pE :=
  rfl

@[simp, grind =]
theorem kktDualVars_pC {N T : ℕ} (reqs : Fin N → StorageRequest T) (pE pC pD : Fin T → ℝ) :
    (kktDualVars reqs pE pC pD).pC = pC :=
  rfl

@[simp, grind =]
theorem kktDualVars_pD {N T : ℕ} (reqs : Fin N → StorageRequest T) (pE pC pD : Fin T → ℝ) :
    (kktDualVars reqs pE pC pD).pD = pD :=
  rfl

/-- Any nonnegative posted prices `pE`, `pC`, `pD` induce a dual-feasible point via
`kktDualVars`. -/
theorem isDualFeasible_kktDualVars {N T : ℕ} (reqs : Fin N → StorageRequest T)
    {pE pC pD : Fin T → ℝ} (hpE : ∀ t, 0 ≤ pE t) (hpC : ∀ t, 0 ≤ pC t)
    (hpD : ∀ t, 0 ≤ pD t) :
    IsDualFeasible reqs (kktDualVars reqs pE pC pD) := by
  rw [isDualFeasible_def]
  refine ⟨fun n ↦ bestUtility_nonneg (reqs n) pE pC pD, hpE, hpC, hpD, fun n s ↦ ?_⟩
  exact scheduleUtility_le_bestUtility (reqs n) pE pC pD s

/-- At any dual-feasible point `d`, the KKT best-response utility for request `n` is bounded above
by `d.u n`. -/
theorem bestUtility_le_of_isDualFeasible {N T : ℕ} {reqs : Fin N → StorageRequest T}
    {d : DualVars N T} (hd : IsDualFeasible reqs d) (n : Fin N) :
    bestUtility (reqs n) d.pE d.pC d.pD ≤ d.u n := by
  rw [isDualFeasible_def] at hd
  exact bestUtility_le (reqs n) d.pE d.pC d.pD (hd.1 n) (hd.2.2.2.2 n)

/-- Replacing `d.u` by the KKT best-response utilities does not increase the dual objective. -/
theorem dualObj_kktDualVars_le {N T : ℕ} (b : BatteryParams)
    {reqs : Fin N → StorageRequest T} {d : DualVars N T} (hd : IsDualFeasible reqs d) :
    dualObj b (kktDualVars reqs d.pE d.pC d.pD) ≤ dualObj b d := by
  rw [dualObj_def, dualObj_def]
  simp only [kktDualVars_u, kktDualVars_pE, kktDualVars_pC, kktDualVars_pD]
  exact add_le_add (Finset.sum_le_sum fun n _ ↦ bestUtility_le_of_isDualFeasible hd n) le_rfl

/-- Characterization of zero duality gap (strong duality) via complementary slackness for a
relaxed primal-feasible and dual-feasible pair. -/
theorem primalWelfare_eq_dualObj_iff {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ} {d : DualVars N T}
    (hx : IsRelaxedPrimalFeasible b reqs x) (hd : IsDualFeasible reqs d) :
    primalWelfare reqs x = dualObj b d ↔
      (∀ n, 0 < d.u n → ∑ s : Fin (reqs n).options.length, x n s = 1) ∧
        (∀ n s, 0 < x n s → scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s) = d.u n) ∧
        (∀ t, 0 < d.pE t → totalEnergy reqs x t = b.eCap) ∧
        (∀ t, 0 < d.pC t → totalCharge reqs x t = b.pChargeCap) ∧
        (∀ t, 0 < d.pD t → totalCharge reqs x t = -b.pDischargeCap) := by
  rcases (isRelaxedPrimalFeasible_def b reqs x).mp hx with ⟨hx0, hxsum, hxE, hxC, _⟩
  rcases (isDualFeasible_def reqs d).mp hd with ⟨hu0, hpE0, hpC0, hpD0, hutil⟩
  have hN_nonneg : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) +
        ∑ s : Fin (reqs n).options.length,
          (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s := by
    intro n _
    refine add_nonneg (mul_nonneg (hu0 n) (sub_nonneg.mpr (hxsum n))) ?_
    exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (sub_nonneg.mpr (hutil n s)) (hx0 n s)
  have hT_parts : ∀ t : Fin T,
      0 ≤ (b.eCap - totalEnergy reqs x t) * d.pE t ∧
        0 ≤ (b.pChargeCap - totalCharge reqs x t) * d.pC t ∧
        0 ≤ (b.pDischargeCap - totalDischarge reqs x t) * d.pD t := fun t ↦
    ⟨mul_nonneg (sub_nonneg.mpr (hxE t)) (hpE0 t),
      mul_nonneg (sub_nonneg.mpr (hxC t)) (hpC0 t),
      mul_nonneg (sub_nonneg.mpr (hx.totalDischarge_le t)) (hpD0 t)⟩
  have hT_nonneg : ∀ t ∈ (Finset.univ : Finset (Fin T)),
      0 ≤ (b.eCap - totalEnergy reqs x t) * d.pE t +
        (b.pChargeCap - totalCharge reqs x t) * d.pC t +
        (b.pDischargeCap - totalDischarge reqs x t) * d.pD t := by
    intro t _
    obtain ⟨hE, hC, hD⟩ := hT_parts t
    exact add_nonneg (add_nonneg hE hC) hD
  constructor
  · intro heq
    have hgap0 : dualObj b d - primalWelfare reqs x = 0 := sub_eq_zero.mpr heq.symm
    rw [dualObj_sub_primalWelfare_eq] at hgap0
    have hsplit := (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hN_nonneg)
      (Finset.sum_nonneg hT_nonneg)).mp hgap0
    have hN0 := (Finset.sum_eq_zero_iff_of_nonneg hN_nonneg).mp hsplit.1
    have hT0 := (Finset.sum_eq_zero_iff_of_nonneg hT_nonneg).mp hsplit.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n hu_pos
      have hn0 := hN0 n (Finset.mem_univ n)
      have h1 : 0 ≤ d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) :=
        mul_nonneg (hu0 n) (sub_nonneg.mpr (hxsum n))
      have h2 : 0 ≤ ∑ s : Fin (reqs n).options.length,
          (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s :=
        Finset.sum_nonneg fun s _ ↦ mul_nonneg (sub_nonneg.mpr (hutil n s)) (hx0 n s)
      have hmul0 := ((add_eq_zero_iff_of_nonneg h1 h2).mp hn0).1
      rcases mul_eq_zero.mp hmul0 with hu_zero | hsub0
      · linarith
      · linarith
    · intro n s hs_pos
      have hn0 := hN0 n (Finset.mem_univ n)
      have h1 : 0 ≤ d.u n * (1 - ∑ s' : Fin (reqs n).options.length, x n s') :=
        mul_nonneg (hu0 n) (sub_nonneg.mpr (hxsum n))
      have h2 : 0 ≤ ∑ s' : Fin (reqs n).options.length,
          (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s')) * x n s' :=
        Finset.sum_nonneg fun s' _ ↦ mul_nonneg (sub_nonneg.mpr (hutil n s')) (hx0 n s')
      have hsum0 := ((add_eq_zero_iff_of_nonneg h1 h2).mp hn0).2
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun s' _ ↦
        mul_nonneg (sub_nonneg.mpr (hutil n s')) (hx0 n s')).mp hsum0 s (Finset.mem_univ s)
      rcases mul_eq_zero.mp hterm0 with hsub0 | hx_zero
      · linarith
      · linarith
    · intro t hp_pos
      obtain ⟨hE, hC, hD⟩ := hT_parts t
      have hEC0 := ((add_eq_zero_iff_of_nonneg (add_nonneg hE hC) hD).mp
        (hT0 t (Finset.mem_univ t))).1
      have hE0 := ((add_eq_zero_iff_of_nonneg hE hC).mp hEC0).1
      rcases mul_eq_zero.mp hE0 with hsub0 | hp0
      · linarith
      · linarith
    · intro t hp_pos
      obtain ⟨hE, hC, hD⟩ := hT_parts t
      have hEC0 := ((add_eq_zero_iff_of_nonneg (add_nonneg hE hC) hD).mp
        (hT0 t (Finset.mem_univ t))).1
      have hC0 := ((add_eq_zero_iff_of_nonneg hE hC).mp hEC0).2
      rcases mul_eq_zero.mp hC0 with hsub0 | hp0
      · linarith
      · linarith
    · intro t hp_pos
      obtain ⟨hE, hC, hD⟩ := hT_parts t
      have hD0 := ((add_eq_zero_iff_of_nonneg (add_nonneg hE hC) hD).mp
        (hT0 t (Finset.mem_univ t))).2
      rcases mul_eq_zero.mp hD0 with hsub0 | hp0
      · have hdis := totalDischarge_eq_neg_totalCharge reqs x t
        linarith
      · linarith
  · rintro ⟨hu, hutil_eq, hpE, hpC, hpD⟩
    have hgap0 : dualObj b d - primalWelfare reqs x = 0 := by
      rw [dualObj_sub_primalWelfare_eq]
      refine (add_eq_zero_iff_of_nonneg (Finset.sum_nonneg hN_nonneg)
        (Finset.sum_nonneg hT_nonneg)).mpr ⟨?_, ?_⟩
      · refine Finset.sum_eq_zero fun n _ ↦ ?_
        have h1 : d.u n * (1 - ∑ s : Fin (reqs n).options.length, x n s) = 0 := by
          rcases (hu0 n).eq_or_lt with h0 | hpos
          · rw [← h0, zero_mul]
          · rw [hu n hpos, sub_self, mul_zero]
        have h2 : ∑ s : Fin (reqs n).options.length,
            (d.u n - scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s)) * x n s = 0 := by
          refine Finset.sum_eq_zero fun s _ ↦ ?_
          rcases (hx0 n s).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero]
          · rw [hutil_eq n s hpos, sub_self, zero_mul]
        rw [h1, h2, add_zero]
      · refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hE : (b.eCap - totalEnergy reqs x t) * d.pE t = 0 := by
          rcases (hpE0 t).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero]
          · rw [hpE t hpos, sub_self, zero_mul]
        have hC : (b.pChargeCap - totalCharge reqs x t) * d.pC t = 0 := by
          rcases (hpC0 t).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero]
          · rw [hpC t hpos, sub_self, zero_mul]
        have hD : (b.pDischargeCap - totalDischarge reqs x t) * d.pD t = 0 := by
          rcases (hpD0 t).eq_or_lt with h0 | hpos
          · rw [← h0, mul_zero]
          · rw [totalDischarge_eq_neg_totalCharge, hpD t hpos, neg_neg, sub_self, zero_mul]
        rw [hE, hC, hD, add_zero, add_zero]
    linarith

/-- Complementary slackness: relaxed primal feasibility, dual feasibility, and tightness of all
primal-dual slackness conditions imply strong duality `primalWelfare reqs x = dualObj b d`. -/
theorem primalWelfare_eq_dualObj_of_kkt {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ} {d : DualVars N T}
    (hx : IsRelaxedPrimalFeasible b reqs x) (hd : IsDualFeasible reqs d)
    (hu : ∀ n, 0 < d.u n → ∑ s : Fin (reqs n).options.length, x n s = 1)
    (hutil : ∀ n s, 0 < x n s →
      scheduleUtility d.pE d.pC d.pD ((reqs n).optionAt s) = d.u n)
    (hpE : ∀ t, 0 < d.pE t → totalEnergy reqs x t = b.eCap)
    (hpC : ∀ t, 0 < d.pC t → totalCharge reqs x t = b.pChargeCap)
    (hpD : ∀ t, 0 < d.pD t → totalCharge reqs x t = -b.pDischargeCap) :
    primalWelfare reqs x = dualObj b d :=
  (primalWelfare_eq_dualObj_iff hx hd).mpr ⟨hu, hutil, hpE, hpC, hpD⟩

/-- Complementary slackness specialized to KKT best-response dual variables `kktDualVars`. -/
theorem primalWelfare_eq_dualObj_kktDualVars {N T : ℕ} {b : BatteryParams}
    {reqs : Fin N → StorageRequest T}
    {x : ∀ n : Fin N, Fin (reqs n).options.length → ℝ} {pE pC pD : Fin T → ℝ}
    (hx : IsRelaxedPrimalFeasible b reqs x)
    (hpE0 : ∀ t, 0 ≤ pE t) (hpC0 : ∀ t, 0 ≤ pC t) (hpD0 : ∀ t, 0 ≤ pD t)
    (hu : ∀ n, 0 < bestUtility (reqs n) pE pC pD →
      ∑ s : Fin (reqs n).options.length, x n s = 1)
    (hutil : ∀ n s, 0 < x n s →
      scheduleUtility pE pC pD ((reqs n).optionAt s) = bestUtility (reqs n) pE pC pD)
    (hpE : ∀ t, 0 < pE t → totalEnergy reqs x t = b.eCap)
    (hpC : ∀ t, 0 < pC t → totalCharge reqs x t = b.pChargeCap)
    (hpD : ∀ t, 0 < pD t → totalCharge reqs x t = -b.pDischargeCap) :
    primalWelfare reqs x = dualObj b (kktDualVars reqs pE pC pD) :=
  primalWelfare_eq_dualObj_of_kkt hx (isDualFeasible_kktDualVars reqs hpE0 hpC0 hpD0)
    hu hutil hpE hpC hpD

/-! ### Concrete non-degenerate multi-slot witness -/

/-- Non-degenerate multi-slot (`T = 3`, `N = 3`) benchmark witness on battery `⟨5, 5, 5⟩` with
causal requests, integer primal feasibility, KKT dual feasibility, explicit Fenchel conjugate
evaluations, strict suboptimal duality gap, tight primal-dual optimality, and exact equality with
`offlineOpt`. -/
theorem problem_nondegenerate_witness :
    let b : BatteryParams := ⟨5, 5, 5⟩
    let opt0 : ScheduleOption 3 :=
      ⟨0, 2, fun t ↦ if t.1 < 2 then 3 else 0,
        fun t ↦ if t.1 = 0 then 3 else if t.1 = 2 then -3 else 0, 8⟩
    let opt1a : ScheduleOption 3 :=
      ⟨0, 2, fun t ↦ if t.1 < 2 then 2 else 0,
        fun t ↦ if t.1 = 0 then 2 else if t.1 = 2 then -2 else 0, 5⟩
    let opt1b : ScheduleOption 3 :=
      ⟨1, 2, fun t ↦ if t.1 = 1 then 3 else 0,
        fun t ↦ if t.1 = 1 then 3 else if t.1 = 2 then -3 else 0, 3⟩
    let opt2 : ScheduleOption 3 :=
      ⟨0, 2, fun t ↦ if t.1 < 2 then 3 else 0,
        fun t ↦ if t.1 = 0 then 3 else if t.1 = 2 then -3 else 0, 4⟩
    let reqs : Fin 3 → StorageRequest 3 :=
      fun n ↦ if n.1 = 0 then ⟨0, [opt0]⟩ else if n.1 = 1 then ⟨0, [opt1a, opt1b]⟩ else ⟨0, [opt2]⟩
    let xSub : ∀ n : Fin 3, Fin (reqs n).options.length → ℝ :=
      fun n _ ↦ if n.1 = 0 then 1 else 0
    let xOpt : ∀ n : Fin 3, Fin (reqs n).options.length → ℝ :=
      fun n s ↦ if n.1 = 0 then 1 else if n.1 = 1 ∧ s.1 = 0 then 1 else 0
    let pE : Fin 3 → ℝ := fun t ↦ if t.1 = 1 then 1 else 0
    let pC : Fin 3 → ℝ := fun t ↦ if t.1 = 0 then 1 / 2 else 0
    let pD : Fin 3 → ℝ := fun t ↦ if t.1 = 2 then 1 / 2 else 0
    let d : DualVars 3 3 := kktDualVars reqs pE pC pD
    b.Pos ∧
      (∀ (n : Fin 3) (s : Fin (reqs n).options.length), ((reqs n).optionAt s).IsCausal) ∧
      IsIntegerPrimalFeasible b reqs xSub ∧
      IsIntegerPrimalFeasible b reqs xOpt ∧
      IsDualFeasible reqs d ∧
      Optimization.nonnegFenchelConjugate (energyCost b) 1 = ((5 : ℝ) : EReal) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (energyCost b) 1 = ((5 : ℝ) : EReal) ∧
      Optimization.nonnegFenchelConjugate (chargeCost b) (1 / 2) = (((5 / 2 : ℝ)) : EReal) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (chargeCost b) (1 / 2) =
        (((5 / 2 : ℝ)) : EReal) ∧
      Optimization.nonnegFenchelConjugate (dischargeCost b) (1 / 2) = (((5 / 2 : ℝ)) : EReal) ∧
      TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (dischargeCost b) (1 / 2) =
        (((5 / 2 : ℝ)) : EReal) ∧
      primalWelfare reqs xSub < dualObj b d ∧
      primalWelfare reqs xOpt = dualObj b d ∧
      dualObj b d = offlineOpt b reqs ∧
      offlineOpt b reqs = 13 := by
  dsimp only
  set b : BatteryParams := ⟨5, 5, 5⟩
  set opt0 : ScheduleOption 3 :=
    ⟨0, 2, fun t ↦ if t.1 < 2 then 3 else 0,
      fun t ↦ if t.1 = 0 then 3 else if t.1 = 2 then -3 else 0, 8⟩
  set opt1a : ScheduleOption 3 :=
    ⟨0, 2, fun t ↦ if t.1 < 2 then 2 else 0,
      fun t ↦ if t.1 = 0 then 2 else if t.1 = 2 then -2 else 0, 5⟩
  set opt1b : ScheduleOption 3 :=
    ⟨1, 2, fun t ↦ if t.1 = 1 then 3 else 0,
      fun t ↦ if t.1 = 1 then 3 else if t.1 = 2 then -3 else 0, 3⟩
  set opt2 : ScheduleOption 3 :=
    ⟨0, 2, fun t ↦ if t.1 < 2 then 3 else 0,
      fun t ↦ if t.1 = 0 then 3 else if t.1 = 2 then -3 else 0, 4⟩
  set reqs : Fin 3 → StorageRequest 3 :=
    fun n ↦ if n.1 = 0 then ⟨0, [opt0]⟩ else if n.1 = 1 then ⟨0, [opt1a, opt1b]⟩ else ⟨0, [opt2]⟩
  set xSub : ∀ n : Fin 3, Fin (reqs n).options.length → ℝ :=
    fun n _ ↦ if n.1 = 0 then 1 else 0
  set xOpt : ∀ n : Fin 3, Fin (reqs n).options.length → ℝ :=
    fun n s ↦ if n.1 = 0 then 1 else if n.1 = 1 ∧ s.1 = 0 then 1 else 0
  set pE : Fin 3 → ℝ := fun t ↦ if t.1 = 1 then 1 else 0
  set pC : Fin 3 → ℝ := fun t ↦ if t.1 = 0 then 1 / 2 else 0
  set pD : Fin 3 → ℝ := fun t ↦ if t.1 = 2 then 1 / 2 else 0
  set d : DualVars 3 3 := kktDualVars reqs pE pC pD
  have hbPos : b.Pos := (BatteryParams.pos_def b).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hbNonneg : b.Nonneg := hbPos.toNonneg
  have hCausal0 : opt0.IsCausal := by
    rw [ScheduleOption.isCausal_def]
    refine ⟨fun t ↦ by fin_cases t <;> simp [opt0], fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · fin_cases t <;> simp [opt0, Finset.sum_filter, Fin.sum_univ_three]
    · fin_cases t <;> simp [opt0, Finset.sum_filter, Fin.sum_univ_three]
    · simp [opt0, Fin.sum_univ_three]
  have hCausal1a : opt1a.IsCausal := by
    rw [ScheduleOption.isCausal_def]
    refine ⟨fun t ↦ by fin_cases t <;> simp [opt1a], fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · fin_cases t <;> simp [opt1a, Finset.sum_filter, Fin.sum_univ_three]
    · fin_cases t <;> simp [opt1a, Finset.sum_filter, Fin.sum_univ_three]
    · simp [opt1a, Fin.sum_univ_three]
  have hCausal1b : opt1b.IsCausal := by
    rw [ScheduleOption.isCausal_def]
    refine ⟨fun t ↦ by fin_cases t <;> simp [opt1b], fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · fin_cases t <;> simp [opt1b, Finset.sum_filter, Fin.sum_univ_three]
    · fin_cases t <;> simp [opt1b, Finset.sum_filter, Fin.sum_univ_three]
    · simp [opt1b, Fin.sum_univ_three]
  have hCausal2 : opt2.IsCausal := by
    rw [ScheduleOption.isCausal_def]
    refine ⟨fun t ↦ by fin_cases t <;> simp [opt2], fun t ↦ ?_, fun t ↦ ?_, ?_⟩
    · fin_cases t <;> simp [opt2, Finset.sum_filter, Fin.sum_univ_three]
    · fin_cases t <;> simp [opt2, Finset.sum_filter, Fin.sum_univ_three]
    · simp [opt2, Fin.sum_univ_three]
  have hCausalAll :
      ∀ (n : Fin 3) (s : Fin (reqs n).options.length), ((reqs n).optionAt s).IsCausal := by
    intro n s
    fin_cases n
    · dsimp [reqs] at s; fin_cases s; exact hCausal0
    · dsimp [reqs] at s
      fin_cases s
      · exact hCausal1a
      · exact hCausal1b
    · dsimp [reqs] at s; fin_cases s; exact hCausal2
  have hxSubFeas : IsIntegerPrimalFeasible b reqs xSub := by
    rw [isIntegerPrimalFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n _
      fin_cases n <;> simp [xSub]
    · intro n
      fin_cases n <;> simp [reqs, xSub]
    · intro t
      rw [totalEnergy_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xSub, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
    · intro t
      rw [totalCharge_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xSub, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
    · intro t
      rw [totalCharge_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xSub, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
  have hxOptFeas : IsIntegerPrimalFeasible b reqs xOpt := by
    rw [isIntegerPrimalFeasible_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro n s
      dsimp only [xOpt]
      split_ifs <;> simp
    · intro n
      fin_cases n
      · simp [reqs, xOpt]
      · simp [reqs, xOpt]
      · simp [reqs, xOpt]
    · intro t
      rw [totalEnergy_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xOpt, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
    · intro t
      rw [totalCharge_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xOpt, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
    · intro t
      rw [totalCharge_def, Fin.sum_univ_three]
      fin_cases t <;>
        simp [StorageRequest.optionAt_def, reqs, xOpt, opt0, opt1a, opt1b, opt2, b] <;>
        norm_num
  have hpE0 : ∀ t, 0 ≤ pE t := fun t ↦ by fin_cases t <;> simp [pE]
  have hpC0 : ∀ t, 0 ≤ pC t := fun t ↦ by fin_cases t <;> simp [pC]
  have hpD0 : ∀ t, 0 ≤ pD t := fun t ↦ by fin_cases t <;> simp [pD]
  have hdFeas : IsDualFeasible reqs d :=
    isDualFeasible_kktDualVars reqs hpE0 hpC0 hpD0
  have hutil0 : scheduleUtility pE pC pD opt0 = 2 := by
    simp [scheduleUtility_def, schedulePrice_def, Fin.sum_univ_three, opt0, pE, pC, pD]
    norm_num
  have hutil1a : scheduleUtility pE pC pD opt1a = 1 := by
    simp [scheduleUtility_def, schedulePrice_def, Fin.sum_univ_three, opt1a, pE, pC, pD]
    norm_num
  have hutil1b : scheduleUtility pE pC pD opt1b = -(3 / 2) := by
    simp [scheduleUtility_def, schedulePrice_def, Fin.sum_univ_three, opt1b, pE, pC, pD]
    norm_num
  have hutil2 : scheduleUtility pE pC pD opt2 = -2 := by
    simp [scheduleUtility_def, schedulePrice_def, Fin.sum_univ_three, opt2, pE, pC, pD]
    norm_num
  have hbest0 : bestUtility (reqs 0) pE pC pD = 2 := by
    simp [bestUtility_def, reqs, hutil0]
  have hbest1 : bestUtility (reqs 1) pE pC pD = 1 := by
    simp [bestUtility_def, reqs, hutil1a, hutil1b]
    norm_num
  have hbest2 : bestUtility (reqs 2) pE pC pD = 0 := by
    simp [bestUtility_def, reqs, hutil2]
  have hdualVal : dualObj b d = 13 := by
    rw [dualObj_def]
    simp only [d, kktDualVars_u, kktDualVars_pE, kktDualVars_pC, kktDualVars_pD,
      Fin.sum_univ_three, hbest0, hbest1, hbest2]
    simp [pE, pC, pD, b]
    norm_num
  have hsubVal : primalWelfare reqs xSub = 8 := by
    rw [primalWelfare_def, Fin.sum_univ_three]
    simp [StorageRequest.optionAt_def, reqs, xSub, opt0, opt1a, opt1b, opt2]
  have hoptVal : primalWelfare reqs xOpt = 13 := by
    rw [primalWelfare_def, Fin.sum_univ_three]
    simp [StorageRequest.optionAt_def, reqs, xOpt, opt0, opt1a, opt1b, opt2]
    norm_num
  have htight : primalWelfare reqs xOpt = dualObj b d := by linarith
  have hoff : dualObj b d = offlineOpt b reqs := by
    refine le_antisymm ?_ (offlineOpt_le_dualObj hbNonneg hdFeas)
    rw [← htight]
    exact primalWelfare_le_offlineOpt hxOptFeas
  refine ⟨hbPos, hCausalAll, hxSubFeas, hxOptFeas, hdFeas, ?_, ?_, ?_, ?_, ?_, ?_,
    by linarith, htight, hoff, by linarith⟩
  · rw [nonnegFenchelConjugate_energyCost hbNonneg (by norm_num), energyConjugate_def]
    simp [b]
  · rw [fenchelConjugate_energyCost hbNonneg (by norm_num), energyConjugate_def]
    simp [b]
  · rw [nonnegFenchelConjugate_chargeCost hbNonneg (by norm_num), chargeConjugate_def]
    norm_num [b]
  · rw [fenchelConjugate_chargeCost hbNonneg (by norm_num), chargeConjugate_def]
    norm_num [b]
  · rw [nonnegFenchelConjugate_dischargeCost hbNonneg (by norm_num), dischargeConjugate_def]
    norm_num [b]
  · rw [fenchelConjugate_dischargeCost hbNonneg (by norm_num), dischargeConjugate_def]
    norm_num [b]

end Papers.arxiv_2110_02396
