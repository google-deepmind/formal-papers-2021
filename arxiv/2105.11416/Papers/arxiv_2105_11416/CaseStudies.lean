module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Victor M. Zavala,
   "Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity
   Markets", arXiv:2105.11416 (v1), https://arxiv.org/abs/2105.11416. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2105_11416.PricingSensitivity

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# Multi-Bus Space-Time Equilibrium Instantiation and Ramped Temporal Case Study

Concrete multi-bus space-time network instantiation jointly inhabiting the equilibrium, cleared
price bound, congestion, and sensitivity hypotheses of Section 3, together with the exact 1-bus
4-period ramped temporal market clearing case study and primal-dual scenario certificates from
Section 4.2 (Tables 4–6) of Zhang and Zavala (`arXiv:2105.11416v3`).

## Main declarations

- `Papers.arxiv_2105_11416.twoBusMarket`, `Papers.arxiv_2105_11416.twoBusLinks`,
  `Papers.arxiv_2105_11416.twoBusCap`, `Papers.arxiv_2105_11416.twoBusPrimal`,
  `Papers.arxiv_2105_11416.twoBusDual`,
  `Papers.arxiv_2105_11416.twoBus_joint_equilibrium_and_pricing`:
  2-bus, 2-period DC network jointly inhabiting the equilibrium and sensitivity hypotheses.
- `Papers.arxiv_2105_11416.RampedTemporalPrimalSol`,
  `Papers.arxiv_2105_11416.IsRampedTemporalFeasible`,
  `Papers.arxiv_2105_11416.rampedTemporalObj`, `Papers.arxiv_2105_11416.rampedTemporalSurplus`,
  `Papers.arxiv_2105_11416.IsRampedTemporalOptimal`,
  `Papers.arxiv_2105_11416.RampedTemporalDualSol`,
  `Papers.arxiv_2105_11416.IsRampedTemporalDualFeasible`,
  `Papers.arxiv_2105_11416.rampedTemporalDualObj`,
  `Papers.arxiv_2105_11416.IsRampedTemporalDualOptimal`:
  1-bus 4-period temporal market clearing problem with generator ramp limits and its LP dual.
- `Papers.arxiv_2105_11416.rampedTemporalDual_le_primal`,
  `Papers.arxiv_2105_11416.isRampedTemporalOptimal_and_dualOptimal_of_zero_gap`,
  `Papers.arxiv_2105_11416.rampedTemporal_revenue_adequacy`,
  `Papers.arxiv_2105_11416.rampedTemporal_cost_recovery`:
  weak LP duality, zero-gap optimality, revenue adequacy, and cost recovery.
- `Papers.arxiv_2105_11416.sec42_scenario1_cert` through
  `Papers.arxiv_2105_11416.sec42_scenario9_cert`:
  primal-dual optimality and Table 4–6 accounting certificates for Scenarios 1–9.

## Source correspondence

- Joint non-vacuity of space-time market properties and pricing/sensitivity hypotheses
  (Sections 3.1–3.2): `twoBus_joint_equilibrium_and_pricing`.
- 1-bus 4-period temporal system with ramp constraints and Tables `table:5times_results`,
  `table:5times_payments`, `table:5times_profits` (Section 4.2): `RampedTemporalPrimalSol`,
  `RampedTemporalDualSol`, `rampedTemporalDual_le_primal`, `rampedTemporal_revenue_adequacy`,
  `rampedTemporal_cost_recovery`, `sec42_scenario1_cert`, `sec42_scenario2_cert`,
  `sec42_scenario3_cert`, `sec42_scenarios4_and_5_cert`, `sec42_scenario6_cert`,
  `sec42_scenario7_cert`, `sec42_scenario8_cert`, `sec42_scenario9_cert`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Multi-bus space-time network jointly inhabiting Sections 3.1–3.2 hypotheses -/

/-- Concrete 2-bus (`Fin 2`), 2-period (`Fin 2`) space-time electricity market with one physical
DC transmission line (`Fin 1`, susceptance `1`, angle limit `5`, usage bid `1`) and positive
computing capacities. -/
def twoBusMarket : SpaceTimeMarket (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 1) where
  supplierNode := id
  bidPriceP := fun i t ↦
    if t = 0 then (if i = 0 then 10 else 20) else (if i = 0 then 16 else 17)
  capP := fun _ _ ↦ 25
  consumerNode := id
  bidPriceD := fun _ _ ↦ 30
  capD := fun j t ↦ if j = 1 ∧ t = 0 then 20 else 10
  snd := fun _ ↦ 0
  recv := fun _ ↦ 1
  susceptance := fun _ ↦ 1
  bidPriceF := fun _ _ ↦ 1
  angleLimit := fun _ _ ↦ 5
  compCap := fun _ _ ↦ 50

/-- Two space-time virtual links on `twoBusMarket`: `0` is a spatial link `(1, 0) → (0, 0)` with
bid cost `2`, and `1` is a temporal link `(1, 0) → (1, 1)` with bid cost `3`. -/
def twoBusLinks : Fin 2 → VirtualLink (Fin 2) (Fin 2)
  | 0 => { snd := (1, 0), recv := (0, 0), bidPrice := 2 }
  | 1 => { snd := (1, 0), recv := (1, 1), bidPrice := 3 }

/-- Virtual-link capacities `![4, 10]` on `twoBusMarket`. -/
def twoBusCap : Fin 2 → ℝ := ![4, 10]

/-- Equilibrium primal allocation on `twoBusMarket` with active DC power flow `5` on line `0` at
`t = 0`, congested spatial shift `δ 0 = 4`, and interior temporal shift `δ 1 = 5 < 10`. -/
def twoBusPrimal : STPrimalSol (Fin 2) (Fin 2) (Fin 2) (Fin 2) (Fin 1) (Fin 2) where
  d := fun j t ↦ if j = 1 ∧ t = 0 then 20 else 10
  p := fun i t ↦
    if t = 0 then (if i = 0 then 19 else 6) else (if i = 0 then 10 else 15)
  f := fun k t ↦ if k.2 ∧ t = 0 then 5 else 0
  θ := fun n t ↦ if n = 0 ∧ t = 0 then 5 else 0
  δ := ![4, 5]

/-- Equilibrium dual price vector on `twoBusMarket` with nodal LMPs `10, 20` at `t = 0` and
`16, 17` at `t = 1`, and inactive computing-capacity multipliers `ωu = ωl = 0`. -/
def twoBusDual : STDualSol (Fin 2) (Fin 2) where
  π := fun n t ↦
    if t = 0 then (if n = 0 then 10 else 20) else (if n = 0 then 16 else 17)
  ωu := fun _ _ ↦ 0
  ωl := fun _ _ ↦ 0

private lemma sum_dirEdge_fin1 (g : STDirEdge (Fin 1) → ℝ) :
    (∑ k : STDirEdge (Fin 1), g k) = g (0, true) + g (0, false) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]

/-- Joint non-vacuity of the space-time market clearing model: `twoBusMarket`, `twoBusLinks`,
`twoBusCap`, `twoBusPrimal`, and `twoBusDual` simultaneously satisfy market and virtual-link
nonnegativity, competitive equilibrium, nonempty cleared suppliers and consumers at every
space-time node, positive computing capacities, positive congested flow on spatial link `0`, and
strictly interior flow on temporal link `1`. -/
theorem twoBus_joint_equilibrium_and_pricing :
    twoBusMarket.Nonneg ∧
    AreNonnegVirtualLinks twoBusLinks twoBusCap ∧
    IsSTCompetitiveEquilibrium twoBusMarket twoBusLinks twoBusCap twoBusPrimal twoBusDual ∧
    (∀ n t, (clearedSuppliers twoBusMarket twoBusPrimal n t).Nonempty) ∧
    (∀ n t, (clearedConsumers twoBusMarket twoBusPrimal n t).Nonempty) ∧
    (∀ n t, 0 < twoBusMarket.compCap n t) ∧
    0 < twoBusCap 0 ∧ twoBusPrimal.δ 0 = twoBusCap 0 ∧
    0 < twoBusPrimal.δ 1 ∧ twoBusPrimal.δ 1 < twoBusCap 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_⟩
  · rw [SpaceTimeMarket.nonneg_iff]
    refine ⟨fun i t ↦ ?_, fun _ _ ↦ by norm_num [twoBusMarket],
      fun _ _ ↦ by norm_num [twoBusMarket], fun j t ↦ ?_,
      fun _ ↦ by norm_num [twoBusMarket], fun _ _ ↦ by norm_num [twoBusMarket],
      fun _ _ ↦ by norm_num [twoBusMarket], fun _ _ ↦ by norm_num [twoBusMarket]⟩
    · fin_cases i <;> fin_cases t <;> norm_num [twoBusMarket]
    · fin_cases j <;> fin_cases t <;> norm_num [twoBusMarket]
  · rw [areNonnegVirtualLinks_iff]
    intro v
    fin_cases v <;> norm_num [twoBusLinks, twoBusCap]
  · rw [isSTCompetitiveEquilibrium_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [isSTPrimalFeasible_iff]
      refine ⟨fun n t ↦ ?_, fun l t ↦ ?_, fun n t ↦ ?_, fun j t ↦ ?_,
        fun i t ↦ ?_, fun l t ↦ ?_, fun v ↦ ?_, fun k t ↦ ?_⟩
      · simp_rw [Finset.sum_filter]
        fin_cases n <;> fin_cases t <;>
          (simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool, Fin.sum_univ_two,
            stDirRec_def, stDirSnd_def, twoBusMarket, twoBusLinks, twoBusPrimal, id_eq]; norm_num)
      · fin_cases l; fin_cases t <;> norm_num [twoBusMarket, twoBusPrimal]
      · simp_rw [withdrawnLoad_def, Finset.sum_filter]
        fin_cases n <;> fin_cases t <;>
          (simp only [Fin.sum_univ_two, twoBusMarket, twoBusLinks, twoBusPrimal, id_eq]; norm_num)
      · fin_cases j <;> fin_cases t <;> norm_num [twoBusMarket, twoBusPrimal]
      · fin_cases i <;> fin_cases t <;> norm_num [twoBusMarket, twoBusPrimal]
      · fin_cases l; fin_cases t <;> norm_num [twoBusMarket, twoBusPrimal]
      · fin_cases v <;> norm_num [twoBusCap, twoBusPrimal]
      · rcases k with ⟨l, b⟩
        fin_cases l; cases b <;> fin_cases t <;> norm_num [twoBusPrimal]
    · rw [isSTDualFeasible_iff]; simp [twoBusDual]
    · intro i t p' _ _
      fin_cases i <;> fin_cases t <;>
        simp [stSupplierProfit_def, twoBusMarket, twoBusPrimal, twoBusDual]
    · intro j t d' _ hd'u
      fin_cases j <;> fin_cases t <;>
        (simp only [stConsumerProfit_def, STDualSol.piHat_apply, twoBusMarket, twoBusPrimal,
          twoBusDual, id_eq] at hd'u ⊢; norm_num at hd'u ⊢; linarith)
    · intro v δ' hδ'0 hδ'u
      fin_cases v
      · simp only [stVirtualLinkProfit_def, STDualSol.piHat_apply, twoBusLinks, twoBusCap,
          twoBusPrimal, twoBusDual] at hδ'u ⊢
        norm_num at hδ'u ⊢; linarith
      · norm_num [stVirtualLinkProfit_def, STDualSol.piHat_apply, twoBusLinks, twoBusPrimal,
          twoBusDual]
    · intro t f_t θ_t hkvl hang hf
      rw [sum_dirEdge_fin1, sum_dirEdge_fin1]
      have hk0 := hkvl 0
      have ha0 := hang 0
      have hfF := hf (0, false)
      fin_cases t <;>
        (simp only [stDirEdgeProfit_def, stDirRec_true, stDirSnd_true, stDirRec_false,
          stDirSnd_false, stDirBidPrice_apply, twoBusMarket, twoBusDual, twoBusPrimal] at hk0 ha0 ⊢;
         norm_num at hk0 ha0 ⊢; linarith)
    · intro _ _; simp [twoBusDual]
    · intro _ _; simp [twoBusDual]
  · intro n t
    refine ⟨n, (mem_clearedSuppliers_iff twoBusMarket twoBusPrimal n t n).mpr ⟨rfl, ?_⟩⟩
    fin_cases n <;> fin_cases t <;> norm_num [twoBusPrimal]
  · intro n t
    refine ⟨n, (mem_clearedConsumers_iff twoBusMarket twoBusPrimal n t n).mpr ⟨rfl, ?_⟩⟩
    fin_cases n <;> fin_cases t <;> norm_num [twoBusPrimal]
  · intro _ _; norm_num [twoBusMarket]
  · norm_num [twoBusCap]
  · norm_num [twoBusPrimal]
  · norm_num [twoBusPrimal, twoBusCap]

/-! ### 2. Section 4.2 1-bus 4-period ramped temporal clearing formulation and duality -/

/-- Supplier generation capacities `\bar{p} = [50, 50, 50, 50]` (MWh) in the 4-period model. -/
def sec42CapP : Fin 4 → ℝ := ![50, 50, 50, 50]

/-- Consumer load capacities `\bar{d} = [70, 25, 70, 40]` (MWh) in the 4-period model. -/
def sec42CapD : Fin 4 → ℝ := ![70, 25, 70, 40]

/-- Supplier bidding costs `\alpha^p = [10, 20, 10, 15]` (\$/MWh) in the 4-period model. -/
def sec42BidP : Fin 4 → ℝ := ![10, 20, 10, 15]

/-- Consumer bidding prices `\alpha^d = [30, 60, 40, 50]` (\$/MWh) in the 4-period model. -/
def sec42BidD : Fin 4 → ℝ := ![30, 60, 40, 50]

/-- Temporal virtual-link bidding costs `\alpha^\delta = [3, 3, 3, 3]` (\$/MWh). -/
def sec42Bidδ : Fin 4 → ℝ := ![3, 3, 3, 3]

/-- Sending time indices `![0, 0, 0, 2]` of the four temporal virtual links
`\{(1,2), (1,3), (1,4), (3,4)\}` in 0-based `Fin 4` indexing. -/
def sec42Snd : Fin 4 → Fin 4 := ![0, 0, 0, 2]

/-- Receiving time indices `![1, 2, 3, 3]` of the four temporal virtual links
`\{(1,2), (1,3), (1,4), (3,4)\}` in 0-based `Fin 4` indexing. -/
def sec42Recv : Fin 4 → Fin 4 := ![1, 2, 3, 3]

/-- Generator ramp limit `15` (MWh/period) for `|p_{t+1} - p_t| \le 15`. -/
def sec42RampLimit : ℝ := 15

private lemma sec42Snd_def : sec42Snd = ![0, 0, 0, 2] := by rfl
private lemma sec42Recv_def : sec42Recv = ![1, 2, 3, 3] := by rfl

/-- Primal allocation `(d, p, \delta)` for the 1-bus 4-period ramped temporal market. -/
@[ext]
structure RampedTemporalPrimalSol where
  /-- Cleared demand `d_t` (MWh) at period `t`. -/
  d : Fin 4 → ℝ
  /-- Cleared generation `p_t` (MWh) at period `t`. -/
  p : Fin 4 → ℝ
  /-- Cleared temporal load shift `\delta_v` (MWh) on virtual link `v`. -/
  δ : Fin 4 → ℝ

/-- Primal feasibility for the 1-bus 4-period ramped temporal clearing problem: temporal power
balance, generator ramp limits `|p_{t+1} - p_t| \le 15`, and box bounds on `d, p, \delta`. -/
def IsRampedTemporalFeasible (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : Prop :=
  (∀ t : Fin 4,
    x.p t + (∑ v with sec42Snd v = t, x.δ v) =
      x.d t + (∑ v with sec42Recv v = t, x.δ v)) ∧
  (∀ r : Fin 3,
    -sec42RampLimit ≤ x.p r.succ - x.p r.castSucc ∧
      x.p r.succ - x.p r.castSucc ≤ sec42RampLimit) ∧
  (∀ t : Fin 4, 0 ≤ x.d t ∧ x.d t ≤ sec42CapD t) ∧
  (∀ t : Fin 4, 0 ≤ x.p t ∧ x.p t ≤ sec42CapP t) ∧
  (∀ v : Fin 4, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v)

lemma isRampedTemporalFeasible_def (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    IsRampedTemporalFeasible δbar x =
      ((∀ t : Fin 4,
        x.p t + (∑ v with sec42Snd v = t, x.δ v) =
          x.d t + (∑ v with sec42Recv v = t, x.δ v)) ∧
       (∀ r : Fin 3,
        -sec42RampLimit ≤ x.p r.succ - x.p r.castSucc ∧
          x.p r.succ - x.p r.castSucc ≤ sec42RampLimit) ∧
       (∀ t : Fin 4, 0 ≤ x.d t ∧ x.d t ≤ sec42CapD t) ∧
       (∀ t : Fin 4, 0 ≤ x.p t ∧ x.p t ≤ sec42CapP t) ∧
       (∀ v : Fin 4, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v)) := by rfl

@[simp, grind =]
lemma isRampedTemporalFeasible_iff (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    IsRampedTemporalFeasible δbar x ↔
      (∀ t : Fin 4,
        x.p t + (∑ v with sec42Snd v = t, x.δ v) =
          x.d t + (∑ v with sec42Recv v = t, x.δ v)) ∧
      (∀ r : Fin 3,
        -sec42RampLimit ≤ x.p r.succ - x.p r.castSucc ∧
          x.p r.succ - x.p r.castSucc ≤ sec42RampLimit) ∧
      (∀ t : Fin 4, 0 ≤ x.d t ∧ x.d t ≤ sec42CapD t) ∧
      (∀ t : Fin 4, 0 ≤ x.p t ∧ x.p t ≤ sec42CapP t) ∧
      (∀ v : Fin 4, 0 ≤ x.δ v ∧ x.δ v ≤ δbar v) := by rfl

/-- Primal objective (negative social surplus) of the 1-bus 4-period ramped temporal market. -/
def rampedTemporalObj (x : RampedTemporalPrimalSol) : ℝ :=
  (∑ t : Fin 4, (sec42BidP t * x.p t - sec42BidD t * x.d t)) +
    (∑ v : Fin 4, sec42Bidδ v * x.δ v)

lemma rampedTemporalObj_def (x : RampedTemporalPrimalSol) :
    rampedTemporalObj x =
      (∑ t : Fin 4, (sec42BidP t * x.p t - sec42BidD t * x.d t)) +
        (∑ v : Fin 4, sec42Bidδ v * x.δ v) := by rfl

/-- Total social surplus `\phi = -rampedTemporalObj x` (\$) of the ramped temporal market. -/
def rampedTemporalSurplus (x : RampedTemporalPrimalSol) : ℝ :=
  -rampedTemporalObj x

lemma rampedTemporalSurplus_def (x : RampedTemporalPrimalSol) :
    rampedTemporalSurplus x = -rampedTemporalObj x := by rfl

/-- Primal optimality for the 1-bus 4-period ramped temporal market clearing problem. -/
def IsRampedTemporalOptimal (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : Prop :=
  IsRampedTemporalFeasible δbar x ∧
    ∀ x', IsRampedTemporalFeasible δbar x' → rampedTemporalObj x ≤ rampedTemporalObj x'

lemma isRampedTemporalOptimal_def (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    IsRampedTemporalOptimal δbar x =
      (IsRampedTemporalFeasible δbar x ∧
        ∀ x', IsRampedTemporalFeasible δbar x' → rampedTemporalObj x ≤ rampedTemporalObj x') := by
  rfl

@[simp, grind =]
lemma isRampedTemporalOptimal_iff (δbar : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    IsRampedTemporalOptimal δbar x ↔
      IsRampedTemporalFeasible δbar x ∧
        ∀ x', IsRampedTemporalFeasible δbar x' → rampedTemporalObj x ≤ rampedTemporalObj x' := by
  rfl

/-- Dual solution `(\pi, \mu^u, \mu^l)` for the 1-bus 4-period ramped temporal clearing problem,
pairing temporal LMPs `\pi` with nonnegative ramp-up and ramp-down multipliers `\mu^u, \mu^l`. -/
@[ext]
structure RampedTemporalDualSol where
  /-- Temporal locational marginal prices `\pi_t` (\$/MWh). -/
  π : Fin 4 → ℝ
  /-- Ramp-up multipliers `\mu^u_r \ge 0` for `p_{r+1} - p_r \le 15`. -/
  μu : Fin 3 → ℝ
  /-- Ramp-down multipliers `\mu^l_r \ge 0` for `p_r - p_{r+1} \le 15`. -/
  μl : Fin 3 → ℝ

/-- Dual feasibility (`\mu^u_r \ge 0` and `\mu^l_r \ge 0`) for `RampedTemporalDualSol`. -/
def IsRampedTemporalDualFeasible (y : RampedTemporalDualSol) : Prop :=
  (∀ r : Fin 3, 0 ≤ y.μu r) ∧ (∀ r : Fin 3, 0 ≤ y.μl r)

lemma isRampedTemporalDualFeasible_def (y : RampedTemporalDualSol) :
    IsRampedTemporalDualFeasible y =
      ((∀ r : Fin 3, 0 ≤ y.μu r) ∧ (∀ r : Fin 3, 0 ≤ y.μl r)) := by rfl

@[simp, grind =]
lemma isRampedTemporalDualFeasible_iff (y : RampedTemporalDualSol) :
    IsRampedTemporalDualFeasible y ↔
      (∀ r : Fin 3, 0 ≤ y.μu r) ∧ (∀ r : Fin 3, 0 ≤ y.μl r) := by rfl

/-- Ramp-adjusted effective marginal price seen by generation `p_t` in the Lagrangian dual. -/
def rampedSupplierEffPrice (y : RampedTemporalDualSol) : Fin 4 → ℝ :=
  ![y.π 0 + (y.μu 0 - y.μl 0),
    y.π 1 - (y.μu 0 - y.μl 0) + (y.μu 1 - y.μl 1),
    y.π 2 - (y.μu 1 - y.μl 1) + (y.μu 2 - y.μl 2),
    y.π 3 - (y.μu 2 - y.μl 2)]

lemma rampedSupplierEffPrice_def (y : RampedTemporalDualSol) :
    rampedSupplierEffPrice y =
      ![y.π 0 + (y.μu 0 - y.μl 0),
        y.π 1 - (y.μu 0 - y.μl 0) + (y.μu 1 - y.μl 1),
        y.π 2 - (y.μu 1 - y.μl 1) + (y.μu 2 - y.μl 2),
        y.π 3 - (y.μu 2 - y.μl 2)] := by rfl

/-- Closed-form dual objective for the 1-bus 4-period ramped temporal LP. -/
def rampedTemporalDualObj (δbar : Fin 4 → ℝ) (y : RampedTemporalDualSol) : ℝ :=
  - (∑ t : Fin 4, max (sec42BidD t - y.π t) 0 * sec42CapD t)
  - (∑ t : Fin 4, max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t)
  - (∑ v : Fin 4, max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v)
  - (∑ r : Fin 3, sec42RampLimit * (y.μu r + y.μl r))

lemma rampedTemporalDualObj_def (δbar : Fin 4 → ℝ) (y : RampedTemporalDualSol) :
    rampedTemporalDualObj δbar y =
      - (∑ t : Fin 4, max (sec42BidD t - y.π t) 0 * sec42CapD t)
      - (∑ t : Fin 4, max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t)
      - (∑ v : Fin 4, max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v)
      - (∑ r : Fin 3, sec42RampLimit * (y.μu r + y.μl r)) := by rfl

/-- Dual optimality for the 1-bus 4-period ramped temporal clearing problem. -/
def IsRampedTemporalDualOptimal (δbar : Fin 4 → ℝ) (y : RampedTemporalDualSol) : Prop :=
  IsRampedTemporalDualFeasible y ∧
    ∀ y', IsRampedTemporalDualFeasible y' →
      rampedTemporalDualObj δbar y' ≤ rampedTemporalDualObj δbar y

lemma isRampedTemporalDualOptimal_def (δbar : Fin 4 → ℝ) (y : RampedTemporalDualSol) :
    IsRampedTemporalDualOptimal δbar y =
      (IsRampedTemporalDualFeasible y ∧
        ∀ y', IsRampedTemporalDualFeasible y' →
          rampedTemporalDualObj δbar y' ≤ rampedTemporalDualObj δbar y) := by rfl

@[simp, grind =]
lemma isRampedTemporalDualOptimal_iff (δbar : Fin 4 → ℝ) (y : RampedTemporalDualSol) :
    IsRampedTemporalDualOptimal δbar y ↔
      IsRampedTemporalDualFeasible y ∧
        ∀ y', IsRampedTemporalDualFeasible y' →
          rampedTemporalDualObj δbar y' ≤ rampedTemporalDualObj δbar y := by rfl

/-- Total load payment `\sum_t \pi_t d_t` (\$) across the 4-period horizon. -/
def rampedLoadPayment (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ t : Fin 4, π t * x.d t

/-- Total supplier revenue `\sum_t \pi_t p_t` (\$) across the 4-period horizon. -/
def rampedSupplierRevenue (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ t : Fin 4, π t * x.p t

/-- Total virtual-link revenue `\sum_v (\pi_{\mathrm{snd}(v)} - \pi_{\mathrm{rec}(v)}) \delta_v`
(\$) across all four temporal virtual links. -/
def rampedVLRevenue (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ v : Fin 4, (π (sec42Snd v) - π (sec42Recv v)) * x.δ v

/-- Total DaCe load profit `\sum_t (\alpha^d_t - \pi_t) d_t` (\$) across the 4-period
horizon. -/
def rampedLoadsProfit (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ t : Fin 4, (sec42BidD t - π t) * x.d t

/-- Total virtual-link profit `\sum_v (\pi_{\mathrm{snd}(v)} - \pi_{\mathrm{rec}(v)} -
\alpha^\delta_v) \delta_v` (\$) across all four temporal virtual links. -/
def rampedVLProfit (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ v : Fin 4, (π (sec42Snd v) - π (sec42Recv v) - sec42Bidδ v) * x.δ v

/-- Total ramped supplier profit `\sum_t (\pi_t - \alpha^p_t) p_t` (\$) across the 4-period
horizon. -/
def rampedSuppliersProfit (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) : ℝ :=
  ∑ t : Fin 4, (π t - sec42BidP t) * x.p t

lemma rampedLoadPayment_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedLoadPayment π x = ∑ t : Fin 4, π t * x.d t := by rfl
lemma rampedSupplierRevenue_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedSupplierRevenue π x = ∑ t : Fin 4, π t * x.p t := by rfl
lemma rampedVLRevenue_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedVLRevenue π x = ∑ v : Fin 4, (π (sec42Snd v) - π (sec42Recv v)) * x.δ v := by rfl
lemma rampedLoadsProfit_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedLoadsProfit π x = ∑ t : Fin 4, (sec42BidD t - π t) * x.d t := by rfl
lemma rampedVLProfit_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedVLProfit π x =
      ∑ v : Fin 4, (π (sec42Snd v) - π (sec42Recv v) - sec42Bidδ v) * x.δ v := by rfl
lemma rampedSuppliersProfit_def (π : Fin 4 → ℝ) (x : RampedTemporalPrimalSol) :
    rampedSuppliersProfit π x = ∑ t : Fin 4, (π t - sec42BidP t) * x.p t := by rfl

private lemma mul_le_max_zero_mul' {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    a * z ≤ max a 0 * u := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha hz0
  · rw [max_eq_left ha]
    exact mul_le_mul_of_nonneg_left hzu ha

private lemma ramped_balance_weighted_sum (π : Fin 4 → ℝ) {δbar : Fin 4 → ℝ}
    {x : RampedTemporalPrimalSol} (hx : IsRampedTemporalFeasible δbar x) :
    (∑ t : Fin 4, π t * x.d t) =
      (∑ t : Fin 4, π t * x.p t) +
      (∑ v : Fin 4, (π (sec42Snd v) - π (sec42Recv v)) * x.δ v) := by
  have hbal := ((isRampedTemporalFeasible_iff δbar x).mp hx).1
  have hb0 := hbal 0
  have hb1 := hbal 1
  have hb2 := hbal 2
  have hb3 := hbal 3
  simp_rw [Finset.sum_filter, Fin.sum_univ_four, sec42Snd_def, sec42Recv_def] at hb0 hb1 hb2 hb3
  norm_num at hb0 hb1 hb2 hb3
  simp only [Fin.sum_univ_four, sec42Snd, sec42Recv]
  norm_num
  linear_combination -π 0 * hb0 - π 1 * hb1 - π 2 * hb2 - π 3 * hb3

private lemma rampedTemporal_gap_eq {δbar : Fin 4 → ℝ} {x : RampedTemporalPrimalSol}
    (hx : IsRampedTemporalFeasible δbar x) (y : RampedTemporalDualSol) :
    rampedTemporalObj x - rampedTemporalDualObj δbar y =
      (∑ t : Fin 4, (max (sec42BidD t - y.π t) 0 * sec42CapD t -
        (sec42BidD t - y.π t) * x.d t)) +
      (∑ t : Fin 4, (max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t -
        (rampedSupplierEffPrice y t - sec42BidP t) * x.p t)) +
      (∑ v : Fin 4, (max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v -
        (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) * x.δ v)) +
      (∑ r : Fin 3, y.μu r * (sec42RampLimit - (x.p r.succ - x.p r.castSucc))) +
      (∑ r : Fin 3, y.μl r * (sec42RampLimit + (x.p r.succ - x.p r.castSucc))) := by
  have hbal := ramped_balance_weighted_sum y.π hx
  rw [rampedTemporalObj_def, rampedTemporalDualObj_def]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, rampedSupplierEffPrice_def] at hbal ⊢
  norm_num
  linarith

/-- **Revenue adequacy for the ramped temporal market**: for any feasible allocation `x` and any
price vector `\pi`, total consumer payments equal supplier revenue plus virtual-link revenue. -/
theorem rampedTemporal_revenue_adequacy {δbar : Fin 4 → ℝ} {x : RampedTemporalPrimalSol}
    (hx : IsRampedTemporalFeasible δbar x) (π : Fin 4 → ℝ) :
    rampedLoadPayment π x = rampedSupplierRevenue π x + rampedVLRevenue π x :=
  ramped_balance_weighted_sum π hx

/-- **Weak LP duality for the ramped temporal market**: for any primal feasible `x` and dual
feasible `y`, `rampedTemporalDualObj δbar y ≤ rampedTemporalObj x`. -/
theorem rampedTemporalDual_le_primal {δbar : Fin 4 → ℝ}
    {x : RampedTemporalPrimalSol} (hx : IsRampedTemporalFeasible δbar x)
    {y : RampedTemporalDualSol} (hy : IsRampedTemporalDualFeasible y) :
    rampedTemporalDualObj δbar y ≤ rampedTemporalObj x := by
  rw [← sub_nonneg, rampedTemporal_gap_eq hx y]
  rw [isRampedTemporalFeasible_iff] at hx
  rw [isRampedTemporalDualFeasible_iff] at hy
  rcases hx with ⟨_, hramp, hd, hp, hδ⟩
  have hD : 0 ≤ ∑ t : Fin 4, (max (sec42BidD t - y.π t) 0 * sec42CapD t -
      (sec42BidD t - y.π t) * x.d t) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hd t).1 (hd t).2)
  have hP : 0 ≤ ∑ t : Fin 4, (max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t -
      (rampedSupplierEffPrice y t - sec42BidP t) * x.p t) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hp t).1 (hp t).2)
  have hV : 0 ≤ ∑ v : Fin 4,
      (max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v -
        (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) * x.δ v) :=
    Finset.sum_nonneg fun v _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hδ v).1 (hδ v).2)
  have hU : 0 ≤ ∑ r : Fin 3, y.μu r * (sec42RampLimit - (x.p r.succ - x.p r.castSucc)) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hy.1 r) (sub_nonneg.mpr (hramp r).2)
  have hL : 0 ≤ ∑ r : Fin 3, y.μl r * (sec42RampLimit + (x.p r.succ - x.p r.castSucc)) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hy.2 r) (by linarith [(hramp r).1])
  linarith

/-- **Zero-gap primal-dual optimality for the ramped temporal market**: any primal feasible `x`
and dual feasible `y` with `rampedTemporalDualObj δbar y = rampedTemporalObj x` are simultaneously
primal optimal and dual optimal. -/
theorem isRampedTemporalOptimal_and_dualOptimal_of_zero_gap {δbar : Fin 4 → ℝ}
    {x : RampedTemporalPrimalSol} (hx : IsRampedTemporalFeasible δbar x)
    {y : RampedTemporalDualSol} (hy : IsRampedTemporalDualFeasible y)
    (hgap : rampedTemporalDualObj δbar y = rampedTemporalObj x) :
    IsRampedTemporalOptimal δbar x ∧ IsRampedTemporalDualOptimal δbar y :=
  ⟨⟨hx, fun _ hx' ↦ hgap ▸ rampedTemporalDual_le_primal hx' hy⟩,
   ⟨hy, fun _ hy' ↦ (rampedTemporalDual_le_primal hx hy').trans_eq hgap.symm⟩⟩

/-- **Cost recovery for the ramped temporal market**: at any zero-gap primal-dual solution
`(x, y)`, DaCe loads, virtual links, and the ramped generator each earn nonnegative total profit. -/
theorem rampedTemporal_cost_recovery {δbar : Fin 4 → ℝ}
    {x : RampedTemporalPrimalSol} (hx : IsRampedTemporalFeasible δbar x)
    {y : RampedTemporalDualSol} (hy : IsRampedTemporalDualFeasible y)
    (hgap : rampedTemporalDualObj δbar y = rampedTemporalObj x) :
    0 ≤ rampedLoadsProfit y.π x ∧ 0 ≤ rampedVLProfit y.π x ∧ 0 ≤ rampedSuppliersProfit y.π x := by
  have h0 : rampedTemporalObj x - rampedTemporalDualObj δbar y = 0 := by linarith
  rw [rampedTemporal_gap_eq hx y] at h0
  rcases (isRampedTemporalFeasible_iff δbar x).mp hx with ⟨_, hramp, hd, hp, hδ⟩
  rcases (isRampedTemporalDualFeasible_iff y).mp hy with ⟨hμu, hμl⟩
  have hsD : 0 ≤ ∑ t : Fin 4, (max (sec42BidD t - y.π t) 0 * sec42CapD t -
      (sec42BidD t - y.π t) * x.d t) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hd t).1 (hd t).2)
  have hsP : 0 ≤ ∑ t : Fin 4, (max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t -
      (rampedSupplierEffPrice y t - sec42BidP t) * x.p t) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hp t).1 (hp t).2)
  have hsV : 0 ≤ ∑ v : Fin 4,
      (max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v -
        (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) * x.δ v) :=
    Finset.sum_nonneg fun v _ ↦ sub_nonneg.mpr (mul_le_max_zero_mul' (hδ v).1 (hδ v).2)
  have hsU : 0 ≤ ∑ r : Fin 3, y.μu r * (sec42RampLimit - (x.p r.succ - x.p r.castSucc)) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hμu r) (sub_nonneg.mpr (hramp r).2)
  have hsL : 0 ≤ ∑ r : Fin 3, y.μl r * (sec42RampLimit + (x.p r.succ - x.p r.castSucc)) :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hμl r) (by linarith [(hramp r).1])
  have hD_eq : rampedLoadsProfit y.π x =
      ∑ t : Fin 4, max (sec42BidD t - y.π t) 0 * sec42CapD t := by
    rw [rampedLoadsProfit_def]; linarith [Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun t : Fin 4 ↦ max (sec42BidD t - y.π t) 0 * sec42CapD t)
      (g := fun t : Fin 4 ↦ (sec42BidD t - y.π t) * x.d t)]
  have hV_eq : rampedVLProfit y.π x =
      ∑ v : Fin 4, max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v := by
    rw [rampedVLProfit_def]; linarith [Finset.sum_sub_distrib (s := Finset.univ)
      (f := fun v : Fin 4 ↦ max (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) 0 * δbar v)
      (g := fun v : Fin 4 ↦ (y.π (sec42Snd v) - y.π (sec42Recv v) - sec42Bidδ v) * x.δ v)]
  have hS_eq : rampedSuppliersProfit y.π x =
      (∑ t : Fin 4, max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t) +
      (∑ r : Fin 3, sec42RampLimit * (y.μu r + y.μl r)) := by
    have hmid : (∑ t : Fin 4, (max (rampedSupplierEffPrice y t - sec42BidP t) 0 * sec42CapP t -
          (rampedSupplierEffPrice y t - sec42BidP t) * x.p t)) +
        (∑ r : Fin 3, y.μu r * (sec42RampLimit - (x.p r.succ - x.p r.castSucc))) +
        (∑ r : Fin 3, y.μl r * (sec42RampLimit + (x.p r.succ - x.p r.castSucc))) = 0 := by linarith
    rw [rampedSuppliersProfit_def]
    simp only [Fin.sum_univ_four, Fin.sum_univ_three, rampedSupplierEffPrice_def] at hmid ⊢
    norm_num at hmid ⊢; linarith
  exact ⟨hD_eq ▸ Finset.sum_nonneg fun t _ ↦
      mul_nonneg (le_max_right _ 0) ((hd t).1.trans (hd t).2),
    hV_eq ▸ Finset.sum_nonneg fun v _ ↦
      mul_nonneg (le_max_right _ 0) ((hδ v).1.trans (hδ v).2),
    hS_eq ▸ add_nonneg
      (Finset.sum_nonneg fun t _ ↦ mul_nonneg (le_max_right _ 0) ((hp t).1.trans (hp t).2))
      (Finset.sum_nonneg fun r _ ↦
        mul_nonneg (by norm_num [sec42RampLimit]) (add_nonneg (hμu r) (hμl r)))⟩

/-! ### 3. Primal-dual optimality and accounting certificates for Section 4.2 scenarios -/

/-- Scenario 1 primal solution (`\bar{\delta} = [0, 0, 0, 0]`): `d = p = [40, 25, 40, 40]`,
`\delta = [0, 0, 0, 0]`. -/
def sec42Primal1 : RampedTemporalPrimalSol := ⟨![40, 25, 40, 40], ![40, 25, 40, 40], ![0, 0, 0, 0]⟩

/-- Scenario 1 dual certificate: `\pi = [30, -30, 40, 15]` (ramp-induced negative LMP),
`\mu^u = [0, 30, 0]`, `\mu^l = [20, 0, 0]`. -/
def sec42Dual1 : RampedTemporalDualSol := ⟨![30, -30, 40, 15], ![0, 30, 0], ![20, 0, 0]⟩

/-- Scenario 2 primal solution (`\bar{\delta} = [8, 0, 0, 0]`): `d = [56, 25, 48, 40]`,
`p = [48, 33, 48, 40]`, `\delta = [8, 0, 0, 0]`. -/
def sec42Primal2 : RampedTemporalPrimalSol :=
  ⟨![56, 25, 48, 40], ![48, 33, 48, 40], ![8, 0, 0, 0]⟩

/-- Scenario 2 dual certificate: `\pi = [30, -30, 40, 15]`, `\mu^u = [0, 30, 0]`,
`\mu^l = [20, 0, 0]`. -/
def sec42Dual2 : RampedTemporalDualSol := ⟨![30, -30, 40, 15], ![0, 30, 0], ![20, 0, 0]⟩

/-- Scenario 3 primal solution (`\bar{\delta} = [10, 0, 0, 0]`): `d = [60, 25, 50, 40]`,
`p = [50, 35, 50, 40]`, `\delta = [10, 0, 0, 0]`. -/
def sec42Primal3 : RampedTemporalPrimalSol :=
  ⟨![60, 25, 50, 40], ![50, 35, 50, 40], ![10, 0, 0, 0]⟩

/-- Scenario 3 dual certificate: `\pi = [30, 20, 40, 15]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual3 : RampedTemporalDualSol := ⟨![30, 20, 40, 15], ![0, 0, 0], ![0, 0, 0]⟩

/-- Scenarios 4 and 5 primal solution (`\bar{\delta} = [21, 0, 0, 0]` and `[21, 20, 0, 0]`):
`d = [70, 25, 50, 40]`, `p = [50, 45, 50, 40]`, `\delta = [20, 0, 0, 0]`. -/
def sec42Primal4 : RampedTemporalPrimalSol :=
  ⟨![70, 25, 50, 40], ![50, 45, 50, 40], ![20, 0, 0, 0]⟩

/-- Scenarios 4 and 5 dual certificate: `\pi = [23, 20, 40, 15]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual4 : RampedTemporalDualSol := ⟨![23, 20, 40, 15], ![0, 0, 0], ![0, 0, 0]⟩

/-- Scenario 6 primal solution (`\bar{\delta} = [11, 0, 11, 0]`): `d = [70, 25, 50, 40]`,
`p = [50, 35, 50, 50]`, `\delta = [10, 0, 10, 0]`. -/
def sec42Primal6 : RampedTemporalPrimalSol :=
  ⟨![70, 25, 50, 40], ![50, 35, 50, 50], ![10, 0, 10, 0]⟩

/-- Scenario 6 dual certificate: `\pi = [23, 20, 40, 20]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual6 : RampedTemporalDualSol := ⟨![23, 20, 40, 20], ![0, 0, 0], ![0, 0, 0]⟩

/-- Scenario 7 primal solution (`\bar{\delta} = [11, 0, 11, 10]`): `d = [61, 25, 60, 40]`,
`p = [50, 36, 50, 50]`, `\delta = [11, 0, 0, 10]`. -/
def sec42Primal7 : RampedTemporalPrimalSol :=
  ⟨![61, 25, 60, 40], ![50, 36, 50, 50], ![11, 0, 0, 10]⟩

/-- Scenario 7 dual certificate: `\pi = [30, 20, 40, 27]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual7 : RampedTemporalDualSol := ⟨![30, 20, 40, 27], ![0, 0, 0], ![0, 0, 0]⟩

/-- Scenario 8 primal solution (`\bar{\delta} = [11, 0, 11, 20]`): `d = [61, 25, 60, 40]`,
`p = [50, 36, 50, 50]`, `\delta = [11, 0, 0, 10]`. -/
def sec42Primal8 : RampedTemporalPrimalSol :=
  ⟨![61, 25, 60, 40], ![50, 36, 50, 50], ![11, 0, 0, 10]⟩

/-- Scenario 8 dual certificate: `\pi = [30, 20, 40, 37]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual8 : RampedTemporalDualSol := ⟨![30, 20, 40, 37], ![0, 0, 0], ![0, 0, 0]⟩

/-- Scenario 9 primal solution (`\bar{\delta} = [21, 0, 11, 20]`): `d = [70, 25, 60, 40]`,
`p = [50, 45, 50, 50]`, `\delta = [20, 0, 0, 10]`. -/
def sec42Primal9 : RampedTemporalPrimalSol :=
  ⟨![70, 25, 60, 40], ![50, 45, 50, 50], ![20, 0, 0, 10]⟩

/-- Scenario 9 dual certificate: `\pi = [23, 20, 40, 37]`, `\mu^u = \mu^l = [0, 0, 0]`. -/
def sec42Dual9 : RampedTemporalDualSol := ⟨![23, 20, 40, 37], ![0, 0, 0], ![0, 0, 0]⟩

private lemma isRampedTemporalFeasible_of_explicit {δbar : Fin 4 → ℝ} {x : RampedTemporalPrimalSol}
    (hb : x.p 0 + (x.δ 0 + x.δ 1 + x.δ 2) = x.d 0 ∧ x.p 1 = x.d 1 + x.δ 0 ∧
      x.p 2 + x.δ 3 = x.d 2 + x.δ 1 ∧ x.p 3 = x.d 3 + (x.δ 2 + x.δ 3))
    (hr : -15 ≤ x.p 1 - x.p 0 ∧ x.p 1 - x.p 0 ≤ 15 ∧
      -15 ≤ x.p 2 - x.p 1 ∧ x.p 2 - x.p 1 ≤ 15 ∧ -15 ≤ x.p 3 - x.p 2 ∧ x.p 3 - x.p 2 ≤ 15)
    (hd : 0 ≤ x.d 0 ∧ x.d 0 ≤ 70 ∧ 0 ≤ x.d 1 ∧ x.d 1 ≤ 25 ∧
      0 ≤ x.d 2 ∧ x.d 2 ≤ 70 ∧ 0 ≤ x.d 3 ∧ x.d 3 ≤ 40)
    (hp : 0 ≤ x.p 0 ∧ x.p 0 ≤ 50 ∧ 0 ≤ x.p 1 ∧ x.p 1 ≤ 50 ∧
      0 ≤ x.p 2 ∧ x.p 2 ≤ 50 ∧ 0 ≤ x.p 3 ∧ x.p 3 ≤ 50)
    (hδ : 0 ≤ x.δ 0 ∧ x.δ 0 ≤ δbar 0 ∧ 0 ≤ x.δ 1 ∧ x.δ 1 ≤ δbar 1 ∧
      0 ≤ x.δ 2 ∧ x.δ 2 ≤ δbar 2 ∧ 0 ≤ x.δ 3 ∧ x.δ 3 ≤ δbar 3) :
    IsRampedTemporalFeasible δbar x := by
  rw [isRampedTemporalFeasible_iff]
  refine ⟨fun t ↦ ?_, fun r ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun v ↦ ?_⟩
  · simp_rw [Finset.sum_filter, Fin.sum_univ_four, sec42Snd_def, sec42Recv_def]
    fin_cases t <;> (norm_num; linarith)
  · fin_cases r <;> (simp only [sec42RampLimit]; norm_num; constructor <;> linarith)
  · fin_cases t <;> (simp only [sec42CapD]; norm_num; constructor <;> linarith)
  · fin_cases t <;> (simp only [sec42CapP]; norm_num; constructor <;> linarith)
  · fin_cases v <;> (norm_num; constructor <;> linarith)

private lemma isRampedTemporalDualFeasible_of_explicit {y : RampedTemporalDualSol}
    (h : 0 ≤ y.μu 0 ∧ 0 ≤ y.μu 1 ∧ 0 ≤ y.μu 2 ∧ 0 ≤ y.μl 0 ∧ 0 ≤ y.μl 1 ∧ 0 ≤ y.μl 2) :
    IsRampedTemporalDualFeasible y := by
  rw [isRampedTemporalDualFeasible_iff]
  exact ⟨fun r ↦ by fin_cases r <;> (norm_num; linarith),
    fun r ↦ by fin_cases r <;> (norm_num; linarith)⟩

/-- **Scenario 1 certificate** (`\bar{\delta} = [0, 0, 0, 0]`): certifies primal and dual
optimality, negative period-2 LMP `\pi_2 = -30 < 0`, social surplus `4400`, payments/revenues
`(2650, 2650, 0)`, and profits `(3650, 0, 750)`. -/
theorem sec42_scenario1_cert :
    IsRampedTemporalOptimal ![0, 0, 0, 0] sec42Primal1 ∧
    IsRampedTemporalDualOptimal ![0, 0, 0, 0] sec42Dual1 ∧ sec42Dual1.π 1 = -30 ∧
    rampedTemporalSurplus sec42Primal1 = 4400 ∧
    rampedLoadPayment sec42Dual1.π sec42Primal1 = 2650 ∧
    rampedSupplierRevenue sec42Dual1.π sec42Primal1 = 2650 ∧
    rampedVLRevenue sec42Dual1.π sec42Primal1 = 0 ∧
    rampedLoadsProfit sec42Dual1.π sec42Primal1 = 3650 ∧
    rampedVLProfit sec42Dual1.π sec42Primal1 = 0 ∧
    rampedSuppliersProfit sec42Dual1.π sec42Primal1 = 750 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![0, 0, 0, 0]) (x := sec42Primal1)
    (by norm_num [sec42Primal1]) (by norm_num [sec42Primal1]) (by norm_num [sec42Primal1])
    (by norm_num [sec42Primal1]) (by norm_num [sec42Primal1])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual1) (by norm_num [sec42Dual1])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal1, sec42Dual1])
  refine ⟨hopt.1, hopt.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal1, sec42Dual1]

/-- **Scenario 2 certificate** (`\bar{\delta} = [8, 0, 0, 0]`): certifies primal and dual
optimality, negative period-2 LMP `\pi_2 = -30 < 0`, social surplus `4856`, payments/revenues
`(3450, 2970, 480)`, and profits `(3650, 456, 750)`. -/
theorem sec42_scenario2_cert :
    IsRampedTemporalOptimal ![8, 0, 0, 0] sec42Primal2 ∧
    IsRampedTemporalDualOptimal ![8, 0, 0, 0] sec42Dual2 ∧ sec42Dual2.π 1 = -30 ∧
    rampedTemporalSurplus sec42Primal2 = 4856 ∧
    rampedLoadPayment sec42Dual2.π sec42Primal2 = 3450 ∧
    rampedSupplierRevenue sec42Dual2.π sec42Primal2 = 2970 ∧
    rampedVLRevenue sec42Dual2.π sec42Primal2 = 480 ∧
    rampedLoadsProfit sec42Dual2.π sec42Primal2 = 3650 ∧
    rampedVLProfit sec42Dual2.π sec42Primal2 = 456 ∧
    rampedSuppliersProfit sec42Dual2.π sec42Primal2 = 750 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![8, 0, 0, 0]) (x := sec42Primal2)
    (by norm_num [sec42Primal2]) (by norm_num [sec42Primal2]) (by norm_num [sec42Primal2])
    (by norm_num [sec42Primal2]) (by norm_num [sec42Primal2])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual2) (by norm_num [sec42Dual2])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal2, sec42Dual2])
  refine ⟨hopt.1, hopt.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal2, sec42Dual2]

/-- **Scenario 3 certificate** (`\bar{\delta} = [10, 0, 0, 0]`): certifies primal and dual
optimality, positive period-2 LMP `\pi_2 = 20 > 0`, social surplus `4970`, payments/revenues
`(4900, 4800, 100)`, and profits `(2400, 70, 2500)`. -/
theorem sec42_scenario3_cert :
    IsRampedTemporalOptimal ![10, 0, 0, 0] sec42Primal3 ∧
    IsRampedTemporalDualOptimal ![10, 0, 0, 0] sec42Dual3 ∧ sec42Dual3.π 1 = 20 ∧
    rampedTemporalSurplus sec42Primal3 = 4970 ∧
    rampedLoadPayment sec42Dual3.π sec42Primal3 = 4900 ∧
    rampedSupplierRevenue sec42Dual3.π sec42Primal3 = 4800 ∧
    rampedVLRevenue sec42Dual3.π sec42Primal3 = 100 ∧
    rampedLoadsProfit sec42Dual3.π sec42Primal3 = 2400 ∧
    rampedVLProfit sec42Dual3.π sec42Primal3 = 70 ∧
    rampedSuppliersProfit sec42Dual3.π sec42Primal3 = 2500 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![10, 0, 0, 0]) (x := sec42Primal3)
    (by norm_num [sec42Primal3]) (by norm_num [sec42Primal3]) (by norm_num [sec42Primal3])
    (by norm_num [sec42Primal3]) (by norm_num [sec42Primal3])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual3) (by norm_num [sec42Dual3])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal3, sec42Dual3])
  refine ⟨hopt.1, hopt.2, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal3, sec42Dual3]

/-- **Scenarios 4 and 5 certificate** (`\bar{\delta} = [21, 0, 0, 0]` and `[21, 20, 0, 0]`):
certifies that `(sec42Primal4, sec42Dual4)` is optimal for both capacities (unidirectional temporal
insensitivity since `\pi_1 = 23 < 40 = \pi_3`), with social surplus `5040`, payments/revenues
`(4710, 4650, 60)`, and profits `(2890, 0, 2150)`. -/
theorem sec42_scenarios4_and_5_cert :
    IsRampedTemporalOptimal ![21, 0, 0, 0] sec42Primal4 ∧
    IsRampedTemporalDualOptimal ![21, 0, 0, 0] sec42Dual4 ∧
    IsRampedTemporalOptimal ![21, 20, 0, 0] sec42Primal4 ∧
    IsRampedTemporalDualOptimal ![21, 20, 0, 0] sec42Dual4 ∧ sec42Dual4.π 0 < sec42Dual4.π 2 ∧
    rampedTemporalSurplus sec42Primal4 = 5040 ∧
    rampedLoadPayment sec42Dual4.π sec42Primal4 = 4710 ∧
    rampedSupplierRevenue sec42Dual4.π sec42Primal4 = 4650 ∧
    rampedVLRevenue sec42Dual4.π sec42Primal4 = 60 ∧
    rampedLoadsProfit sec42Dual4.π sec42Primal4 = 2890 ∧
    rampedVLProfit sec42Dual4.π sec42Primal4 = 0 ∧
    rampedSuppliersProfit sec42Dual4.π sec42Primal4 = 2150 := by
  have hx4 := isRampedTemporalFeasible_of_explicit (δbar := ![21, 0, 0, 0]) (x := sec42Primal4)
    (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4])
    (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4])
  have hx5 := isRampedTemporalFeasible_of_explicit (δbar := ![21, 20, 0, 0]) (x := sec42Primal4)
    (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4])
    (by norm_num [sec42Primal4]) (by norm_num [sec42Primal4])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual4) (by norm_num [sec42Dual4])
  have hopt4 := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx4 hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal4, sec42Dual4])
  have hopt5 := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx5 hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal4, sec42Dual4])
  refine ⟨hopt4.1, hopt4.2, hopt5.1, hopt5.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal4, sec42Dual4]

/-- **Scenario 6 certificate** (`\bar{\delta} = [11, 0, 11, 0]`): certifies primal and dual
optimality, price-gap convergence `\pi_1 - \pi_2 = 3 = \alpha^\delta_1` and
`\pi_1 - \pi_4 = 3 = \alpha^\delta_3`, social surplus `5090`, payments/revenues `(4910, 4850, 60)`,
and profits `(2690, 0, 2400)`. -/
theorem sec42_scenario6_cert :
    IsRampedTemporalOptimal ![11, 0, 11, 0] sec42Primal6 ∧
    IsRampedTemporalDualOptimal ![11, 0, 11, 0] sec42Dual6 ∧
    sec42Dual6.π 0 - sec42Dual6.π 1 = sec42Bidδ 0 ∧
    sec42Dual6.π 0 - sec42Dual6.π 3 = sec42Bidδ 2 ∧
    rampedTemporalSurplus sec42Primal6 = 5090 ∧
    rampedLoadPayment sec42Dual6.π sec42Primal6 = 4910 ∧
    rampedSupplierRevenue sec42Dual6.π sec42Primal6 = 4850 ∧
    rampedVLRevenue sec42Dual6.π sec42Primal6 = 60 ∧
    rampedLoadsProfit sec42Dual6.π sec42Primal6 = 2690 ∧
    rampedVLProfit sec42Dual6.π sec42Primal6 = 0 ∧
    rampedSuppliersProfit sec42Dual6.π sec42Primal6 = 2400 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![11, 0, 11, 0]) (x := sec42Primal6)
    (by norm_num [sec42Primal6]) (by norm_num [sec42Primal6]) (by norm_num [sec42Primal6])
    (by norm_num [sec42Primal6]) (by norm_num [sec42Primal6])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual6) (by norm_num [sec42Dual6])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal6, sec42Dual6])
  refine ⟨hopt.1, hopt.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal6, sec42Dual6]

/-- **Scenario 7 certificate** (`\bar{\delta} = [11, 0, 11, 10]`): certifies primal and dual
optimality, social surplus `5197`, payments/revenues `(5810, 5570, 240)`, and profits
`(1920, 177, 3100)`. -/
theorem sec42_scenario7_cert :
    IsRampedTemporalOptimal ![11, 0, 11, 10] sec42Primal7 ∧
    IsRampedTemporalDualOptimal ![11, 0, 11, 10] sec42Dual7 ∧
    rampedTemporalSurplus sec42Primal7 = 5197 ∧
    rampedLoadPayment sec42Dual7.π sec42Primal7 = 5810 ∧
    rampedSupplierRevenue sec42Dual7.π sec42Primal7 = 5570 ∧
    rampedVLRevenue sec42Dual7.π sec42Primal7 = 240 ∧
    rampedLoadsProfit sec42Dual7.π sec42Primal7 = 1920 ∧
    rampedVLProfit sec42Dual7.π sec42Primal7 = 177 ∧
    rampedSuppliersProfit sec42Dual7.π sec42Primal7 = 3100 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![11, 0, 11, 10]) (x := sec42Primal7)
    (by norm_num [sec42Primal7]) (by norm_num [sec42Primal7]) (by norm_num [sec42Primal7])
    (by norm_num [sec42Primal7]) (by norm_num [sec42Primal7])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual7) (by norm_num [sec42Dual7])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal7, sec42Dual7])
  refine ⟨hopt.1, hopt.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal7, sec42Dual7]

/-- **Scenario 8 certificate** (`\bar{\delta} = [11, 0, 11, 20]`): certifies primal and dual
optimality, price-gap convergence `\pi_3 - \pi_4 = 3 = \alpha^\delta_4` on link `(3, 4)`, social
surplus `5197`, payments/revenues `(6210, 6070, 140)`, and profits `(1520, 77, 3600)`. -/
theorem sec42_scenario8_cert :
    IsRampedTemporalOptimal ![11, 0, 11, 20] sec42Primal8 ∧
    IsRampedTemporalDualOptimal ![11, 0, 11, 20] sec42Dual8 ∧
    sec42Dual8.π 2 - sec42Dual8.π 3 = sec42Bidδ 3 ∧
    rampedTemporalSurplus sec42Primal8 = 5197 ∧
    rampedLoadPayment sec42Dual8.π sec42Primal8 = 6210 ∧
    rampedSupplierRevenue sec42Dual8.π sec42Primal8 = 6070 ∧
    rampedVLRevenue sec42Dual8.π sec42Primal8 = 140 ∧
    rampedLoadsProfit sec42Dual8.π sec42Primal8 = 1520 ∧
    rampedVLProfit sec42Dual8.π sec42Primal8 = 77 ∧
    rampedSuppliersProfit sec42Dual8.π sec42Primal8 = 3600 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![11, 0, 11, 20]) (x := sec42Primal8)
    (by norm_num [sec42Primal8]) (by norm_num [sec42Primal8]) (by norm_num [sec42Primal8])
    (by norm_num [sec42Primal8]) (by norm_num [sec42Primal8])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual8) (by norm_num [sec42Dual8])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal8, sec42Dual8])
  refine ⟨hopt.1, hopt.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal8, sec42Dual8]

/-- **Scenario 9 certificate** (`\bar{\delta} = [21, 0, 11, 20]`): certifies primal and dual
optimality, price-gap convergence `\pi_1 - \pi_2 = 3 = \alpha^\delta_1` and
`\pi_3 - \pi_4 = 3 = \alpha^\delta_4`, social surplus `5260`, payments/revenues `(5990, 5900, 90)`,
and profits `(2010, 0, 3250)`. -/
theorem sec42_scenario9_cert :
    IsRampedTemporalOptimal ![21, 0, 11, 20] sec42Primal9 ∧
    IsRampedTemporalDualOptimal ![21, 0, 11, 20] sec42Dual9 ∧
    sec42Dual9.π 0 - sec42Dual9.π 1 = sec42Bidδ 0 ∧
    sec42Dual9.π 2 - sec42Dual9.π 3 = sec42Bidδ 3 ∧
    rampedTemporalSurplus sec42Primal9 = 5260 ∧
    rampedLoadPayment sec42Dual9.π sec42Primal9 = 5990 ∧
    rampedSupplierRevenue sec42Dual9.π sec42Primal9 = 5900 ∧
    rampedVLRevenue sec42Dual9.π sec42Primal9 = 90 ∧
    rampedLoadsProfit sec42Dual9.π sec42Primal9 = 2010 ∧
    rampedVLProfit sec42Dual9.π sec42Primal9 = 0 ∧
    rampedSuppliersProfit sec42Dual9.π sec42Primal9 = 3250 := by
  have hx := isRampedTemporalFeasible_of_explicit (δbar := ![21, 0, 11, 20]) (x := sec42Primal9)
    (by norm_num [sec42Primal9]) (by norm_num [sec42Primal9]) (by norm_num [sec42Primal9])
    (by norm_num [sec42Primal9]) (by norm_num [sec42Primal9])
  have hy := isRampedTemporalDualFeasible_of_explicit (y := sec42Dual9) (by norm_num [sec42Dual9])
  have hopt := isRampedTemporalOptimal_and_dualOptimal_of_zero_gap hx hy (by
    norm_num [rampedTemporalDualObj_def, rampedTemporalObj_def, rampedSupplierEffPrice_def,
      Fin.sum_univ_four, Fin.sum_univ_three, sec42BidD, sec42CapD, sec42BidP, sec42CapP,
      sec42Bidδ, sec42Snd, sec42Recv, sec42RampLimit, sec42Primal9, sec42Dual9])
  refine ⟨hopt.1, hopt.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [rampedTemporalSurplus_def, rampedTemporalObj_def, rampedLoadPayment_def,
      rampedSupplierRevenue_def, rampedVLRevenue_def, rampedLoadsProfit_def, rampedVLProfit_def,
      rampedSuppliersProfit_def, Fin.sum_univ_four, sec42BidP, sec42BidD, sec42Bidδ, sec42Snd,
      sec42Recv, sec42Primal9, sec42Dual9]

end Papers.arxiv_2105_11416
