module

/- Source paper attribution (adapted work):
   Adapted from: Meysam Mahjoob, Seyed Sajjad Fazeli, Soodabeh Milanlouei, and Leyla Sadat
   Tavassoli, "A Modified Adaptive Genetic Algorithm for Multi-product Multi-period Inventory
   Routing Problem", arXiv:2104.09031 (v2), https://arxiv.org/abs/2104.09031.
   Copyright (c) 2021 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Multi-Product Multi-Period Inventory Routing Problem Definitions (`arXiv:2104.09031v2`)

Core domain carriers, objective components, mixed-integer and linear-programming constraint
predicates, genetic-algorithm schedule and rate representations, benchmark parameters, and the
concrete four-customer two-product four-period two-vehicle distribution network for the
Multi-product Multi-period Inventory Routing Problem (MMIRP) of Mahjoob, Fazeli, Milanlouei, and
Tavassoli (`arXiv:2104.09031v2`).

Nodes of the extended distribution network $\bar{I} = I \cup \{w_0\}$ are represented canonically
by `Option I`, where `none` denotes the supplier $w_0$ and `some i` denotes customer $i \in I$.

## Main declarations (`namespace Papers.arxiv_2104_09031`)

- **Euclidean travel cost**:
  `euclideanTravelCost`, `euclideanTravelCost_def`, `euclideanTravelCost_apply`,
  `euclideanTravelCost_self`, `euclideanTravelCost_comm`, `euclideanTravelCost_nonneg`,
  `euclideanTravelCost_triangle`, `euclideanTravelCost_pos_of_injective`.
- **MMIRP problem instance and decision variables**:
  `MMIRPInstance`, `MMIRPInstance.IsWellPosed`, `MMIRPInstance.isWellPosed_def`,
  `MMIRPInstance.isWellPosed_iff`, `MMIRPSolution`.
- **Objective components and total cost**:
  `fixedFleetCost`, `transportationCost`, `inventoryHoldingCost`, `mmirpObjective`,
  `mmirpObjective_nonneg`.
- **Commodity delivery and MILP/LP constraints**:
  `netVehicleDelivery`, `netNodeDelivery`, `IsOutDegreeBounded`, `IsNonSplitRouted`,
  `IsRouteFlowConserved`, `IsVehicleCapacityBounded`, `IsAllNodeFlowNonneg`,
  `IsCustomerFlowNonneg`, `IsInventoryBalanced`, `IsStorageCapacityBounded`,
  `IsBinaryRoute`, `IsUnitIntervalRoute`, `IsNonnegLoadInventory`, `IsFeasibleMILP`,
  `IsNonSplitFeasibleMILP`, `IsLiteralFeasibleMILP`, `IsLPFeasible`.
- **Genetic algorithm chromosomes, adaptive rates, and benchmark configurations**:
  `Chromosome`, `IsFirstPeriodServed`, `AGORates`, `BenchmarkConfig`.
- **Concrete four-customer network and benchmark witnesses**:
  `explanatoryExampleCoords`, `explanatoryExampleDemand`, `explanatoryExampleInst`,
  `injective_explanatoryExampleCoords`, `isWellPosed_explanatoryExampleInst`,
  `travelCost_explanatoryExampleInst_pos`, `defaultAGORates`,
  `twoProductMinBenchmarkConfig`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`):

- Section 2.1–2.2 (``): `Option I` network representation of $\bar{I} = I \cup
  \{w_0\}`, `euclideanTravelCost`, `MMIRPInstance`, `MMIRPInstance.IsWellPosed`, `MMIRPSolution`.
- Section 2.3 (``, ``): `fixedFleetCost`, `transportationCost`,
  `inventoryHoldingCost`, `mmirpObjective`, `mmirpObjective_nonneg`.
- Section 2.3 (``–``): `netVehicleDelivery`, `netNodeDelivery`,
  `IsOutDegreeBounded` (``), `IsNonSplitRouted`, `IsRouteFlowConserved`
  (``), `IsVehicleCapacityBounded` (``), `IsAllNodeFlowNonneg` and
  `IsCustomerFlowNonneg` (``), `IsInventoryBalanced` (``),
  `IsStorageCapacityBounded` (``), `IsBinaryRoute` and `IsUnitIntervalRoute`
  (``), `IsNonnegLoadInventory` (``), `IsFeasibleMILP`,
  `IsNonSplitFeasibleMILP`, `IsLiteralFeasibleMILP`, `IsLPFeasible`.
- Section 3.1 (``, ``, ``): `Chromosome`,
  `IsFirstPeriodServed`, `AGORates`, `explanatoryExampleCoords`, `explanatoryExampleDemand`,
  `explanatoryExampleInst`, `defaultAGORates`.
- Section 4 (``, ``): `BenchmarkConfig`,
  `twoProductMinBenchmarkConfig`.

## Formalization Notes

Statement discrepancies and formalization notes for `arXiv:2104.09031v2` Section 2.3
(``):

1. **Per-vehicle out-degree versus fleet-wide single-visit routing (``)**:
   Constraint `` writes $\sum_{j \in \bar{I}} x_{i, j, t}^v \le 1$ per vehicle $v$,
   whereas the accompanying prose and Section 3.1.2 specify non-split customer visits across the
   fleet. Both predicates are formalized explicitly (`IsOutDegreeBounded` and `IsNonSplitRouted`,
   combined in `IsNonSplitFeasibleMILP`).
2. **Supplier versus customer index domain in ``**:
   Constraint `` quantifies $\sum_{j \in \bar{I}} \alpha^p y_{j, i, t}^{v, p} -
   \sum_{k \in \bar{I}} \alpha^p y_{i, k, t}^{v, p} \ge 0$ over $i \in \bar{I}$, which includes the
   supplier $w_0$ where departing positive load yields negative net inflow. Both the literal
   $\bar{I}$-quantified form (`IsAllNodeFlowNonneg`, `IsLiteralFeasibleMILP`) and the customer
   domain restriction to $i \in I$ (`IsCustomerFlowNonneg`, `IsFeasibleMILP`) are provided.
3. **Customer index domain in `` and ``**:
   Customer demand $d_{i, t}^p$ and on-hand inventory $r_{i, t}^p$ are defined in Section 2.2 on
   customers $i \in I$, so `IsInventoryBalanced` and the inventory nonnegativity clause of
   `IsNonnegLoadInventory` quantify over $i \in I$ with explicit initial boundary $r_{i, 0}^p$.
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Network nodes and Euclidean travel cost -/

section EuclideanTravelCost

/-- Euclidean planar travel cost between nodes `u` and `w` in the extended network `Option I`
under planar node coordinates `coord : Option I → EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def euclideanTravelCost {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u w : Option I) : ℝ :=
  dist (coord u) (coord w)

lemma euclideanTravelCost_def {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u w : Option I) :
    euclideanTravelCost coord u w = dist (coord u) (coord w) := rfl

@[simp, grind =]
lemma euclideanTravelCost_apply {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u w : Option I) :
    euclideanTravelCost coord u w = dist (coord u) (coord w) := rfl

/-- The Euclidean travel cost from any node to itself is zero. -/
lemma euclideanTravelCost_self {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u : Option I) :
    euclideanTravelCost coord u u = 0 :=
  dist_self (coord u)

/-- Euclidean travel cost is symmetric in its origin and destination nodes. -/
lemma euclideanTravelCost_comm {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u w : Option I) :
    euclideanTravelCost coord u w = euclideanTravelCost coord w u :=
  dist_comm (coord u) (coord w)

/-- Euclidean travel cost is nonnegative for every pair of nodes. -/
lemma euclideanTravelCost_nonneg {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u w : Option I) :
    0 ≤ euclideanTravelCost coord u w :=
  dist_nonneg

/-- Euclidean travel cost satisfies the triangle inequality across any intermediate node `v`. -/
lemma euclideanTravelCost_triangle {I : Type*}
    (coord : Option I → EuclideanSpace ℝ (Fin 2)) (u v w : Option I) :
    euclideanTravelCost coord u w ≤
      euclideanTravelCost coord u v + euclideanTravelCost coord v w :=
  dist_triangle (coord u) (coord v) (coord w)

/-- Under injective node coordinates, distinct network nodes have strictly positive Euclidean
travel cost. -/
lemma euclideanTravelCost_pos_of_injective {I : Type*}
    {coord : Option I → EuclideanSpace ℝ (Fin 2)} (hinj : Function.Injective coord)
    {u w : Option I} (h : u ≠ w) :
    0 < euclideanTravelCost coord u w :=
  dist_pos.mpr (hinj.ne h)

end EuclideanTravelCost

/-! ### MMIRP problem instance and decision variables -/

/-- Problem parameters of a Multi-product Multi-period Inventory Routing Problem (MMIRP) with
customer type `I`, product type `P`, heterogeneous vehicle type `V`, and finite planning horizon
`H : ℕ`. Network nodes are indexed by `Option I`, with `none` representing the supplier $w_0$ and
`some i` representing customer $i \in I$. -/
@[ext]
structure MMIRPInstance (I P V : Type*) (H : ℕ) where
  /-- Edge travel cost $c_{u, w}$ between network nodes $u, w \in \bar{I}$. -/
  travelCost : Option I → Option I → ℝ
  /-- Loading capacity $q^v$ of vehicle $v \in V$. -/
  vehicleCap : V → ℝ
  /-- Fixed dispatch cost $f_t^v$ of vehicle $v \in V$ in period $t \in T$. -/
  fixedCost : Fin H → V → ℝ
  /-- Storage capacity $s_i$ of customer $i \in I$. -/
  storageCap : I → ℝ
  /-- Unit weight $\alpha^p$ associated with product $p \in P$. -/
  prodWeight : P → ℝ
  /-- Deterministic demand $d_{i, t}^p$ of customer $i \in I$ in period $t \in T$ for product
  $p \in P$. -/
  demand : I → Fin H → P → ℝ
  /-- Per-unit per-period inventory holding cost $h_i^p$ at customer $i \in I$ for product
  $p \in P$. -/
  holdingCost : I → P → ℝ
  /-- Initial on-hand inventory $r_{i, 0}^p$ at customer $i \in I$ for product $p \in P$ prior to
  period `0`. -/
  initInventory : I → P → ℝ

namespace MMIRPInstance

variable {I P V : Type*} {H : ℕ}

/-- Well-posedness conditions on an `MMIRPInstance`: strictly positive product weights together
with nonnegative vehicle capacities, fixed dispatch costs, travel costs, customer storage
capacities, demands, holding costs, and initial inventories. -/
def IsWellPosed (inst : MMIRPInstance I P V H) : Prop :=
  (∀ p, 0 < inst.prodWeight p) ∧ (∀ v, 0 ≤ inst.vehicleCap v) ∧
    (∀ t v, 0 ≤ inst.fixedCost t v) ∧ (∀ u w, 0 ≤ inst.travelCost u w) ∧
    (∀ i, 0 ≤ inst.storageCap i) ∧ (∀ i t p, 0 ≤ inst.demand i t p) ∧
    (∀ i p, 0 ≤ inst.holdingCost i p) ∧ (∀ i p, 0 ≤ inst.initInventory i p)

lemma isWellPosed_def (inst : MMIRPInstance I P V H) :
    inst.IsWellPosed =
      ((∀ p, 0 < inst.prodWeight p) ∧ (∀ v, 0 ≤ inst.vehicleCap v) ∧
        (∀ t v, 0 ≤ inst.fixedCost t v) ∧ (∀ u w, 0 ≤ inst.travelCost u w) ∧
        (∀ i, 0 ≤ inst.storageCap i) ∧ (∀ i t p, 0 ≤ inst.demand i t p) ∧
        (∀ i p, 0 ≤ inst.holdingCost i p) ∧ (∀ i p, 0 ≤ inst.initInventory i p)) := rfl

@[simp, grind =]
lemma isWellPosed_iff (inst : MMIRPInstance I P V H) :
    inst.IsWellPosed ↔
      (∀ p, 0 < inst.prodWeight p) ∧ (∀ v, 0 ≤ inst.vehicleCap v) ∧
        (∀ t v, 0 ≤ inst.fixedCost t v) ∧ (∀ u w, 0 ≤ inst.travelCost u w) ∧
        (∀ i, 0 ≤ inst.storageCap i) ∧ (∀ i t p, 0 ≤ inst.demand i t p) ∧
        (∀ i p, 0 ≤ inst.holdingCost i p) ∧ (∀ i p, 0 ≤ inst.initInventory i p) := Iff.rfl

/-- Every product has strictly positive weight in a well-posed MMIRP instance. -/
lemma IsWellPosed.prodWeight_pos {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed) (p : P) :
    0 < inst.prodWeight p := h.1 p

/-- Every product has nonnegative weight in a well-posed MMIRP instance. -/
lemma IsWellPosed.prodWeight_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed) (p : P) :
    0 ≤ inst.prodWeight p := (h.prodWeight_pos p).le

/-- Every vehicle capacity is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.vehicleCap_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed) (v : V) :
    0 ≤ inst.vehicleCap v := h.2.1 v

/-- Every fixed vehicle dispatch cost is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.fixedCost_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed)
    (t : Fin H) (v : V) : 0 ≤ inst.fixedCost t v := h.2.2.1 t v

/-- Every edge travel cost is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.travelCost_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed)
    (u w : Option I) : 0 ≤ inst.travelCost u w := h.2.2.2.1 u w

/-- Every customer storage capacity is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.storageCap_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed) (i : I) :
    0 ≤ inst.storageCap i := h.2.2.2.2.1 i

/-- Every customer demand entry is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.demand_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed)
    (i : I) (t : Fin H) (p : P) : 0 ≤ inst.demand i t p := h.2.2.2.2.2.1 i t p

/-- Every unit inventory holding cost is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.holdingCost_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed)
    (i : I) (p : P) : 0 ≤ inst.holdingCost i p := h.2.2.2.2.2.2.1 i p

/-- Every initial customer inventory entry is nonnegative in a well-posed MMIRP instance. -/
lemma IsWellPosed.initInventory_nonneg {inst : MMIRPInstance I P V H} (h : inst.IsWellPosed)
    (i : I) (p : P) : 0 ≤ inst.initInventory i p := h.2.2.2.2.2.2.2 i p

end MMIRPInstance

/-- Decision variables of a Multi-product Multi-period Inventory Routing Problem (MMIRP): vehicle
route traversal indicators `route`, edge product loads `load`, and customer inventory trajectories
`inventory` over `Fin (H + 1)` (with `0` indexing initial inventory and `t.succ` indexing
end-of-period-`t` inventory). -/
@[ext]
structure MMIRPSolution (I P V : Type*) (H : ℕ) where
  /-- Edge traversal variable $x_{u, w, t}^v$ for vehicle $v \in V$ in period $t \in T$ on edge
  $(u, w) \in \bar{I} \times \bar{I}$. -/
  route : V → Fin H → Option I → Option I → ℝ
  /-- Commodity load variable $y_{u, w, t}^{v, p}$ of product $p \in P$ carried by vehicle $v \in
  V$ in period $t \in T$ on edge $(u, w) \in \bar{I} \times \bar{I}$. -/
  load : V → Fin H → P → Option I → Option I → ℝ
  /-- On-hand inventory variable $r_{i, t}^p$ at customer $i \in I$ for product $p \in P$, where
  `0` represents initial inventory before period `0` and `t.succ` represents end-of-period-`t`
  inventory. -/
  inventory : I → Fin (H + 1) → P → ℝ

/-! ### Objective components and total MMIRP cost -/

section Objective

variable {I P V : Type*} {H : ℕ}

/-- Total fixed fleet dispatch cost $\sum_{t \in T} \sum_{i \in I} \sum_{v \in V} f_t^v
x_{w_0, i, t}^v$ incurred by vehicles departing the supplier `none` to customers `some i`. -/
def fixedFleetCost [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : ℝ :=
  ∑ t : Fin H, ∑ i : I, ∑ v : V, inst.fixedCost t v * sol.route v t none (some i)

/-- Total network transportation cost $\sum_{t \in T} \sum_{u \in \bar{I}} \sum_{w \in \bar{I}}
\sum_{v \in V} c_{u, w} x_{u, w, t}^v$ across all edges of $\bar{I}$. -/
def transportationCost [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : ℝ :=
  ∑ t : Fin H, ∑ u : Option I, ∑ w : Option I, ∑ v : V, inst.travelCost u w * sol.route v t u w

/-- Total customer inventory holding cost $\sum_{t \in T} \sum_{i \in I} \sum_{p \in P} h_i^p
r_{i, t}^p$ summed over end-of-period inventories `sol.inventory i t.succ p`. -/
def inventoryHoldingCost [Fintype I] [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : ℝ :=
  ∑ t : Fin H, ∑ i : I, ∑ p : P, inst.holdingCost i p * sol.inventory i t.succ p

/-- Total MMIRP objective value combining fixed fleet dispatch cost, edge transportation cost, and
customer inventory holding cost. -/
def mmirpObjective [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : ℝ :=
  fixedFleetCost inst sol + transportationCost inst sol + inventoryHoldingCost inst sol

lemma fixedFleetCost_def [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    fixedFleetCost inst sol =
      ∑ t : Fin H, ∑ i : I, ∑ v : V, inst.fixedCost t v * sol.route v t none (some i) := rfl

@[simp, grind =]
lemma fixedFleetCost_apply [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    fixedFleetCost inst sol =
      ∑ t : Fin H, ∑ i : I, ∑ v : V, inst.fixedCost t v * sol.route v t none (some i) := rfl

lemma transportationCost_def [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    transportationCost inst sol =
      ∑ t : Fin H, ∑ u : Option I, ∑ w : Option I, ∑ v : V,
        inst.travelCost u w * sol.route v t u w := rfl

@[simp, grind =]
lemma transportationCost_apply [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    transportationCost inst sol =
      ∑ t : Fin H, ∑ u : Option I, ∑ w : Option I, ∑ v : V,
        inst.travelCost u w * sol.route v t u w := rfl

lemma inventoryHoldingCost_def [Fintype I] [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    inventoryHoldingCost inst sol =
      ∑ t : Fin H, ∑ i : I, ∑ p : P, inst.holdingCost i p * sol.inventory i t.succ p := rfl

@[simp, grind =]
lemma inventoryHoldingCost_apply [Fintype I] [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    inventoryHoldingCost inst sol =
      ∑ t : Fin H, ∑ i : I, ∑ p : P, inst.holdingCost i p * sol.inventory i t.succ p := rfl

lemma mmirpObjective_def [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    mmirpObjective inst sol =
      fixedFleetCost inst sol + transportationCost inst sol + inventoryHoldingCost inst sol := rfl

@[simp, grind =]
lemma mmirpObjective_apply [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    mmirpObjective inst sol =
      fixedFleetCost inst sol + transportationCost inst sol + inventoryHoldingCost inst sol := rfl

/-- Fixed fleet cost is nonnegative whenever the instance is well-posed and route variables are
nonnegative. -/
lemma fixedFleetCost_nonneg [Fintype I] [Fintype V] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (hinst : inst.IsWellPosed)
    (hroute : ∀ v t u w, 0 ≤ sol.route v t u w) :
    0 ≤ fixedFleetCost inst sol :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun v _ ↦
    mul_nonneg (hinst.fixedCost_nonneg t v) (hroute v t none (some i))

/-- Transportation cost is nonnegative whenever the instance is well-posed and route variables are
nonnegative. -/
lemma transportationCost_nonneg [Fintype I] [Fintype V] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (hinst : inst.IsWellPosed)
    (hroute : ∀ v t u w, 0 ≤ sol.route v t u w) :
    0 ≤ transportationCost inst sol :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun w _ ↦
    Finset.sum_nonneg fun v _ ↦ mul_nonneg (hinst.travelCost_nonneg u w) (hroute v t u w)

/-- Inventory holding cost is nonnegative whenever the instance is well-posed and end-of-period
customer inventories are nonnegative. -/
lemma inventoryHoldingCost_nonneg [Fintype I] [Fintype P] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (hinst : inst.IsWellPosed)
    (hinv : ∀ i (t : Fin H) p, 0 ≤ sol.inventory i t.succ p) :
    0 ≤ inventoryHoldingCost inst sol :=
  Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun p _ ↦
    mul_nonneg (hinst.holdingCost_nonneg i p) (hinv i t p)

/-- The total MMIRP objective is nonnegative for any well-posed instance whenever route variables
and end-of-period customer inventories are nonnegative. -/
theorem mmirpObjective_nonneg [Fintype I] [Fintype P] [Fintype V] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (hinst : inst.IsWellPosed)
    (hroute : ∀ v t u w, 0 ≤ sol.route v t u w)
    (hinv : ∀ i (t : Fin H) p, 0 ≤ sol.inventory i t.succ p) :
    0 ≤ mmirpObjective inst sol :=
  add_nonneg
    (add_nonneg (fixedFleetCost_nonneg hinst hroute) (transportationCost_nonneg hinst hroute))
    (inventoryHoldingCost_nonneg hinst hinv)

end Objective

/-! ### Net node commodity delivery and MILP/LP constraint predicates -/

section Constraints

variable {I P V : Type*} {H : ℕ}

/-- Net quantity of product `p` delivered to node `u` by vehicle `v` in period `t`, defined as
total inflow minus total outflow $\sum_{j \in \bar{I}} y_{j, u, t}^{v, p} - \sum_{k \in \bar{I}}
y_{u, k, t}^{v, p}$. -/
def netVehicleDelivery [Fintype I] (sol : MMIRPSolution I P V H) (v : V) (t : Fin H) (p : P)
    (u : Option I) : ℝ :=
  (∑ j : Option I, sol.load v t p j u) - ∑ k : Option I, sol.load v t p u k

lemma netVehicleDelivery_def [Fintype I] (sol : MMIRPSolution I P V H) (v : V) (t : Fin H) (p : P)
    (u : Option I) :
    netVehicleDelivery sol v t p u =
      (∑ j : Option I, sol.load v t p j u) - ∑ k : Option I, sol.load v t p u k := rfl

@[simp, grind =] lemma netVehicleDelivery_apply [Fintype I] (sol : MMIRPSolution I P V H)
    (v : V) (t : Fin H) (p : P) (u : Option I) :
    netVehicleDelivery sol v t p u =
      (∑ j : Option I, sol.load v t p j u) - ∑ k : Option I, sol.load v t p u k := rfl

/-- Fleet-wide net quantity of product `p` delivered to node `u` in period `t`, summed across all
vehicles $v \in V$. -/
def netNodeDelivery [Fintype I] [Fintype V] (sol : MMIRPSolution I P V H) (t : Fin H) (p : P)
    (u : Option I) : ℝ :=
  ∑ v : V, netVehicleDelivery sol v t p u

lemma netNodeDelivery_def [Fintype I] [Fintype V] (sol : MMIRPSolution I P V H) (t : Fin H)
    (p : P) (u : Option I) :
    netNodeDelivery sol t p u = ∑ v : V, netVehicleDelivery sol v t p u := rfl

@[simp, grind =] lemma netNodeDelivery_apply [Fintype I] [Fintype V]
    (sol : MMIRPSolution I P V H) (t : Fin H) (p : P) (u : Option I) :
    netNodeDelivery sol t p u = ∑ v : V, netVehicleDelivery sol v t p u := rfl

/-- Per-vehicle out-degree bound $\sum_{w \in \bar{I}} x_{u, w, t}^v \le 1$ at every node
$u \in \bar{I}$, period $t \in T$, and vehicle $v \in V$. -/
def IsOutDegreeBounded [Fintype I] (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∑ w : Option I, sol.route v t u w ≤ 1

lemma isOutDegreeBounded_def [Fintype I] (sol : MMIRPSolution I P V H) :
    IsOutDegreeBounded sol =
      (∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∑ w : Option I, sol.route v t u w ≤ 1) := rfl

@[simp, grind =] lemma isOutDegreeBounded_iff [Fintype I] (sol : MMIRPSolution I P V H) :
    IsOutDegreeBounded sol ↔
      ∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∑ w : Option I, sol.route v t u w ≤ 1 := Iff.rfl

/-- Fleet-wide non-split customer visit constraint $\sum_{v \in V} \sum_{w \in \bar{I}}
x_{i, w, t}^v \le 1$ ensuring each customer $i \in I$ is visited at most once per period $t \in T$
across the entire fleet. -/
def IsNonSplitRouted [Fintype I] [Fintype V] (sol : MMIRPSolution I P V H) : Prop :=
  ∀ i : I, ∀ t : Fin H, ∑ v : V, ∑ w : Option I, sol.route v t (some i) w ≤ 1

lemma isNonSplitRouted_def [Fintype I] [Fintype V] (sol : MMIRPSolution I P V H) :
    IsNonSplitRouted sol =
      (∀ i : I, ∀ t : Fin H, ∑ v : V, ∑ w : Option I, sol.route v t (some i) w ≤ 1) := rfl

@[simp, grind =] lemma isNonSplitRouted_iff [Fintype I] [Fintype V]
    (sol : MMIRPSolution I P V H) :
    IsNonSplitRouted sol ↔
      ∀ i : I, ∀ t : Fin H, ∑ v : V, ∑ w : Option I, sol.route v t (some i) w ≤ 1 := Iff.rfl

/-- Per-vehicle route flow conservation $\sum_{w \in \bar{I}} x_{u, w, t}^v -
\sum_{k \in \bar{I}} x_{k, u, t}^v = 0$ at every node $u \in \bar{I}$, period $t \in T$, and
vehicle $v \in V$. -/
def IsRouteFlowConserved [Fintype I] (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u : Option I, ∀ t : Fin H, ∀ v : V,
    (∑ w : Option I, sol.route v t u w) - ∑ k : Option I, sol.route v t k u = 0

lemma isRouteFlowConserved_def [Fintype I] (sol : MMIRPSolution I P V H) :
    IsRouteFlowConserved sol =
      (∀ u : Option I, ∀ t : Fin H, ∀ v : V,
        (∑ w : Option I, sol.route v t u w) - ∑ k : Option I, sol.route v t k u = 0) := rfl

@[simp, grind =] lemma isRouteFlowConserved_iff [Fintype I] (sol : MMIRPSolution I P V H) :
    IsRouteFlowConserved sol ↔
      ∀ u : Option I, ∀ t : Fin H, ∀ v : V,
        (∑ w : Option I, sol.route v t u w) - ∑ k : Option I, sol.route v t k u = 0 := Iff.rfl

/-- Vehicle loading capacity coupling $\sum_{p \in P} \alpha^p y_{u, w, t}^{v, p} \le q^v
x_{u, w, t}^v$ on every edge $(u, w) \in \bar{I} \times \bar{I}$, period $t \in T$, and vehicle
$v \in V$. -/
def IsVehicleCapacityBounded [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
    ∑ p : P, inst.prodWeight p * sol.load v t p u w ≤ inst.vehicleCap v * sol.route v t u w

lemma isVehicleCapacityBounded_def [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsVehicleCapacityBounded inst sol =
      (∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        ∑ p : P, inst.prodWeight p * sol.load v t p u w ≤
          inst.vehicleCap v * sol.route v t u w) := rfl

@[simp, grind =]
lemma isVehicleCapacityBounded_iff [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsVehicleCapacityBounded inst sol ↔
      ∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        ∑ p : P, inst.prodWeight p * sol.load v t p u w ≤
          inst.vehicleCap v * sol.route v t u w := Iff.rfl

/-- Weighted commodity net-inflow nonnegativity $\sum_{j \in \bar{I}} \alpha^p y_{j, u, t}^{v, p}
- \sum_{k \in \bar{I}} \alpha^p y_{u, k, t}^{v, p} \ge 0$ quantified over all extended-network
nodes $u \in \bar{I}$ (including the supplier `none`). -/
def IsAllNodeFlowNonneg [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
    0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j u) -
      ∑ k : Option I, inst.prodWeight p * sol.load v t p u k

lemma isAllNodeFlowNonneg_def [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsAllNodeFlowNonneg inst sol =
      (∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
        0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j u) -
          ∑ k : Option I, inst.prodWeight p * sol.load v t p u k) := rfl

@[simp, grind =]
lemma isAllNodeFlowNonneg_iff [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsAllNodeFlowNonneg inst sol ↔
      ∀ u : Option I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
        0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j u) -
          ∑ k : Option I, inst.prodWeight p * sol.load v t p u k := Iff.rfl

/-- Weighted commodity net-inflow nonnegativity $\sum_{j \in \bar{I}} \alpha^p y_{j, i, t}^{v, p}
- \sum_{k \in \bar{I}} \alpha^p y_{i, k, t}^{v, p} \ge 0$ at every customer node $i \in I$, period
$t \in T$, vehicle $v \in V$, and product $p \in P$. -/
def IsCustomerFlowNonneg [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  ∀ i : I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
    0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j (some i)) -
      ∑ k : Option I, inst.prodWeight p * sol.load v t p (some i) k

lemma isCustomerFlowNonneg_def [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsCustomerFlowNonneg inst sol =
      (∀ i : I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
        0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j (some i)) -
          ∑ k : Option I, inst.prodWeight p * sol.load v t p (some i) k) := rfl

@[simp, grind =]
lemma isCustomerFlowNonneg_iff [Fintype I] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsCustomerFlowNonneg inst sol ↔
      ∀ i : I, ∀ t : Fin H, ∀ v : V, ∀ p : P,
        0 ≤ (∑ j : Option I, inst.prodWeight p * sol.load v t p j (some i)) -
          ∑ k : Option I, inst.prodWeight p * sol.load v t p (some i) k := Iff.rfl

/-- All-node weighted flow nonnegativity implies customer-node weighted flow nonnegativity. -/
lemma IsAllNodeFlowNonneg.isCustomerFlowNonneg [Fintype I] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (h : IsAllNodeFlowNonneg inst sol) :
    IsCustomerFlowNonneg inst sol :=
  fun i t v p ↦ h (some i) t v p

/-- Customer inventory balance across the planning horizon: initial inventory matches
`inst.initInventory` at time `0`, and $r_{i, t - 1}^p - r_{i, t}^p +
\sum_{v \in V} (\sum_{j \in \bar{I}} y_{j, i, t}^{v, p} - \sum_{k \in \bar{I}} y_{i, k, t}^{v, p})
= d_{i, t}^p$ holds for every customer $i \in I$, period $t \in T$, and product $p \in P$. -/
def IsInventoryBalanced [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  (∀ i : I, ∀ p : P, sol.inventory i 0 p = inst.initInventory i p) ∧
    ∀ i : I, ∀ t : Fin H, ∀ p : P,
      sol.inventory i t.castSucc p - sol.inventory i t.succ p +
        netNodeDelivery sol t p (some i) = inst.demand i t p

lemma isInventoryBalanced_def [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsInventoryBalanced inst sol =
      ((∀ i : I, ∀ p : P, sol.inventory i 0 p = inst.initInventory i p) ∧
        ∀ i : I, ∀ t : Fin H, ∀ p : P,
          sol.inventory i t.castSucc p - sol.inventory i t.succ p +
            netNodeDelivery sol t p (some i) = inst.demand i t p) := rfl

@[simp, grind =]
lemma isInventoryBalanced_iff [Fintype I] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsInventoryBalanced inst sol ↔
      (∀ i : I, ∀ p : P, sol.inventory i 0 p = inst.initInventory i p) ∧
        ∀ i : I, ∀ t : Fin H, ∀ p : P,
          sol.inventory i t.castSucc p - sol.inventory i t.succ p +
            netNodeDelivery sol t p (some i) = inst.demand i t p := Iff.rfl

/-- Initial inventory boundary equality from `IsInventoryBalanced`. -/
lemma IsInventoryBalanced.init [Fintype I] [Fintype V] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (h : IsInventoryBalanced inst sol) (i : I) (p : P) :
    sol.inventory i 0 p = inst.initInventory i p := h.1 i p

/-- Period-`t` customer inventory conservation equality from `IsInventoryBalanced`. -/
lemma IsInventoryBalanced.balance [Fintype I] [Fintype V] {inst : MMIRPInstance I P V H}
    {sol : MMIRPSolution I P V H} (h : IsInventoryBalanced inst sol) (i : I) (t : Fin H) (p : P) :
    sol.inventory i t.castSucc p - sol.inventory i t.succ p +
      netNodeDelivery sol t p (some i) = inst.demand i t p := h.2 i t p

/-- Customer storage capacity bound $\sum_{p \in P} \alpha^p r_{i, t}^p \le s_i$ for every
customer $i \in I$ and end of period $t \in T$. -/
def IsStorageCapacityBounded [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  ∀ i : I, ∀ t : Fin H,
    ∑ p : P, inst.prodWeight p * sol.inventory i t.succ p ≤ inst.storageCap i

lemma isStorageCapacityBounded_def [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsStorageCapacityBounded inst sol =
      (∀ i : I, ∀ t : Fin H,
        ∑ p : P, inst.prodWeight p * sol.inventory i t.succ p ≤ inst.storageCap i) := rfl

@[simp, grind =] lemma isStorageCapacityBounded_iff [Fintype P] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsStorageCapacityBounded inst sol ↔
      ∀ i : I, ∀ t : Fin H,
        ∑ p : P, inst.prodWeight p * sol.inventory i t.succ p ≤ inst.storageCap i := Iff.rfl

/-- Integrality constraint $x_{u, w, t}^v \in \{0, 1\}$ on all route variables. -/
def IsBinaryRoute (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u w : Option I, ∀ t : Fin H, ∀ v : V, sol.route v t u w = 0 ∨ sol.route v t u w = 1

lemma isBinaryRoute_def (sol : MMIRPSolution I P V H) :
    IsBinaryRoute sol =
      (∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        sol.route v t u w = 0 ∨ sol.route v t u w = 1) := rfl

@[simp, grind =] lemma isBinaryRoute_iff (sol : MMIRPSolution I P V H) :
    IsBinaryRoute sol ↔
      ∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        sol.route v t u w = 0 ∨ sol.route v t u w = 1 := Iff.rfl

/-- Linear-programming relaxation box domain $0 \le x_{u, w, t}^v \le 1$ on all route variables. -/
def IsUnitIntervalRoute (sol : MMIRPSolution I P V H) : Prop :=
  ∀ u w : Option I, ∀ t : Fin H, ∀ v : V, 0 ≤ sol.route v t u w ∧ sol.route v t u w ≤ 1

lemma isUnitIntervalRoute_def (sol : MMIRPSolution I P V H) :
    IsUnitIntervalRoute sol =
      (∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        0 ≤ sol.route v t u w ∧ sol.route v t u w ≤ 1) := rfl

@[simp, grind =] lemma isUnitIntervalRoute_iff (sol : MMIRPSolution I P V H) :
    IsUnitIntervalRoute sol ↔
      ∀ u w : Option I, ∀ t : Fin H, ∀ v : V,
        0 ≤ sol.route v t u w ∧ sol.route v t u w ≤ 1 := Iff.rfl

/-- Nonnegativity of route traversal variables under `IsUnitIntervalRoute`. -/
lemma IsUnitIntervalRoute.route_nonneg {sol : MMIRPSolution I P V H} (h : IsUnitIntervalRoute sol)
    (v : V) (t : Fin H) (u w : Option I) : 0 ≤ sol.route v t u w :=
  (h u w t v).1

/-- Unit upper bound on route traversal variables under `IsUnitIntervalRoute`. -/
lemma IsUnitIntervalRoute.route_le_one {sol : MMIRPSolution I P V H} (h : IsUnitIntervalRoute sol)
    (v : V) (t : Fin H) (u w : Option I) : sol.route v t u w ≤ 1 :=
  (h u w t v).2

/-- Every binary `{0, 1}` route assignment lies in the unit-interval relaxation `[0, 1]`. -/
lemma IsBinaryRoute.isUnitIntervalRoute {sol : MMIRPSolution I P V H} (h : IsBinaryRoute sol) :
    IsUnitIntervalRoute sol := by
  intro u w t v
  rcases h u w t v with h0 | h1
  · exact ⟨h0.ge, h0.trans_le zero_le_one⟩
  · exact ⟨zero_le_one.trans h1.symm.le, h1.le⟩

/-- Nonnegativity domain constraint $r_{i, t}^p \ge 0$ and $y_{u, w, t}^{v, p} \ge 0$ on customer
inventories and vehicle edge commodity loads. -/
def IsNonnegLoadInventory (sol : MMIRPSolution I P V H) : Prop :=
  (∀ i : I, ∀ t : Fin (H + 1), ∀ p : P, 0 ≤ sol.inventory i t p) ∧
    ∀ u w : Option I, ∀ p : P, ∀ t : Fin H, ∀ v : V, 0 ≤ sol.load v t p u w

lemma isNonnegLoadInventory_def (sol : MMIRPSolution I P V H) :
    IsNonnegLoadInventory sol =
      ((∀ i : I, ∀ t : Fin (H + 1), ∀ p : P, 0 ≤ sol.inventory i t p) ∧
        ∀ u w : Option I, ∀ p : P, ∀ t : Fin H, ∀ v : V, 0 ≤ sol.load v t p u w) := rfl

@[simp, grind =]
lemma isNonnegLoadInventory_iff (sol : MMIRPSolution I P V H) :
    IsNonnegLoadInventory sol ↔
      (∀ i : I, ∀ t : Fin (H + 1), ∀ p : P, 0 ≤ sol.inventory i t p) ∧
        ∀ u w : Option I, ∀ p : P, ∀ t : Fin H, ∀ v : V, 0 ≤ sol.load v t p u w := Iff.rfl

/-- Nonnegativity of all customer inventory entries under `IsNonnegLoadInventory`. -/
lemma IsNonnegLoadInventory.inventory_nonneg {sol : MMIRPSolution I P V H}
    (h : IsNonnegLoadInventory sol) (i : I) (t : Fin (H + 1)) (p : P) :
    0 ≤ sol.inventory i t p :=
  h.1 i t p

/-- Nonnegativity of all vehicle commodity load entries under `IsNonnegLoadInventory`. -/
lemma IsNonnegLoadInventory.load_nonneg {sol : MMIRPSolution I P V H}
    (h : IsNonnegLoadInventory sol) (u w : Option I) (p : P) (t : Fin H) (v : V) :
    0 ≤ sol.load v t p u w :=
  h.2 u w p t v

/-- Composite mixed-integer linear programming feasibility for the MMIRP (with customer-domain
flow nonnegativity and customer inventory balance). -/
def IsFeasibleMILP [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
    IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
    IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol

lemma isFeasibleMILP_def [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsFeasibleMILP inst sol =
      (IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol) := rfl

@[simp, grind =]
lemma isFeasibleMILP_iff [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsFeasibleMILP inst sol ↔
      IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol := Iff.rfl

/-- Composite non-split MILP feasibility combining `IsFeasibleMILP` with fleet-wide single-visit
customer routing `IsNonSplitRouted`. -/
def IsNonSplitFeasibleMILP [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  IsFeasibleMILP inst sol ∧ IsNonSplitRouted sol

lemma isNonSplitFeasibleMILP_def [Fintype I] [Fintype P] [Fintype V]
    (inst : MMIRPInstance I P V H) (sol : MMIRPSolution I P V H) :
    IsNonSplitFeasibleMILP inst sol = (IsFeasibleMILP inst sol ∧ IsNonSplitRouted sol) := rfl

@[simp, grind =]
lemma isNonSplitFeasibleMILP_iff [Fintype I] [Fintype P] [Fintype V]
    (inst : MMIRPInstance I P V H) (sol : MMIRPSolution I P V H) :
    IsNonSplitFeasibleMILP inst sol ↔ IsFeasibleMILP inst sol ∧ IsNonSplitRouted sol := Iff.rfl

/-- Composite MILP feasibility using the literal all-node flow nonnegativity predicate
`IsAllNodeFlowNonneg` over $\bar{I}$. -/
def IsLiteralFeasibleMILP [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
    IsAllNodeFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
    IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol

lemma isLiteralFeasibleMILP_def [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsLiteralFeasibleMILP inst sol =
      (IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsAllNodeFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol) := rfl

@[simp, grind =]
lemma isLiteralFeasibleMILP_iff [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsLiteralFeasibleMILP inst sol ↔
      IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsAllNodeFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsBinaryRoute sol ∧ IsNonnegLoadInventory sol := Iff.rfl

/-- Linear-programming relaxation feasibility replacing binary route integrality `IsBinaryRoute`
by the unit-interval domain `IsUnitIntervalRoute`. -/
def IsLPFeasible [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) : Prop :=
  IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
    IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
    IsStorageCapacityBounded inst sol ∧ IsUnitIntervalRoute sol ∧ IsNonnegLoadInventory sol

lemma isLPFeasible_def [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsLPFeasible inst sol =
      (IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsUnitIntervalRoute sol ∧
        IsNonnegLoadInventory sol) := rfl

@[simp, grind =]
lemma isLPFeasible_iff [Fintype I] [Fintype P] [Fintype V] (inst : MMIRPInstance I P V H)
    (sol : MMIRPSolution I P V H) :
    IsLPFeasible inst sol ↔
      IsOutDegreeBounded sol ∧ IsRouteFlowConserved sol ∧ IsVehicleCapacityBounded inst sol ∧
        IsCustomerFlowNonneg inst sol ∧ IsInventoryBalanced inst sol ∧
        IsStorageCapacityBounded inst sol ∧ IsUnitIntervalRoute sol ∧
        IsNonnegLoadInventory sol := Iff.rfl

/-- Every MILP-feasible solution is feasible for the LP relaxation. -/
lemma IsFeasibleMILP.isLPFeasible [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H} (h : IsFeasibleMILP inst sol) :
    IsLPFeasible inst sol :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1.isUnitIntervalRoute, h.2.2.2.2.2.2.2⟩

/-- Non-split MILP feasibility implies standard MILP feasibility. -/
lemma IsNonSplitFeasibleMILP.isFeasibleMILP [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (h : IsNonSplitFeasibleMILP inst sol) : IsFeasibleMILP inst sol :=
  h.1

/-- Non-split MILP feasibility implies fleet-wide single-visit customer routing. -/
lemma IsNonSplitFeasibleMILP.isNonSplitRouted [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (h : IsNonSplitFeasibleMILP inst sol) : IsNonSplitRouted sol :=
  h.2

/-- Literal $\bar{I}$-flow MILP feasibility implies customer-flow MILP feasibility. -/
lemma IsLiteralFeasibleMILP.isFeasibleMILP [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (h : IsLiteralFeasibleMILP inst sol) : IsFeasibleMILP inst sol :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.isCustomerFlowNonneg, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

end Constraints

/-! ### Genetic algorithm chromosomes, adaptive operator rates, and benchmark configuration -/

/-- Binary delivery-schedule chromosome of dimension `|I| × H`, where `A i t = true` indicates
that customer `i` receives a delivery in period `t`. -/
abbrev Chromosome (I : Type*) (H : ℕ) : Type _ := I → Fin H → Bool

/-- First-period service feasibility condition on a chromosome over `H + 1` periods: every
customer `i` is scheduled for service in the initial period `0` (`a_{i, 1} = 1`). -/
def IsFirstPeriodServed {I : Type*} {H : ℕ} (A : Chromosome I (H + 1)) : Prop :=
  ∀ i : I, A i 0 = true

lemma isFirstPeriodServed_def {I : Type*} {H : ℕ} (A : Chromosome I (H + 1)) :
    IsFirstPeriodServed A = (∀ i : I, A i 0 = true) := rfl

@[simp, grind =]
lemma isFirstPeriodServed_iff {I : Type*} {H : ℕ} (A : Chromosome I (H + 1)) :
    IsFirstPeriodServed A ↔ ∀ i : I, A i 0 = true := Iff.rfl

/-- Adaptive genetic operator (AGO) rate pair storing the mutation rate `mr` and crossover rate
`cr` at a given generation. -/
@[ext]
structure AGORates where
  /-- Mutation rate $mr^k$. -/
  mr : ℝ
  /-- Crossover rate $cr^k$. -/
  cr : ℝ

/-- Characteristics of a benchmark MMIRP instance family specifying counts of products, customers,
periods, and vehicles together with per-node vehicle capacity scaling and customer storage
capacity. -/
@[ext]
structure BenchmarkConfig where
  /-- Number of product types $|P|$. -/
  numProducts : ℕ
  /-- Number of customers $|I|$. -/
  numCustomers : ℕ
  /-- Number of planning periods $|T|$. -/
  numPeriods : ℕ
  /-- Number of vehicles $|V|$. -/
  numVehicles : ℕ
  /-- Vehicle capacity multiplier per network node (`vehicleCapPerNode`, e.g. `50` or `100`). -/
  vehicleCapPerNode : ℝ
  /-- Uniform customer storage capacity $s_i$. -/
  storageCap : ℝ

/-! ### Concrete four-customer explanatory example and benchmark instantiations -/

/-- Planar coordinates in $[0, 20]^2 \subset \mathbb{R}^2$ for the four-customer explanatory
distribution network: supplier `none` at `(10, 10)` and customers `0, 1, 2, 3` at `(4, 10)`,
`(10, 16)`, `(16, 10)`, and `(10, 4)`. -/
noncomputable def explanatoryExampleCoords : Option (Fin 4) → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![10, 10]
  | some i =>
    ![WithLp.toLp 2 ![4, 10], WithLp.toLp 2 ![10, 16],
      WithLp.toLp 2 ![16, 10], WithLp.toLp 2 ![10, 4]] i

@[simp, grind =] lemma explanatoryExampleCoords_none :
    explanatoryExampleCoords none = WithLp.toLp 2 ![10, 10] := rfl
@[simp, grind =] lemma explanatoryExampleCoords_some_zero :
    explanatoryExampleCoords (some 0) = WithLp.toLp 2 ![4, 10] := rfl
@[simp, grind =] lemma explanatoryExampleCoords_some_one :
    explanatoryExampleCoords (some 1) = WithLp.toLp 2 ![10, 16] := rfl
@[simp, grind =] lemma explanatoryExampleCoords_some_two :
    explanatoryExampleCoords (some 2) = WithLp.toLp 2 ![16, 10] := rfl
@[simp, grind =] lemma explanatoryExampleCoords_some_three :
    explanatoryExampleCoords (some 3) = WithLp.toLp 2 ![10, 4] := rfl

/-- All five nodes of `explanatoryExampleCoords` lie inside the benchmark $[0, 20]^2$ grid. -/
theorem explanatoryExampleCoords_mem_grid (u : Option (Fin 4)) (k : Fin 2) :
    0 ≤ (explanatoryExampleCoords u).ofLp k ∧ (explanatoryExampleCoords u).ofLp k ≤ 20 := by
  rcases u with _ | i
  · fin_cases k <;> norm_num [explanatoryExampleCoords]
  · fin_cases i <;> fin_cases k <;> norm_num [explanatoryExampleCoords]

/-- The node coordinates of the four-customer explanatory network are injective. -/
theorem injective_explanatoryExampleCoords : Function.Injective explanatoryExampleCoords := by
  intro u w h
  by_contra hne
  have hcoord :
      (explanatoryExampleCoords u).ofLp 0 ≠ (explanatoryExampleCoords w).ofLp 0 ∨
        (explanatoryExampleCoords u).ofLp 1 ≠ (explanatoryExampleCoords w).ofLp 1 := by
    rcases u with _ | i <;> rcases w with _ | j
    · exact absurd rfl hne
    · fin_cases j <;> norm_num [explanatoryExampleCoords]
    · fin_cases i <;> norm_num [explanatoryExampleCoords]
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hne | norm_num [explanatoryExampleCoords]
  rcases hcoord with h0 | h1
  · exact h0 (congr_arg (fun p ↦ p.ofLp 0) h)
  · exact h1 (congr_arg (fun p ↦ p.ofLp 1) h)

/-- Deterministic four-customer, four-period, two-product demand tensor for the explanatory
distribution network. -/
noncomputable def explanatoryExampleDemand : Fin 4 → Fin 4 → Fin 2 → ℝ :=
  ![ ![ ![22, 6], ![3, 26], ![15, 10], ![18, 8] ],
     ![ ![12, 8], ![14, 6], ![10, 9], ![16, 7] ],
     ![ ![20, 15], ![18, 14], ![27, 39], ![12, 12] ],
     ![ ![16, 10], ![20, 12], ![14, 8], ![15, 11] ] ]

lemma explanatoryExampleDemand_def :
    explanatoryExampleDemand =
      ![ ![ ![22, 6], ![3, 26], ![15, 10], ![18, 8] ],
         ![ ![12, 8], ![14, 6], ![10, 9], ![16, 7] ],
         ![ ![20, 15], ![18, 14], ![27, 39], ![12, 12] ],
         ![ ![16, 10], ![20, 12], ![14, 8], ![15, 11] ] ] := rfl

@[simp, grind =] lemma explanatoryExampleDemand_zero :
    explanatoryExampleDemand 0 = ![ ![22, 6], ![3, 26], ![15, 10], ![18, 8] ] := rfl
@[simp, grind =] lemma explanatoryExampleDemand_one :
    explanatoryExampleDemand 1 = ![ ![12, 8], ![14, 6], ![10, 9], ![16, 7] ] := rfl
@[simp, grind =] lemma explanatoryExampleDemand_two :
    explanatoryExampleDemand 2 = ![ ![20, 15], ![18, 14], ![27, 39], ![12, 12] ] := rfl
@[simp, grind =] lemma explanatoryExampleDemand_three :
    explanatoryExampleDemand 3 = ![ ![16, 10], ![20, 12], ![14, 8], ![15, 11] ] := rfl

/-- Every customer demand entry in `explanatoryExampleDemand` is strictly positive. -/
lemma explanatoryExampleDemand_pos (i t : Fin 4) (p : Fin 2) :
    0 < explanatoryExampleDemand i t p := by
  fin_cases i <;> fin_cases t <;> fin_cases p <;> norm_num [explanatoryExampleDemand]

/-- Concrete four-customer, two-product, four-period, two-vehicle MMIRP instance from the
explanatory distribution network, with vehicle capacities `![300, 400]`, fixed vehicle dispatch
costs `10`, storage capacities `300`, product weights `![1, 2]`, unit holding costs `1`, and zero
initial inventories. -/
noncomputable def explanatoryExampleInst : MMIRPInstance (Fin 4) (Fin 2) (Fin 2) 4 where
  travelCost := euclideanTravelCost explanatoryExampleCoords
  vehicleCap := ![300, 400]
  fixedCost := fun _ ↦ ![10, 10]
  storageCap := fun _ ↦ 300
  prodWeight := ![1, 2]
  demand := explanatoryExampleDemand
  holdingCost := fun _ _ ↦ 1
  initInventory := fun _ _ ↦ 0

@[simp, grind =] lemma explanatoryExampleInst_travelCost :
    explanatoryExampleInst.travelCost = euclideanTravelCost explanatoryExampleCoords := rfl
@[simp, grind =] lemma explanatoryExampleInst_vehicleCap :
    explanatoryExampleInst.vehicleCap = ![300, 400] := rfl
@[simp, grind =] lemma explanatoryExampleInst_fixedCost (t : Fin 4) :
    explanatoryExampleInst.fixedCost t = ![10, 10] := rfl
@[simp, grind =] lemma explanatoryExampleInst_storageCap (i : Fin 4) :
    explanatoryExampleInst.storageCap i = 300 := rfl
@[simp, grind =] lemma explanatoryExampleInst_prodWeight :
    explanatoryExampleInst.prodWeight = ![1, 2] := rfl
@[simp, grind =] lemma explanatoryExampleInst_demand :
    explanatoryExampleInst.demand = explanatoryExampleDemand := rfl
@[simp, grind =] lemma explanatoryExampleInst_holdingCost (i : Fin 4) (p : Fin 2) :
    explanatoryExampleInst.holdingCost i p = 1 := rfl
@[simp, grind =] lemma explanatoryExampleInst_initInventory (i : Fin 4) (p : Fin 2) :
    explanatoryExampleInst.initInventory i p = 0 := rfl

/-- The concrete four-customer explanatory MMIRP instance satisfies all well-posedness positivity
and nonnegativity conditions. -/
theorem isWellPosed_explanatoryExampleInst : explanatoryExampleInst.IsWellPosed := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p; fin_cases p <;> norm_num
  · intro v; fin_cases v <;> norm_num
  · intro _ v; fin_cases v <;> norm_num
  · intro u w; exact euclideanTravelCost_nonneg explanatoryExampleCoords u w
  · intro _; norm_num
  · intro i t p; exact (explanatoryExampleDemand_pos i t p).le
  · intro _ _; norm_num
  · intro _ _; norm_num

/-- Distinct network nodes in `explanatoryExampleInst` have strictly positive travel cost. -/
theorem travelCost_explanatoryExampleInst_pos {u w : Option (Fin 4)} (h : u ≠ w) :
    0 < explanatoryExampleInst.travelCost u w :=
  euclideanTravelCost_pos_of_injective injective_explanatoryExampleCoords h

/-- Reference initial adaptive genetic operator rates `(0.02, 0.8)`. -/
noncomputable def defaultAGORates : AGORates := ⟨0.02, 0.8⟩

lemma defaultAGORates_def : defaultAGORates = ⟨0.02, 0.8⟩ := rfl

@[simp, grind =] lemma defaultAGORates_mr : defaultAGORates.mr = 0.02 := rfl
@[simp, grind =] lemma defaultAGORates_cr : defaultAGORates.cr = 0.8 := rfl

/-- Minimum-scale two-product benchmark configuration from the generated-instance parameter table
(`|P| = 2`, `|I| = 5`, `|T| = 5`, `|V| = 3`, per-node capacity factor `50`, storage capacity
`300`). -/
noncomputable def twoProductMinBenchmarkConfig : BenchmarkConfig := ⟨2, 5, 5, 3, 50, 300⟩

lemma twoProductMinBenchmarkConfig_def :
    twoProductMinBenchmarkConfig = ⟨2, 5, 5, 3, 50, 300⟩ := rfl

@[simp, grind =] lemma twoProductMinBenchmarkConfig_numProducts :
    twoProductMinBenchmarkConfig.numProducts = 2 := rfl
@[simp, grind =] lemma twoProductMinBenchmarkConfig_numCustomers :
    twoProductMinBenchmarkConfig.numCustomers = 5 := rfl
@[simp, grind =] lemma twoProductMinBenchmarkConfig_numPeriods :
    twoProductMinBenchmarkConfig.numPeriods = 5 := rfl
@[simp, grind =] lemma twoProductMinBenchmarkConfig_numVehicles :
    twoProductMinBenchmarkConfig.numVehicles = 3 := rfl
@[simp, grind =] lemma twoProductMinBenchmarkConfig_vehicleCapPerNode :
    twoProductMinBenchmarkConfig.vehicleCapPerNode = 50 := rfl
@[simp, grind =] lemma twoProductMinBenchmarkConfig_storageCap :
    twoProductMinBenchmarkConfig.storageCap = 300 := rfl

end Papers.arxiv_2104_09031
