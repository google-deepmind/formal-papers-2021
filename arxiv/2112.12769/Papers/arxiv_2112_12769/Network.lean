/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anirudh Subramanyam, Taner Cokyasar,
   Jeffrey Larson, Monique Stinson, "Joint Routing of Conventional and Range-Extended Electric
   Vehicles in a Large Metropolitan Network", arXiv:2112.12769v2,
   https://arxiv.org/abs/2112.12769, DOI: https://doi.org/10.1016/j.trc.2022.103830. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Optimization.Combinatorial.ShortestPath

/-!
# REEVRP Network Foundations, Path Accumulations, Triangle Inequalities, and Chicago Calibration

Formalization of the network model, vehicle-type classifications, path resource accumulations,
triangle inequalities with shortest-path metric bridge, and Section 6.1 Chicago cost calibration
from Subramanyam, Cokyasar, Larson, and Stinson,
*Joint Routing of Conventional and Range-Extended Electric Vehicles in a Large Metropolitan
Network* (`arXiv:2112.12769v2`, `content.tex`).

## Main declarations

- **Vehicle types and node sets**: `VehicleType`, `ExtendedVehicleType`,
  `ExtendedVehicleType.toVehicleType`, `originDepot`, `destDepot`,
  `customerNodes`, `completeReevrpGraph`.
- **Network carrier and well-formedness**: `ReevrpNetwork`,
  `ReevrpNetwork.IsWellFormed`,
  `ReevrpNetwork.IsWellFormed.graph_le_completeReevrpGraph`,
  `ReevrpNetwork.IsWellFormed.demand_nonneg`,
  `ReevrpNetwork.IsWellFormed.demand_min_pos`,
  `ReevrpNetwork.IsWellFormed.travelTime_min_pos`,
  `ReevrpNetwork.IsWellFormed.dist_min_pos`.
- **Path resource accumulations**: `pathDemand`, `pathDist`, `pathDuration`.
- **Triangle inequalities and shortest-path metric bridge**:
  `ReevrpNetwork.HasArcTriangleIneq`, `ReevrpNetwork.HasPathTriangleIneq`,
  `ReevrpNetwork.HasPathTriangleIneq.hasArcTriangleIneq`,
  `ReevrpNetwork.HasArcTriangleIneq.hasPathTriangleIneq_of_eq_complete`,
  `addWeight_dist_eq_pathDist`, `addWeight_arrowWalkEquiv_symm_dist`,
  `isConservativeWeight_dist_of_nonneg`,
  `ReevrpNetwork.IsWellFormed.isConservativeWeight_dist`,
  `hasPathTriangleIneq_of_le_shortestPathDist`.
- **Chicago calibration and non-degenerate witness**: `cvCostPerMile`,
  `evCostPerMile`, `cngCostPerMile`, `costPerMile_lt_of_pos`,
  `chicagoDieselPrice`, `chicagoDieselEconomy`, `chicagoElecPrice`,
  `chicagoElecRate`, `chicagoCngPrice`, `chicagoCngEconomy`,
  `chicago_costPerMile_lt`, `baselineDemoNetwork`,
  `baselineDemoNetwork_isWellFormed`, `baselineDemoNetwork_hasPathTriangleIneq`.

## Source correspondence

- `content.tex`:
  - Section 4 (`\label{table:notation}`, lines 160–202) and Section 4.1 (`\label{sec:notation}`,
    lines 204–233): `VehicleType`, `originDepot`, `destDepot`,
    `customerNodes`, `completeReevrpGraph`, `ReevrpNetwork`,
    `ReevrpNetwork.IsWellFormed`, `ReevrpNetwork.HasArcTriangleIneq`,
    `pathDemand`, `pathDist`, `pathDuration`.
  - Section 4.2 (`\label{sec:mip}`, lines 276–283): `ExtendedVehicleType`,
    `ExtendedVehicleType.toVehicleType`.
  - Section 4.2, Proposition 1 proof (line 373): `ReevrpNetwork.HasPathTriangleIneq`,
    `ReevrpNetwork.HasArcTriangleIneq.hasPathTriangleIneq_of_eq_complete`.
  - Section 6.1 (`\label{sec:design}`, lines 652 and 681–702): shortest-path distance metric
    bridge `hasPathTriangleIneq_of_le_shortestPathDist`, per-mile cost calibrations
    `cvCostPerMile`, `evCostPerMile`, `cngCostPerMile`, and Chicago baseline
    constants `chicago*`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2112_12769

/-! ### Vehicle types -/

section Vehicles

/-- Primary fleet vehicle types in the REEVRP: hybrid range-extended electric vehicles (REEVs)
and conventional vehicles (CVs). -/
inductive VehicleType : Type | hybrid | conventional deriving DecidableEq, Repr

instance instInhabitedVehicleType : Inhabited VehicleType := ⟨.hybrid⟩
instance instFintypeVehicleType : Fintype VehicleType where
  elems := {.hybrid, .conventional}
  complete x := by cases x <;> simp

/-- There are exactly two primary vehicle types. -/
@[simp] theorem card_vehicleType : Fintype.card VehicleType = 2 := rfl

/-- Universal quantification over `VehicleType` splits into hybrid and conventional cases. -/
theorem forall_vehicleType_iff {P : VehicleType → Prop} :
    (∀ k : VehicleType, P k) ↔ P .hybrid ∧ P .conventional :=
  ⟨fun h ↦ ⟨h .hybrid, h .conventional⟩, fun ⟨hh, hc⟩ k ↦ by cases k <;> assumption⟩

/-- Summing a function over `VehicleType` expands to its hybrid and conventional values. -/
theorem sum_vehicleType {M : Type*} [AddCommMonoid M] (f : VehicleType → M) :
    (∑ k : VehicleType, f k) = f .hybrid + f .conventional := by
  have huniv : (Finset.univ : Finset VehicleType) = {.hybrid, .conventional} := rfl
  rw [huniv, Finset.sum_pair (by decide)]

/-- Extended vehicle types used in the set partitioning formulation: pure-EV mode REEVs (`ev`),
mixed EV/non-EV mode REEVs (`nonEV`), and conventional vehicles (`conventional`). -/
inductive ExtendedVehicleType : Type | ev | nonEV | conventional deriving DecidableEq, Repr

instance instInhabitedExtendedVehicleType : Inhabited ExtendedVehicleType := ⟨.ev⟩
instance instFintypeExtendedVehicleType : Fintype ExtendedVehicleType where
  elems := {.ev, .nonEV, .conventional}
  complete x := by cases x <;> simp

/-- There are exactly three extended vehicle types. -/
@[simp] theorem card_extendedVehicleType : Fintype.card ExtendedVehicleType = 3 := rfl

/-- Projection from extended vehicle subtypes (`k_e`, `k_g`, `k_c`) to primary vehicle types
(`k_h`, `k_c`). -/
def ExtendedVehicleType.toVehicleType : ExtendedVehicleType → VehicleType
  | .ev => .hybrid
  | .nonEV => .hybrid
  | .conventional => .conventional

@[simp] theorem ExtendedVehicleType.toVehicleType_ev :
    ExtendedVehicleType.toVehicleType .ev = .hybrid := rfl
@[simp] theorem ExtendedVehicleType.toVehicleType_nonEV :
    ExtendedVehicleType.toVehicleType .nonEV = .hybrid := rfl
@[simp] theorem ExtendedVehicleType.toVehicleType_conventional :
    ExtendedVehicleType.toVehicleType .conventional = .conventional := rfl

/-- Universal quantification over `ExtendedVehicleType` splits into its three cases. -/
theorem forall_extendedVehicleType_iff {P : ExtendedVehicleType → Prop} :
    (∀ k : ExtendedVehicleType, P k) ↔ P .ev ∧ P .nonEV ∧ P .conventional :=
  ⟨fun h ↦ ⟨h .ev, h .nonEV, h .conventional⟩,
    fun ⟨he, hn, hc⟩ k ↦ by cases k <;> assumption⟩

/-- Summing a function over `ExtendedVehicleType` expands to `ev`, `nonEV`, and `conventional`. -/
theorem sum_extendedVehicleType {M : Type*} [AddCommMonoid M] (f : ExtendedVehicleType → M) :
    (∑ k : ExtendedVehicleType, f k) = f .ev + f .nonEV + f .conventional := by
  have huniv : (Finset.univ : Finset ExtendedVehicleType) = {.ev, .nonEV, .conventional} := rfl
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]

end Vehicles

/-! ### Depot nodes, customer nodes, and the complete REEVRP digraph -/

section Nodes

/-- The origin depot node `0` in `Fin (n + 2)`. -/
def originDepot (n : ℕ) : Fin (n + 2) := 0

/-- Definitional unfolding of `originDepot`. -/
lemma originDepot_def (n : ℕ) : originDepot n = 0 := rfl

@[simp] theorem val_originDepot (n : ℕ) : (originDepot n).1 = 0 := rfl

/-- The destination depot node `n + 1` in `Fin (n + 2)`. -/
def destDepot (n : ℕ) : Fin (n + 2) := Fin.last (n + 1)

/-- Definitional unfolding of `destDepot`. -/
lemma destDepot_def (n : ℕ) : destDepot n = Fin.last (n + 1) := rfl

@[simp] theorem val_destDepot (n : ℕ) : (destDepot n).1 = n + 1 := rfl

/-- The origin and destination depot indices are always distinct. -/
@[simp] theorem originDepot_ne_destDepot (n : ℕ) : originDepot n ≠ destDepot n := by
  intro h; have hval := congrArg Fin.val h; simp at hval

/-- The destination and origin depot indices are always distinct. -/
@[simp] theorem destDepot_ne_originDepot (n : ℕ) : destDepot n ≠ originDepot n :=
  (originDepot_ne_destDepot n).symm

/-- The finset of delivery (customer) nodes `{1, ..., n}` obtained by removing both depot nodes
from `Fin (n + 2)`. -/
def customerNodes (n : ℕ) : Finset (Fin (n + 2)) :=
  (Finset.univ.erase (originDepot n)).erase (destDepot n)

/-- Definitional unfolding of `customerNodes`. -/
lemma customerNodes_def (n : ℕ) :
    customerNodes n = (Finset.univ.erase (originDepot n)).erase (destDepot n) := rfl

@[simp, grind =] theorem mem_customerNodes_iff {n : ℕ} {i : Fin (n + 2)} :
    i ∈ customerNodes n ↔ i ≠ originDepot n ∧ i ≠ destDepot n := by
  simp [customerNodes_def, and_comm]

/-- There are exactly `n` customer nodes in `customerNodes n`. -/
theorem card_customerNodes (n : ℕ) : (customerNodes n).card = n := by
  have hdest : destDepot n ∈ Finset.univ.erase (originDepot n) :=
    Finset.mem_erase.mpr ⟨destDepot_ne_originDepot n, Finset.mem_univ _⟩
  rw [customerNodes_def, Finset.card_erase_of_mem hdest,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]; omega

/-- The origin depot is not a customer node. -/
theorem originDepot_not_mem_customerNodes (n : ℕ) : originDepot n ∉ customerNodes n := by simp

/-- The destination depot is not a customer node. -/
theorem destDepot_not_mem_customerNodes (n : ℕ) : destDepot n ∉ customerNodes n := by simp

/-- When `0 < n`, there is at least one customer node. -/
theorem customerNodes_nonempty {n : ℕ} (hn : 0 < n) : (customerNodes n).Nonempty :=
  Finset.card_pos.mp (by rw [card_customerNodes]; exact hn)

/-- The maximal REEVRP directed graph on `Fin (n + 2)`: every pair of distinct vertices except
`(originDepot n, destDepot n)` is joined by an arc. -/
def completeReevrpGraph (n : ℕ) : Digraph (Fin (n + 2)) where
  Adj i j := i ≠ j ∧ ¬ (i = originDepot n ∧ j = destDepot n)

/-- Definitional unfolding of `completeReevrpGraph`. -/
lemma completeReevrpGraph_def (n : ℕ) :
    completeReevrpGraph n =
      ⟨fun i j ↦ i ≠ j ∧ ¬ (i = originDepot n ∧ j = destDepot n)⟩ := rfl

@[simp, grind =] theorem completeReevrpGraph_adj {n : ℕ} {i j : Fin (n + 2)} :
    (completeReevrpGraph n).Adj i j ↔ i ≠ j ∧ ¬ (i = originDepot n ∧ j = destDepot n) :=
  Iff.rfl

/-- Decidability instance for adjacency in `completeReevrpGraph n`. -/
scoped instance instDecidableRelCompleteReevrpGraphAdj (n : ℕ) :
    DecidableRel (completeReevrpGraph n).Adj :=
  inferInstanceAs
    (DecidableRel (fun i j : Fin (n + 2) ↦ i ≠ j ∧ ¬ (i = originDepot n ∧ j = destDepot n)))

/-- The maximal REEVRP digraph is loopless. -/
theorem completeReevrpGraph_isLoopless (n : ℕ) : (completeReevrpGraph n).IsLoopless :=
  fun _ h ↦ h.1 rfl

end Nodes

/-! ### Network carrier and well-formedness predicate -/

section Network

/-- Pure-data specification of a Range-Extended Electric Vehicle Routing Problem (REEVRP)
instance on `n` customer nodes and `2` depot nodes (`Fin (n + 2)`). -/
@[ext] structure ReevrpNetwork (n : ℕ) where
  /-- Directed road-network graph on depot and customer nodes. -/
  graph : Digraph (Fin (n + 2))
  /-- Demand `q_i` of each node `i`. -/
  demand : Fin (n + 2) → ℝ
  /-- Service time `s_i` at each node `i`. -/
  serviceTime : Fin (n + 2) → ℝ
  /-- Travel time `t_{ij}` along each pair `(i, j)`. -/
  travelTime : Fin (n + 2) → Fin (n + 2) → ℝ
  /-- Travel distance `d_{ij}` along each pair `(i, j)`. -/
  dist : Fin (n + 2) → Fin (n + 2) → ℝ
  /-- Number `m_k` of available vehicles of each primary type `k`. -/
  fleetAvail : VehicleType → ℕ
  /-- Carrying capacity `Q` of every vehicle. -/
  capacity : ℝ
  /-- Maximum route duration `T` (hours-of-work limit). -/
  maxWorkTime : ℝ
  /-- All-electric mileage range `D_E` of hybrid REEVs. -/
  evRange : ℝ
  /-- Per-mile operating cost `c_e` of REEVs in EV mode. -/
  costEV : ℝ
  /-- Per-mile operating cost `c_g` of REEVs in non-EV mode. -/
  costNonEV : ℝ
  /-- Per-mile operating cost `c_0` of conventional vehicles. -/
  costCV : ℝ

variable {n : ℕ}

/-- Standing well-formedness hypotheses for an REEVRP network (Section 4.1): loopless graph with
no direct `(0, n + 1)` arc, positive customer demands and zero depot demands, nonnegative service
times vanishing at depots, positive arc travel times and distances, positive capacity and working
time, nonnegative EV range, and strictly cheaper EV mode than non-EV mode (at most CV cost). -/
def ReevrpNetwork.IsWellFormed (N : ReevrpNetwork n) : Prop :=
  N.graph.IsLoopless ∧ ¬ N.graph.Adj (originDepot n) (destDepot n) ∧
    (∀ i ∈ customerNodes n, 0 < N.demand i) ∧
    N.demand (originDepot n) = 0 ∧ N.demand (destDepot n) = 0 ∧
    (∀ i, 0 ≤ N.serviceTime i) ∧
    N.serviceTime (originDepot n) = 0 ∧ N.serviceTime (destDepot n) = 0 ∧
    (∀ i j, N.graph.Adj i j → 0 < N.travelTime i j ∧ 0 < N.dist i j) ∧
    0 < N.capacity ∧ 0 < N.maxWorkTime ∧ 0 ≤ N.evRange ∧
    N.costEV < N.costNonEV ∧ N.costNonEV ≤ N.costCV

/-- Definitional unfolding of `ReevrpNetwork.IsWellFormed`. -/
lemma ReevrpNetwork.isWellFormed_def (N : ReevrpNetwork n) : N.IsWellFormed =
    (N.graph.IsLoopless ∧ ¬ N.graph.Adj (originDepot n) (destDepot n) ∧
      (∀ i ∈ customerNodes n, 0 < N.demand i) ∧
      N.demand (originDepot n) = 0 ∧ N.demand (destDepot n) = 0 ∧
      (∀ i, 0 ≤ N.serviceTime i) ∧
      N.serviceTime (originDepot n) = 0 ∧ N.serviceTime (destDepot n) = 0 ∧
      (∀ i j, N.graph.Adj i j → 0 < N.travelTime i j ∧ 0 < N.dist i j) ∧
      0 < N.capacity ∧ 0 < N.maxWorkTime ∧ 0 ≤ N.evRange ∧
      N.costEV < N.costNonEV ∧ N.costNonEV ≤ N.costCV) := rfl

@[simp, grind =] theorem ReevrpNetwork.isWellFormed_iff {N : ReevrpNetwork n} :
    N.IsWellFormed ↔
      N.graph.IsLoopless ∧ ¬ N.graph.Adj (originDepot n) (destDepot n) ∧
      (∀ i ∈ customerNodes n, 0 < N.demand i) ∧
      N.demand (originDepot n) = 0 ∧ N.demand (destDepot n) = 0 ∧
      (∀ i, 0 ≤ N.serviceTime i) ∧
      N.serviceTime (originDepot n) = 0 ∧ N.serviceTime (destDepot n) = 0 ∧
      (∀ i j, N.graph.Adj i j → 0 < N.travelTime i j ∧ 0 < N.dist i j) ∧
      0 < N.capacity ∧ 0 < N.maxWorkTime ∧ 0 ≤ N.evRange ∧
      N.costEV < N.costNonEV ∧ N.costNonEV ≤ N.costCV := Iff.rfl

namespace ReevrpNetwork.IsWellFormed

/-- A well-formed REEVRP network has a loopless digraph. -/
theorem isLoopless {N : ReevrpNetwork n} (hN : N.IsWellFormed) : N.graph.IsLoopless := hN.1
/-- A well-formed REEVRP network has no direct arc from origin depot to destination depot. -/
theorem not_adj_origin_dest {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ¬ N.graph.Adj (originDepot n) (destDepot n) := hN.2.1
/-- Every well-formed REEVRP network graph is a spanning subdigraph of `completeReevrpGraph n`. -/
theorem graph_le_completeReevrpGraph {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.graph ≤ completeReevrpGraph n := fun _ _ hij ↦
  ⟨hN.isLoopless.ne_of_adj hij, fun ⟨hi, hj⟩ ↦ hN.not_adj_origin_dest (hi ▸ hj ▸ hij)⟩
/-- Every customer node in a well-formed REEVRP network has strictly positive demand. -/
theorem demand_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) {i : Fin (n + 2)}
    (hi : i ∈ customerNodes n) : 0 < N.demand i := hN.2.2.1 i hi
/-- The origin depot has zero demand in a well-formed REEVRP network. -/
theorem demand_origin {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.demand (originDepot n) = 0 := hN.2.2.2.1
/-- The destination depot has zero demand in a well-formed REEVRP network. -/
theorem demand_dest {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.demand (destDepot n) = 0 := hN.2.2.2.2.1
/-- Every node in a well-formed REEVRP network has nonnegative demand. -/
theorem demand_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) (i : Fin (n + 2)) :
    0 ≤ N.demand i := by
  by_cases ho : i = originDepot n
  · rw [ho, hN.demand_origin]
  · by_cases hd : i = destDepot n
    · rw [hd, hN.demand_dest]
    · exact (hN.demand_pos (mem_customerNodes_iff.mpr ⟨ho, hd⟩)).le
/-- Every node in a well-formed REEVRP network has nonnegative service time. -/
theorem serviceTime_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) (i : Fin (n + 2)) :
    0 ≤ N.serviceTime i := hN.2.2.2.2.2.1 i
/-- The origin depot has zero service time in a well-formed REEVRP network. -/
theorem serviceTime_origin {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.serviceTime (originDepot n) = 0 := hN.2.2.2.2.2.2.1
/-- The destination depot has zero service time in a well-formed REEVRP network. -/
theorem serviceTime_dest {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.serviceTime (destDepot n) = 0 := hN.2.2.2.2.2.2.2.1
/-- Every arc in a well-formed REEVRP network has strictly positive travel time. -/
theorem travelTime_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) {i j : Fin (n + 2)}
    (hij : N.graph.Adj i j) : 0 < N.travelTime i j := (hN.2.2.2.2.2.2.2.2.1 i j hij).1
/-- Every arc in a well-formed REEVRP network has strictly positive travel distance. -/
theorem dist_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) {i j : Fin (n + 2)}
    (hij : N.graph.Adj i j) : 0 < N.dist i j := (hN.2.2.2.2.2.2.2.2.1 i j hij).2
/-- Every arc in a well-formed REEVRP network has nonnegative travel time. -/
theorem travelTime_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) {i j : Fin (n + 2)}
    (hij : N.graph.Adj i j) : 0 ≤ N.travelTime i j := (hN.travelTime_pos hij).le
/-- Every arc in a well-formed REEVRP network has nonnegative travel distance. -/
theorem dist_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) {i j : Fin (n + 2)}
    (hij : N.graph.Adj i j) : 0 ≤ N.dist i j := (hN.dist_pos hij).le
/-- Vehicle capacity is strictly positive in a well-formed REEVRP network. -/
theorem capacity_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) : 0 < N.capacity :=
  hN.2.2.2.2.2.2.2.2.2.1
/-- Maximum working time is strictly positive in a well-formed REEVRP network. -/
theorem maxWorkTime_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) : 0 < N.maxWorkTime :=
  hN.2.2.2.2.2.2.2.2.2.2.1
/-- The EV range is nonnegative in a well-formed REEVRP network. -/
theorem evRange_nonneg {N : ReevrpNetwork n} (hN : N.IsWellFormed) : 0 ≤ N.evRange :=
  hN.2.2.2.2.2.2.2.2.2.2.2.1
/-- EV-mode per-mile cost is strictly less than non-EV mode per-mile cost. -/
theorem costEV_lt_costNonEV {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.costEV < N.costNonEV := hN.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Non-EV mode per-mile cost is at most conventional-vehicle per-mile cost. -/
theorem costNonEV_le_costCV {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.costNonEV ≤ N.costCV := hN.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- EV-mode per-mile cost is strictly less than conventional-vehicle per-mile cost. -/
theorem costEV_lt_costCV {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    N.costEV < N.costCV := hN.costEV_lt_costNonEV.trans_le hN.costNonEV_le_costCV

private lemma exists_pos_le_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) : ∃ m, 0 < m ∧ ∀ x ∈ s, m ≤ f x := by
  by_cases hne : s.Nonempty
  · exact ⟨s.inf' hne f, (Finset.lt_inf'_iff hne).mpr hf, fun x hx ↦ Finset.inf'_le f hx⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun x hx ↦ absurd (hne ▸ hx) (Finset.notMem_empty x)⟩

/-- Positive uniform lower bound on customer demands in a well-formed REEVRP network. -/
theorem demand_min_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ∃ qMin, 0 < qMin ∧ ∀ i ∈ customerNodes n, qMin ≤ N.demand i :=
  exists_pos_le_finset (customerNodes n) N.demand fun _ hi ↦ hN.demand_pos hi

/-- Positive uniform lower bound on arc travel times in a well-formed REEVRP network. -/
theorem travelTime_min_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ∃ tMin, 0 < tMin ∧ ∀ i j, N.graph.Adj i j → tMin ≤ N.travelTime i j := by
  classical
  let arcs := Finset.univ.filter fun p : Fin (n + 2) × Fin (n + 2) ↦ N.graph.Adj p.1 p.2
  obtain ⟨tMin, htPos, htLe⟩ := exists_pos_le_finset arcs (fun p ↦ N.travelTime p.1 p.2)
    fun p hp ↦ hN.travelTime_pos (Finset.mem_filter.mp hp).2
  exact ⟨tMin, htPos, fun i j hij ↦ htLe (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

/-- Positive uniform lower bound on arc distances in a well-formed REEVRP network. -/
theorem dist_min_pos {N : ReevrpNetwork n} (hN : N.IsWellFormed) :
    ∃ dMin, 0 < dMin ∧ ∀ i j, N.graph.Adj i j → dMin ≤ N.dist i j := by
  classical
  let arcs := Finset.univ.filter fun p : Fin (n + 2) × Fin (n + 2) ↦ N.graph.Adj p.1 p.2
  obtain ⟨dMin, hdPos, hdLe⟩ := exists_pos_le_finset arcs (fun p ↦ N.dist p.1 p.2)
    fun p hp ↦ hN.dist_pos (Finset.mem_filter.mp hp).2
  exact ⟨dMin, hdPos, fun i j hij ↦ hdLe (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)⟩

end ReevrpNetwork.IsWellFormed

end Network

/-! ### Path resource accumulations (`pathDemand`, `pathDist`, `pathDuration`) -/

section PathAccumulations

variable {n : ℕ}

/-- Total demand `η_p` accumulated along a vertex list `p`. -/
def pathDemand (N : ReevrpNetwork n) (p : List (Fin (n + 2))) : ℝ := (p.map N.demand).sum

/-- Definitional unfolding of `pathDemand`. -/
lemma pathDemand_def (N : ReevrpNetwork n) (p : List (Fin (n + 2))) :
    pathDemand N p = (p.map N.demand).sum := rfl

@[simp, grind =] theorem pathDemand_nil (N : ReevrpNetwork n) : pathDemand N [] = 0 := rfl

@[simp, grind =] theorem pathDemand_cons (N : ReevrpNetwork n) (a : Fin (n + 2))
    (t : List (Fin (n + 2))) : pathDemand N (a :: t) = N.demand a + pathDemand N t := rfl

/-- Single-vertex path demand equals the node demand. -/
theorem pathDemand_singleton (N : ReevrpNetwork n) (a : Fin (n + 2)) :
    pathDemand N [a] = N.demand a := by simp

@[simp, grind =] theorem pathDemand_append (N : ReevrpNetwork n) (p₁ p₂ : List (Fin (n + 2))) :
    pathDemand N (p₁ ++ p₂) = pathDemand N p₁ + pathDemand N p₂ := by simp [pathDemand_def]

/-- Path demand is nonnegative whenever every node visited by `p` has nonnegative demand. -/
theorem pathDemand_nonneg (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hq : ∀ i ∈ p, 0 ≤ N.demand i) : 0 ≤ pathDemand N p := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rw [pathDemand_cons]
    exact add_nonneg (hq a List.mem_cons_self) (ih fun i hi ↦ hq i (List.mem_cons_of_mem a hi))

/-- Path demand is strictly positive whenever all visited nodes have nonnegative demand and at
least one visited node has strictly positive demand. -/
theorem pathDemand_pos_of_mem (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hq : ∀ i ∈ p, 0 ≤ N.demand i) {i : Fin (n + 2)} (hi : i ∈ p) (hpos : 0 < N.demand i) :
    0 < pathDemand N p := by
  induction p with
  | nil => simp at hi
  | cons a t ih =>
    rw [pathDemand_cons]
    rcases List.mem_cons.mp hi with rfl | hit
    · exact add_pos_of_pos_of_nonneg hpos
        (pathDemand_nonneg N fun x hx ↦ hq x (List.mem_cons_of_mem i hx))
    · exact add_pos_of_nonneg_of_pos (hq a List.mem_cons_self)
        (ih (fun x hx ↦ hq x (List.mem_cons_of_mem a hx)) hit)

/-- Path demand is monotone under sublists when all nodes of the larger list have nonnegative
demand. -/
theorem pathDemand_sublist (N : ReevrpNetwork n) {p₁ p₂ : List (Fin (n + 2))}
    (hsub : p₁.Sublist p₂) (hq : ∀ i ∈ p₂, 0 ≤ N.demand i) :
    pathDemand N p₁ ≤ pathDemand N p₂ := by
  induction hsub with
  | slnil => exact le_rfl
  | cons a h ih =>
    rw [pathDemand_cons]
    have ha : 0 ≤ N.demand a := hq a List.mem_cons_self
    linarith [ih fun i hi ↦ hq i (List.mem_cons_of_mem a hi)]
  | cons_cons a h ih =>
    rw [pathDemand_cons, pathDemand_cons]
    linarith [ih fun i hi ↦ hq i (List.mem_cons_of_mem a hi)]

private def listArcAccum {α : Type*} (w : α → α → ℝ) : List α → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => w a b + listArcAccum w (b :: t)

private lemma listArcAccum_append_cons {α : Type*} (w : α → α → ℝ) :
    ∀ (p₁ : List α) (x : α) (p₂ : List α),
      listArcAccum w (p₁ ++ x :: p₂) =
        listArcAccum w (p₁ ++ [x]) + listArcAccum w (x :: p₂)
  | [], x, p₂ => by simp [listArcAccum]
  | [a], x, p₂ => by simp [listArcAccum]
  | a :: b :: t, x, p₂ => by
    have ih := listArcAccum_append_cons w (b :: t) x p₂
    simp only [List.cons_append] at ih ⊢
    change w a b + listArcAccum w (b :: (t ++ x :: p₂)) =
      (w a b + listArcAccum w (b :: (t ++ [x]))) + listArcAccum w (x :: p₂)
    linarith [ih]

private lemma listArcAccum_append_singleton {α : Type*} (w : α → α → ℝ) :
    ∀ {p : List α} (hp : p ≠ []) (b : α),
      listArcAccum w (p ++ [b]) = listArcAccum w p + w (p.getLast hp) b
  | [], hp, _ => (hp rfl).elim
  | [a], _, b => by simp [listArcAccum]
  | a :: c :: t, _, b => by
    have ih := listArcAccum_append_singleton w (p := c :: t) (List.cons_ne_nil c t) b
    simp only [List.cons_append] at ih ⊢
    change w a c + listArcAccum w (c :: (t ++ [b])) =
      (w a c + listArcAccum w (c :: t)) + w ((c :: t).getLast (List.cons_ne_nil c t)) b
    linarith [ih]

private lemma listArcAccum_append {α : Type*} (w : α → α → ℝ) {p₁ p₂ : List α}
    (h₁ : p₁ ≠ []) (h₂ : p₂ ≠ []) :
    listArcAccum w (p₁ ++ p₂) =
      listArcAccum w p₁ + w (p₁.getLast h₁) (p₂.head h₂) + listArcAccum w p₂ := by
  cases p₂ with
  | nil => exact (h₂ rfl).elim
  | cons x t =>
    rw [listArcAccum_append_cons, listArcAccum_append_singleton w h₁ x]
    rfl

private lemma listArcAccum_take_add_drop {α : Type*} (w : α → α → ℝ) {p : List α} {i : ℕ}
    (hi : i < p.length) :
    listArcAccum w (p.take (i + 1)) + listArcAccum w (p.drop i) = listArcAccum w p := by
  have hdrop : p.drop i = p[i] :: p.drop (i + 1) := List.drop_eq_getElem_cons hi
  have htake : p.take (i + 1) = p.take i ++ [p[i]] := List.take_succ_eq_append_getElem hi
  have hp : p = p.take i ++ p[i] :: p.drop (i + 1) := by
    rw [← hdrop, List.take_append_drop]
  conv_rhs => rw [hp, listArcAccum_append_cons]
  rw [htake, hdrop]

private lemma listArcAccum_nonneg {α : Type*} {r : α → α → Prop} {w : α → α → ℝ} :
    ∀ {p : List α}, p.IsChain r → (∀ a b, r a b → 0 ≤ w a b) → 0 ≤ listArcAccum w p
  | [], _, _ => le_rfl
  | [_], _, _ => le_rfl
  | _ :: _ :: _, hp, hw =>
    add_nonneg (hw _ _ hp.rel) (listArcAccum_nonneg hp.tail hw)

private lemma listArcAccum_pos {α : Type*} {r : α → α → Prop} {w : α → α → ℝ} :
    ∀ {p : List α}, p.IsChain r → 2 ≤ p.length → (∀ a b, r a b → 0 < w a b) →
      0 < listArcAccum w p
  | [], _, hlen, _ => by simp at hlen
  | [_], _, hlen, _ => by simp at hlen
  | _ :: _ :: _, hp, _, hw =>
    add_pos_of_pos_of_nonneg (hw _ _ hp.rel)
      (listArcAccum_nonneg hp.tail fun a b hab ↦ (hw a b hab).le)

/-- Total travel distance `δ_p` along a vertex list `p`. -/
def pathDist (N : ReevrpNetwork n) : List (Fin (n + 2)) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => N.dist a b + pathDist N (b :: t)

private lemma pathDist_eq_listArcAccum (N : ReevrpNetwork n) :
    ∀ p : List (Fin (n + 2)), pathDist N p = listArcAccum N.dist p
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by rw [pathDist, listArcAccum, pathDist_eq_listArcAccum N (b :: t)]

@[simp, grind =] theorem pathDist_nil (N : ReevrpNetwork n) : pathDist N [] = 0 := rfl
@[simp, grind =] theorem pathDist_singleton (N : ReevrpNetwork n) (a : Fin (n + 2)) :
    pathDist N [a] = 0 := rfl
@[simp, grind =] theorem pathDist_cons_cons (N : ReevrpNetwork n) (a b : Fin (n + 2))
    (t : List (Fin (n + 2))) : pathDist N (a :: b :: t) = N.dist a b + pathDist N (b :: t) := rfl

/-- Splitting `pathDist` at a shared interior vertex `x`. -/
theorem pathDist_append_cons (N : ReevrpNetwork n) (p₁ : List (Fin (n + 2))) (x : Fin (n + 2))
    (p₂ : List (Fin (n + 2))) :
    pathDist N (p₁ ++ x :: p₂) = pathDist N (p₁ ++ [x]) + pathDist N (x :: p₂) := by
  simpa only [pathDist_eq_listArcAccum] using listArcAccum_append_cons N.dist p₁ x p₂

/-- Appending a single vertex `b` to a nonempty path adds the arc distance from the last vertex to
`b`. -/
theorem pathDist_append_singleton (N : ReevrpNetwork n) {p : List (Fin (n + 2))} (hp : p ≠ [])
    (b : Fin (n + 2)) : pathDist N (p ++ [b]) = pathDist N p + N.dist (p.getLast hp) b := by
  simpa only [pathDist_eq_listArcAccum] using listArcAccum_append_singleton N.dist hp b

/-- Splitting `pathDist` across the concatenation of two nonempty vertex lists. -/
theorem pathDist_append (N : ReevrpNetwork n) {p₁ p₂ : List (Fin (n + 2))} (h₁ : p₁ ≠ [])
    (h₂ : p₂ ≠ []) :
    pathDist N (p₁ ++ p₂) =
      pathDist N p₁ + N.dist (p₁.getLast h₁) (p₂.head h₂) + pathDist N p₂ := by
  simpa only [pathDist_eq_listArcAccum] using listArcAccum_append N.dist h₁ h₂

/-- Splitting `pathDist` at index `i < p.length` into prefix `p.take (i + 1)` and suffix
`p.drop i`. -/
theorem pathDist_take_add_drop (N : ReevrpNetwork n) {p : List (Fin (n + 2))} {i : ℕ}
    (hi : i < p.length) :
    pathDist N (p.take (i + 1)) + pathDist N (p.drop i) = pathDist N p := by
  simpa only [pathDist_eq_listArcAccum] using listArcAccum_take_add_drop N.dist hi

/-- `pathDist` is nonnegative along any adjacency chain when arc distances are nonnegative. -/
theorem pathDist_nonneg (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) (hd : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j) :
    0 ≤ pathDist N p := by
  rw [pathDist_eq_listArcAccum]; exact listArcAccum_nonneg hp hd

/-- `pathDist` is strictly positive along any adjacency chain with at least two vertices when arc
distances are strictly positive. -/
theorem pathDist_pos (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) (hlen : 2 ≤ p.length)
    (hd : ∀ i j, N.graph.Adj i j → 0 < N.dist i j) : 0 < pathDist N p := by
  rw [pathDist_eq_listArcAccum]; exact listArcAccum_pos hp hlen hd

/-- Total processing duration `τ_p` (sum of travel times `t_{v_i v_{i+1}}` and tail service times
`s_{v_i}`) along a vertex list `p`. -/
def pathDuration (N : ReevrpNetwork n) : List (Fin (n + 2)) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (N.travelTime a b + N.serviceTime a) + pathDuration N (b :: t)

private lemma pathDuration_eq_listArcAccum (N : ReevrpNetwork n) :
    ∀ p : List (Fin (n + 2)),
      pathDuration N p = listArcAccum (fun a b ↦ N.travelTime a b + N.serviceTime a) p
  | [] => rfl
  | [_] => rfl
  | a :: b :: t => by rw [pathDuration, listArcAccum, pathDuration_eq_listArcAccum N (b :: t)]

@[simp, grind =] theorem pathDuration_nil (N : ReevrpNetwork n) : pathDuration N [] = 0 := rfl
@[simp, grind =] theorem pathDuration_singleton (N : ReevrpNetwork n) (a : Fin (n + 2)) :
    pathDuration N [a] = 0 := rfl
@[simp, grind =] theorem pathDuration_cons_cons (N : ReevrpNetwork n) (a b : Fin (n + 2))
    (t : List (Fin (n + 2))) :
    pathDuration N (a :: b :: t) =
      (N.travelTime a b + N.serviceTime a) + pathDuration N (b :: t) := rfl

/-- Splitting `pathDuration` at a shared interior vertex `x`. -/
theorem pathDuration_append_cons (N : ReevrpNetwork n) (p₁ : List (Fin (n + 2)))
    (x : Fin (n + 2)) (p₂ : List (Fin (n + 2))) :
    pathDuration N (p₁ ++ x :: p₂) = pathDuration N (p₁ ++ [x]) + pathDuration N (x :: p₂) := by
  simpa only [pathDuration_eq_listArcAccum] using
    listArcAccum_append_cons (fun a b ↦ N.travelTime a b + N.serviceTime a) p₁ x p₂

/-- Appending a single vertex `b` to a nonempty path adds `travelTime + serviceTime` at the last
vertex. -/
theorem pathDuration_append_singleton (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p ≠ []) (b : Fin (n + 2)) :
    pathDuration N (p ++ [b]) =
      pathDuration N p + (N.travelTime (p.getLast hp) b + N.serviceTime (p.getLast hp)) := by
  simpa only [pathDuration_eq_listArcAccum] using
    listArcAccum_append_singleton (fun a b ↦ N.travelTime a b + N.serviceTime a) hp b

/-- Splitting `pathDuration` across the concatenation of two nonempty vertex lists. -/
theorem pathDuration_append (N : ReevrpNetwork n) {p₁ p₂ : List (Fin (n + 2))} (h₁ : p₁ ≠ [])
    (h₂ : p₂ ≠ []) :
    pathDuration N (p₁ ++ p₂) =
      pathDuration N p₁ + (N.travelTime (p₁.getLast h₁) (p₂.head h₂) +
        N.serviceTime (p₁.getLast h₁)) + pathDuration N p₂ := by
  simpa only [pathDuration_eq_listArcAccum] using
    listArcAccum_append (fun a b ↦ N.travelTime a b + N.serviceTime a) h₁ h₂

/-- Splitting `pathDuration` at index `i < p.length` into prefix `p.take (i + 1)` and suffix
`p.drop i`. -/
theorem pathDuration_take_add_drop (N : ReevrpNetwork n) {p : List (Fin (n + 2))} {i : ℕ}
    (hi : i < p.length) :
    pathDuration N (p.take (i + 1)) + pathDuration N (p.drop i) = pathDuration N p := by
  simpa only [pathDuration_eq_listArcAccum] using
    listArcAccum_take_add_drop (fun a b ↦ N.travelTime a b + N.serviceTime a) hi

/-- `pathDuration` is nonnegative along any adjacency chain when arc travel times and node
service times are nonnegative. -/
theorem pathDuration_nonneg (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) (ht : ∀ i j, N.graph.Adj i j → 0 ≤ N.travelTime i j)
    (hs : ∀ i, 0 ≤ N.serviceTime i) : 0 ≤ pathDuration N p := by
  rw [pathDuration_eq_listArcAccum]
  exact listArcAccum_nonneg hp fun a b hab ↦ add_nonneg (ht a b hab) (hs a)

/-- `pathDuration` is strictly positive along any adjacency chain with at least two vertices when
arc travel times are strictly positive and node service times are nonnegative. -/
theorem pathDuration_pos (N : ReevrpNetwork n) {p : List (Fin (n + 2))}
    (hp : p.IsChain N.graph.Adj) (hlen : 2 ≤ p.length)
    (ht : ∀ i j, N.graph.Adj i j → 0 < N.travelTime i j) (hs : ∀ i, 0 ≤ N.serviceTime i) :
    0 < pathDuration N p := by
  rw [pathDuration_eq_listArcAccum]
  exact listArcAccum_pos hp hlen fun a b hab ↦ add_pos_of_pos_of_nonneg (ht a b hab) (hs a)

end PathAccumulations

/-! ### Triangle inequalities and shortest-path metric bridge -/

section TriangleAndShortestPath

variable {n : ℕ}

/-- Three-arc triangle inequality for `N.dist` (Section 4.1):
`d_{ik} ≤ d_{ij} + d_{jk}` whenever `(i, j)`, `(j, k)`, and `(i, k)` are arcs of `N.graph`. -/
def ReevrpNetwork.HasArcTriangleIneq (N : ReevrpNetwork n) : Prop :=
  ∀ ⦃i j k : Fin (n + 2)⦄,
    N.graph.Adj i j → N.graph.Adj j k → N.graph.Adj i k → N.dist i k ≤ N.dist i j + N.dist j k

/-- Definitional unfolding of `ReevrpNetwork.HasArcTriangleIneq`. -/
lemma ReevrpNetwork.hasArcTriangleIneq_def (N : ReevrpNetwork n) : N.HasArcTriangleIneq =
    ∀ ⦃i j k : Fin (n + 2)⦄, N.graph.Adj i j → N.graph.Adj j k → N.graph.Adj i k →
      N.dist i k ≤ N.dist i j + N.dist j k := rfl

@[simp, grind =] theorem ReevrpNetwork.hasArcTriangleIneq_iff {N : ReevrpNetwork n} :
    N.HasArcTriangleIneq ↔ ∀ ⦃i j k : Fin (n + 2)⦄,
      N.graph.Adj i j → N.graph.Adj j k → N.graph.Adj i k →
        N.dist i k ≤ N.dist i j + N.dist j k := Iff.rfl

/-- Path-level triangle inequality for `N.dist`: any walk `p` in `N.graph` from `u` to `w` has
length at least `N.dist u w` whenever `(u, w)` is an arc of `N.graph`. -/
def ReevrpNetwork.HasPathTriangleIneq (N : ReevrpNetwork n) : Prop :=
  ∀ ⦃p : List (Fin (n + 2))⦄ ⦃u w : Fin (n + 2)⦄,
    p.IsChain N.graph.Adj → p.head? = some u → p.getLast? = some w → N.graph.Adj u w →
      N.dist u w ≤ pathDist N p

/-- Definitional unfolding of `ReevrpNetwork.HasPathTriangleIneq`. -/
lemma ReevrpNetwork.hasPathTriangleIneq_def (N : ReevrpNetwork n) : N.HasPathTriangleIneq =
    ∀ ⦃p : List (Fin (n + 2))⦄ ⦃u w : Fin (n + 2)⦄,
      p.IsChain N.graph.Adj → p.head? = some u → p.getLast? = some w → N.graph.Adj u w →
        N.dist u w ≤ pathDist N p := rfl

@[simp, grind =] theorem ReevrpNetwork.hasPathTriangleIneq_iff {N : ReevrpNetwork n} :
    N.HasPathTriangleIneq ↔ ∀ ⦃p : List (Fin (n + 2))⦄ ⦃u w : Fin (n + 2)⦄,
      p.IsChain N.graph.Adj → p.head? = some u → p.getLast? = some w → N.graph.Adj u w →
        N.dist u w ≤ pathDist N p := Iff.rfl

/-- The path triangle inequality immediately implies the three-arc triangle inequality. -/
theorem ReevrpNetwork.HasPathTriangleIneq.hasArcTriangleIneq {N : ReevrpNetwork n}
    (h : N.HasPathTriangleIneq) : N.HasArcTriangleIneq := by
  intro i j k hij hjk hik
  simpa using h (.cons_cons hij (.cons_cons hjk (.singleton k))) rfl rfl hik

/-- On `completeReevrpGraph n` with nonnegative arc distances, the three-arc triangle inequality
implies the full path triangle inequality. Notice that even when a shortcut `(u, v₂)` hits the
forbidden arc `(originDepot n, destDepot n)`, the triple `(v₁, v₂, v₃)` admits a valid shortcut
`(v₁, v₃)`. -/
theorem ReevrpNetwork.HasArcTriangleIneq.hasPathTriangleIneq_of_eq_complete
    {N : ReevrpNetwork n} (htri : N.HasArcTriangleIneq)
    (hgraph : N.graph = completeReevrpGraph n)
    (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j) :
    N.HasPathTriangleIneq := by
  intro p u w hp hu hw huw
  induction hlen : p.length using Nat.strong_induction_on generalizing p u w with
  | _ m ih =>
    rcases p with _ | ⟨a, _ | ⟨v₁, _ | ⟨v₂, t⟩⟩⟩
    · simp at hu
    · simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hu hw
      exact absurd (hgraph ▸ huw) ((completeReevrpGraph_isLoopless n) a)
    · simp only [List.head?_cons, Option.some.injEq] at hu
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hw
      subst hu hw
      simp
    · simp only [List.head?_cons, Option.some.injEq] at hu
      subst hu
      have huv₁ : N.graph.Adj a v₁ := hp.rel
      have hv₁v₂ : N.graph.Adj v₁ v₂ := hp.tail.rel
      have hchain2 : (v₂ :: t).IsChain N.graph.Adj := hp.tail.tail
      have hlast2 : (v₂ :: t).getLast? = some w := by
        simpa [List.getLast?_cons_cons] using hw
      by_cases hav₂ : a = v₂
      · subst hav₂
        have hih := ih (a :: t).length (by simp [← hlen]) hchain2 rfl hlast2 huw rfl
        have h01 : 0 ≤ N.dist a v₁ := hdist a v₁ huv₁
        have h12 : 0 ≤ N.dist v₁ a := hdist v₁ a hv₁v₂
        simp only [pathDist_cons_cons] at hih ⊢; linarith
      · by_cases hod : a = originDepot n ∧ v₂ = destDepot n
        · rcases t with _ | ⟨v₃, t'⟩
          · simp only [List.getLast?_singleton, Option.some.injEq] at hlast2
            exact absurd ⟨hod.1, hlast2 ▸ hod.2⟩ (completeReevrpGraph_adj.mp (hgraph ▸ huw)).2
          · have hv₂v₃ : N.graph.Adj v₂ v₃ := hchain2.rel
            have hchain3 : (v₃ :: t').IsChain N.graph.Adj := hchain2.tail
            have hv₁_ne_orig : v₁ ≠ originDepot n := fun h ↦
              (completeReevrpGraph_adj.mp (hgraph ▸ huv₁)).1 (hod.1.trans h.symm)
            by_cases hv₁v₃ : v₁ = v₃
            · subst hv₁v₃
              have hlast' : (a :: v₁ :: t').getLast? = some w := by
                rw [List.getLast?_cons_cons]; simpa [List.getLast?_cons_cons] using hlast2
              have hih := ih (a :: v₁ :: t').length (by simp [← hlen])
                (.cons_cons huv₁ hchain3) rfl hlast' huw rfl
              have h12 : 0 ≤ N.dist v₁ v₂ := hdist v₁ v₂ hv₁v₂
              have h23 : 0 ≤ N.dist v₂ v₁ := hdist v₂ v₁ hv₂v₃
              simp only [pathDist_cons_cons] at hih ⊢; linarith
            · have hv₁v₃_adj : N.graph.Adj v₁ v₃ := by
                rw [hgraph, completeReevrpGraph_adj]; exact ⟨hv₁v₃, fun h ↦ hv₁_ne_orig h.1⟩
              have htri13 := htri hv₁v₂ hv₂v₃ hv₁v₃_adj
              have hlast' : (a :: v₁ :: v₃ :: t').getLast? = some w := by
                simpa [List.getLast?_cons_cons] using hlast2
              have hih := ih (a :: v₁ :: v₃ :: t').length (by simp [← hlen])
                (.cons_cons huv₁ (.cons_cons hv₁v₃_adj hchain3)) rfl hlast' huw rfl
              simp only [pathDist_cons_cons] at hih ⊢; linarith
        · have hav₂_adj : N.graph.Adj a v₂ := by
            rw [hgraph, completeReevrpGraph_adj]; exact ⟨hav₂, hod⟩
          have htri02 := htri huv₁ hv₁v₂ hav₂_adj
          have hlast' : (a :: v₂ :: t).getLast? = some w := by
            simpa [List.getLast?_cons_cons] using hlast2
          have hih := ih (a :: v₂ :: t).length (by simp [← hlen])
            (.cons_cons hav₂_adj hchain2) rfl hlast' huw rfl
          simp only [pathDist_cons_cons] at hih ⊢; linarith

/-- Quiver `addWeight` of `N.dist` along an `ArrowWalk` of `N.graph.AdjHom` equals `pathDist N`
evaluated on its vertex list. -/
theorem addWeight_dist_eq_pathDist (N : ReevrpNetwork n) {s t : Fin (n + 2)}
    (q : TauCeti.ArrowWalk N.graph.AdjHom s t) :
    @Quiver.Path.addWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ (fun {a b} _ ↦ N.dist a b) s t q =
      pathDist N (@Quiver.Path.vertices (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s t q) := by
  induction q with
  | nil => simp
  | @cons x y q e ih =>
    have hne : (@Quiver.Path.vertices (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s x q) ≠ [] :=
      @Quiver.Path.vertices_ne_nil (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s x q
    have hlast : (@Quiver.Path.vertices (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s x q).getLast hne = x :=
      @Quiver.Path.vertices_getLast (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s x q hne
    rw [@Quiver.Path.addWeight_cons (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _ s x y q e,
      @Quiver.Path.vertices_cons (Fin (n + 2)) ⟨N.graph.AdjHom⟩ s x y q e,
      List.concat_eq_append, pathDist_append_singleton N hne y, hlast, ih]

/-- Via `Digraph.arrowWalkEquiv`, any adjacency chain `l` from `s` to `t` has `pathDist N l.1`
equal to the quiver `addWeight` of `(Digraph.arrowWalkEquiv N.graph s t).symm l`. -/
theorem addWeight_arrowWalkEquiv_symm_dist (N : ReevrpNetwork n) {s t : Fin (n + 2)}
    (l : {l : List (Fin (n + 2)) //
      l.IsChain N.graph.Adj ∧ l.head? = some s ∧ l.getLast? = some t}) :
    @Quiver.Path.addWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ (fun {a b} _ ↦ N.dist a b) s t
        ((Digraph.arrowWalkEquiv N.graph s t).symm l) = pathDist N l.1 := by
  rw [addWeight_dist_eq_pathDist]
  congr 1
  exact Digraph.vertices_arrowWalkEquiv_symm_apply l

/-- Nonnegative arc distances on `N.graph` induce a conservative quiver weight on
`N.graph.AdjHom`. -/
theorem isConservativeWeight_dist_of_nonneg (N : ReevrpNetwork n)
    (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j) :
    @Quiver.IsConservativeWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
      (fun {a b} _ ↦ N.dist a b) :=
  @Quiver.isConservativeWeight_of_nonneg (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _ _
    (fun {a b} _ ↦ N.dist a b) (fun {a b} e ↦ hdist a b e.down)

/-- Every well-formed REEVRP network induces a conservative quiver weight on `N.graph.AdjHom`. -/
theorem ReevrpNetwork.IsWellFormed.isConservativeWeight_dist {N : ReevrpNetwork n}
    (hN : N.IsWellFormed) :
    @Quiver.IsConservativeWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
      (fun {a b} _ ↦ N.dist a b) :=
  isConservativeWeight_dist_of_nonneg N fun _ _ hij ↦ hN.dist_nonneg hij

/-- **Shortest-path metric bridge**: if `N.dist` is conservative on `N.graph.AdjHom` and every arc
`(u, w)` satisfies `N.dist u w ≤ shortestPathDist ... u w` (for example, when `N.dist` arises
from shortest paths on a road network), then `N.HasPathTriangleIneq` holds. -/
theorem hasPathTriangleIneq_of_le_shortestPathDist (N : ReevrpNetwork n)
    (hcons : @Quiver.IsConservativeWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
      (fun {a b} _ ↦ N.dist a b))
    (hsp : ∀ u w, N.graph.Adj u w →
      ((N.dist u w : ℝ) : WithTop ℝ) ≤
        @Quiver.shortestPathDist (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
          (fun {a b} _ ↦ N.dist a b) u w) :
    N.HasPathTriangleIneq := by
  intro p u w hp hu hw huw
  let l : {l : List (Fin (n + 2)) //
      l.IsChain N.graph.Adj ∧ l.head? = some u ∧ l.getLast? = some w} :=
    ⟨p, hp, hu, hw⟩
  let q : TauCeti.ArrowWalk N.graph.AdjHom u w := (Digraph.arrowWalkEquiv N.graph u w).symm l
  have hle : ((N.dist u w : ℝ) : WithTop ℝ) ≤
      ((@Quiver.Path.addWeight (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _
        (fun {a b} _ ↦ N.dist a b) u w q : ℝ) : WithTop ℝ) :=
    (hsp u w huw).trans (@Quiver.IsConservativeWeight.shortestPathDist_le_addWeight
      (Fin (n + 2)) ⟨N.graph.AdjHom⟩ (fun u v ↦ @Finite.of_subsingleton (N.graph.AdjHom u v) _)
      ℝ _ _ _ (fun {a b} _ ↦ N.dist a b) inferInstance hcons u w q)
  rw [addWeight_arrowWalkEquiv_symm_dist N l] at hle
  exact WithTop.coe_le_coe.mp hle

/-- Specialization of `hasPathTriangleIneq_of_le_shortestPathDist` under nonnegative arc
distances. -/
theorem hasPathTriangleIneq_of_nonneg_of_le_shortestPathDist (N : ReevrpNetwork n)
    (hdist : ∀ i j, N.graph.Adj i j → 0 ≤ N.dist i j)
    (hsp : ∀ u w, N.graph.Adj u w →
      ((N.dist u w : ℝ) : WithTop ℝ) ≤
        @Quiver.shortestPathDist (Fin (n + 2)) ⟨N.graph.AdjHom⟩ ℝ _ _
          (fun {a b} _ ↦ N.dist a b) u w) :
    N.HasPathTriangleIneq :=
  hasPathTriangleIneq_of_le_shortestPathDist N (isConservativeWeight_dist_of_nonneg N hdist) hsp

end TriangleAndShortestPath

/-! ### Section 6.1 calibration, Chicago baseline parameters, and non-degenerate witness -/

section ChicagoCalibration

/-- Per-mile operating cost `c_0 = c_D / μ_D` of diesel-powered conventional vehicles. -/
noncomputable def cvCostPerMile (dieselPrice fuelEconomy : ℝ) : ℝ := dieselPrice / fuelEconomy

/-- Definitional unfolding of `cvCostPerMile`. -/
lemma cvCostPerMile_def (dieselPrice fuelEconomy : ℝ) :
    cvCostPerMile dieselPrice fuelEconomy = dieselPrice / fuelEconomy := rfl

/-- Per-mile operating cost `c_e = c_E * μ_E` of REEVs in EV mode. -/
def evCostPerMile (elecPrice elecRate : ℝ) : ℝ := elecPrice * elecRate

/-- Definitional unfolding of `evCostPerMile`. -/
lemma evCostPerMile_def (elecPrice elecRate : ℝ) :
    evCostPerMile elecPrice elecRate = elecPrice * elecRate := rfl

/-- Per-mile operating cost `c_g = c_G / μ_G` of REEVs in CNG charge-sustaining mode. -/
noncomputable def cngCostPerMile (cngPrice cngEconomy : ℝ) : ℝ := cngPrice / cngEconomy

/-- Definitional unfolding of `cngCostPerMile`. -/
lemma cngCostPerMile_def (cngPrice cngEconomy : ℝ) :
    cngCostPerMile cngPrice cngEconomy = cngPrice / cngEconomy := rfl

/-- General ordering `c_e < c_g ≤ c_0` of calibrated per-mile operating costs under positive
fuel-economy denominators. -/
theorem costPerMile_lt_of_pos {elecPrice elecRate cngPrice cngEconomy dieselPrice dieselEconomy : ℝ}
    (hcng : 0 < cngEconomy) (hdiesel : 0 < dieselEconomy)
    (hev : elecPrice * elecRate * cngEconomy < cngPrice)
    (hcv : cngPrice * dieselEconomy ≤ dieselPrice * cngEconomy) :
    evCostPerMile elecPrice elecRate < cngCostPerMile cngPrice cngEconomy ∧
      cngCostPerMile cngPrice cngEconomy ≤ cvCostPerMile dieselPrice dieselEconomy := by
  rw [evCostPerMile_def, cngCostPerMile_def, cvCostPerMile_def]
  exact ⟨(lt_div_iff₀ hcng).mpr hev, (div_le_div_iff₀ hcng hdiesel).mpr hcv⟩

/-- Baseline Chicago diesel price `c_D = 3.36` USD/gallon (Section 6.1). -/
def chicagoDieselPrice : ℝ := 3.36
/-- Baseline Chicago CV diesel fuel economy `μ_D = 9.0` MPG (Section 6.1). -/
def chicagoDieselEconomy : ℝ := 9.0
/-- Baseline Chicago electricity price `c_E = 0.099` USD/kWh (`9.90` ¢/kWh, Section 6.1). -/
def chicagoElecPrice : ℝ := 0.099
/-- Baseline Chicago REEV electricity consumption rate `μ_E = 1.14` kWh/mile (Section 6.1). -/
def chicagoElecRate : ℝ := 1.14
/-- Baseline Chicago CNG price `c_G = 2.22` USD/GGE (Section 6.1). -/
def chicagoCngPrice : ℝ := 2.22
/-- Baseline Chicago REEV CNG-mode fuel economy `μ_G = 10.1` MPGe (Section 6.1). -/
def chicagoCngEconomy : ℝ := 10.1
/-- Baseline Chicago REEV all-electric range `D_E = 33` miles (Section 6.1). -/
def chicagoEvRange : ℝ := 33
/-- Baseline Chicago pure-BEV comparison range `D_E = 150` miles (Section 6.1). -/
def chicagoBevRange : ℝ := 150
/-- Baseline Chicago vehicle capacity `Q = 120` packages (Section 6.1). -/
def chicagoCapacity : ℝ := 120
/-- Baseline Chicago driver work-hour limit `T = 10` hours (Section 6.1). -/
def chicagoMaxWorkTime : ℝ := 10
/-- Baseline Chicago per-customer package drop service time `σ = 4` minutes in hours. -/
noncomputable def chicagoServiceTimePerCustomer : ℝ := 4 / 60
/-- Baseline Chicago hybrid vehicle count `m_{k_h} = 25` per depot (Section 6.1). -/
def chicagoHybridFleet : ℕ := 25

/-- In the Chicago Section 6.1 calibration, EV per-mile cost is strictly less than CNG per-mile
cost, which is strictly less than CV diesel per-mile cost. -/
theorem chicago_costPerMile_lt :
    evCostPerMile chicagoElecPrice chicagoElecRate <
        cngCostPerMile chicagoCngPrice chicagoCngEconomy ∧
      cngCostPerMile chicagoCngPrice chicagoCngEconomy <
        cvCostPerMile chicagoDieselPrice chicagoDieselEconomy := by
  norm_num [evCostPerMile_def, cngCostPerMile_def, cvCostPerMile_def,
    chicagoElecPrice, chicagoElecRate, chicagoCngPrice, chicagoCngEconomy,
    chicagoDieselPrice, chicagoDieselEconomy]

/-- Concrete non-degenerate 4-customer REEVRP network on `completeReevrpGraph 4` with
Chicago-calibrated per-mile costs, heterogeneous customer demands, positive arc travel times at
30 mph, and Manhattan-metric distances. -/
noncomputable def baselineDemoNetwork : ReevrpNetwork 4 :=
  let coord : Fin 6 → ℝ × ℝ
    | ⟨0, _⟩ => (0, 0)
    | ⟨1, _⟩ => (6, 2)
    | ⟨2, _⟩ => (12, 6)
    | ⟨3, _⟩ => (15, 11)
    | ⟨4, _⟩ => (8, 14)
    | ⟨5, _⟩ => (1, 0)
  let demandFn : Fin 6 → ℝ
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 10
    | ⟨2, _⟩ => 15
    | ⟨3, _⟩ => 20
    | ⟨4, _⟩ => 12
    | ⟨5, _⟩ => 0
  let distFn : Fin 6 → Fin 6 → ℝ := fun i j ↦
    |(coord i).1 - (coord j).1| + |(coord i).2 - (coord j).2|
  { graph := completeReevrpGraph 4
    demand := demandFn
    serviceTime := fun i ↦ demandFn i * chicagoServiceTimePerCustomer
    travelTime := fun i j ↦ distFn i j / 30
    dist := distFn
    fleetAvail := fun | .hybrid => chicagoHybridFleet | .conventional => chicagoHybridFleet
    capacity := chicagoCapacity
    maxWorkTime := chicagoMaxWorkTime
    evRange := chicagoEvRange
    costEV := evCostPerMile chicagoElecPrice chicagoElecRate
    costNonEV := cngCostPerMile chicagoCngPrice chicagoCngEconomy
    costCV := cvCostPerMile chicagoDieselPrice chicagoDieselEconomy }

@[simp] lemma baselineDemoNetwork_fleetAvail_hybrid :
    baselineDemoNetwork.fleetAvail .hybrid = 25 := rfl

@[simp] lemma baselineDemoNetwork_fleetAvail_conventional :
    baselineDemoNetwork.fleetAvail .conventional = 25 := rfl

private lemma baselineDemoDist_pos_of_ne {i j : Fin 6} (hij : i ≠ j) :
    0 < baselineDemoNetwork.dist i j := by
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [baselineDemoNetwork]

/-- `baselineDemoNetwork` satisfies every standing well-formedness condition of `IsWellFormed`. -/
theorem baselineDemoNetwork_isWellFormed : baselineDemoNetwork.IsWellFormed := by
  refine ⟨completeReevrpGraph_isLoopless 4, fun h ↦ h.2 ⟨rfl, rfl⟩, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, chicago_costPerMile_lt.1, chicago_costPerMile_lt.2.le⟩
  · intro i hi
    have hne0 : i ≠ originDepot 4 := (mem_customerNodes_iff.mp hi).1
    have hne5 : i ≠ destDepot 4 := (mem_customerNodes_iff.mp hi).2
    fin_cases i
    · exact absurd rfl hne0
    all_goals first | exact absurd rfl hne5 | norm_num [baselineDemoNetwork]
  · norm_num [baselineDemoNetwork, destDepot_def, Fin.last]
  · intro i; fin_cases i <;> norm_num [baselineDemoNetwork, chicagoServiceTimePerCustomer]
  · norm_num [baselineDemoNetwork, originDepot_def]
  · norm_num [baselineDemoNetwork, destDepot_def, Fin.last]
  · intro i j hij
    have hd : 0 < baselineDemoNetwork.dist i j := baselineDemoDist_pos_of_ne hij.1
    exact ⟨div_pos hd (by norm_num), hd⟩
  · norm_num [baselineDemoNetwork, chicagoCapacity]
  · norm_num [baselineDemoNetwork, chicagoMaxWorkTime]
  · norm_num [baselineDemoNetwork, chicagoEvRange]

/-- `baselineDemoNetwork` satisfies the three-arc triangle inequality. -/
theorem baselineDemoNetwork_hasArcTriangleIneq : baselineDemoNetwork.HasArcTriangleIneq := by
  intro i j k _ _ _
  dsimp [baselineDemoNetwork]
  rw [add_add_add_comm]
  exact add_le_add (abs_sub_le _ _ _) (abs_sub_le _ _ _)

/-- `baselineDemoNetwork` satisfies the full path triangle inequality. -/
theorem baselineDemoNetwork_hasPathTriangleIneq : baselineDemoNetwork.HasPathTriangleIneq :=
  baselineDemoNetwork_hasArcTriangleIneq.hasPathTriangleIneq_of_eq_complete rfl
    fun _ _ h ↦ baselineDemoNetwork_isWellFormed.dist_nonneg h

end ChicagoCalibration

end Papers.arxiv_2112_12769
