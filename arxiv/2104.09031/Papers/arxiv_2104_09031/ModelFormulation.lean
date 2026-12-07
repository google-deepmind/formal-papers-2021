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

public import Papers.arxiv_2104_09031.Defs

/-!
# MMIRP Model Formulation, Flow Conservation, and Structural Properties (`arXiv:2104.09031v2`)

Structural theorems, flow-conservation identities, capacity bounds, Gavish–Graves subtour
connectivity results, and concrete counterexamples for the Multi-product Multi-period Inventory
Routing Problem (MMIRP) formulation of Mahjoob, Fazeli, Milanlouei, and Tavassoli
(`arXiv:2104.09031v2`).

## Main declarations (`namespace Papers.arxiv_2104_09031`)

- **Global flow conservation and horizon balance**:
  `sum_netVehicleDelivery_eq_zero`,
  `sum_netNodeDelivery_eq_zero`,
  `supplier_netVehicleOutflow_eq_sum_customer_netVehicleDelivery`,
  `supplier_netOutflow_eq_sum_customer_netDelivery`,
  `sum_horizon_netNodeDelivery_eq`,
  `sum_demand_sub_initInventory_le_sum_netNodeDelivery`,
  `weighted_netDelivery_le_sum_vehicleCap`.
- **All-node flow and inventory balance obstructions (``, ``)**:
  `netVehicleDelivery_eq_zero_of_isAllNodeFlowNonneg`,
  `not_exists_isLiteralFeasibleMILP_of_initInventory_lt_sum_demand`,
  `not_exists_isLiteralFeasibleMILP_explanatoryExample`,
  `sum_allNode_endInventory_eq`,
  `sum_allNode_demand_le_initInventory_of_nonneg`.
- **Gavish–Graves subtour connectivity, counterexamples, and optimality pruning**:
  `activeArc`, `activeArc_def`,
  `activeArc_iff`,
  `reachable_from_supplier_of_pos_netVehicleDelivery`,
  `reachable_to_supplier_of_reachable_from_supplier`,
  `exists_customer_subtour_isNonSplitFeasibleMILP_explanatoryExample`,
  `pruneUnreachableRoutes`,
  `pruneUnreachableRoutes_isLPFeasible`,
  `pruneUnreachableRoutes_isFeasibleMILP`,
  `pruneUnreachableRoutes_isNonSplitFeasibleMILP`,
  `mmirpObjective_pruneUnreachableRoutes_lt`,
  `exists_strictly_smaller_objective_of_disconnected_arc`,
  `reachable_from_supplier_of_isMin_mmirpObjective`,
  `reachable_from_supplier_of_isMin_mmirpObjective_nonSplit`.
- **Per-vehicle out-degree versus fleet-wide non-split routing (``)**:
  `exists_split_visit_isFeasibleMILP_explanatoryExample`,
  `isOutDegreeBounded_customer_of_isNonSplitRouted`,
  `subsingleton_activeVehicle_customer_of_isNonSplitRouted`.
- **LP relaxation lower bound**:
  `le_mmirpObjective_of_lpLowerBound`,
  `le_mmirpObjective_of_lpLowerBound_nonSplit`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2104.09031v2`):
Section 2 (``, ``), Section 3.1.2 (``), and
Section 4 (``).

## Formalization Notes

Statement discrepancies analyzed on `arXiv:2104.09031v2` Section 2.3 (``):

1. **All-node quantifier in ``**: quantifying net weighted inflow nonnegativity over
   $\bar{I}$ (including supplier `none`) forces every net commodity delivery to vanish
   (`netVehicleDelivery_eq_zero_of_isAllNodeFlowNonneg`), making `IsLiteralFeasibleMILP`
   infeasible on `explanatoryExampleInst` (`not_exists_isLiteralFeasibleMILP_explanatoryExample`).
2. **All-node quantifier in ``**: extending inventory balance over $\bar{I}$ forces
   total end-of-horizon inventory across $\bar{I}$ to equal initial stock minus cumulative demand
   (`sum_allNode_endInventory_eq`), requiring cumulative demand not to exceed initial stock under
   nonnegative end inventories (`sum_allNode_demand_le_initInventory_of_nonneg`).
3. **Zero-delivery subtours under ``**: positive deliveries require supplier
   reachability (`reachable_from_supplier_of_pos_netVehicleDelivery`), while zero-load customer
   subtours remain feasible (`exists_customer_subtour_isNonSplitFeasibleMILP_explanatoryExample`)
   and are eliminated at optimality when edge travel costs are positive
   (`reachable_from_supplier_of_isMin_mmirpObjective`).
4. **Per-vehicle versus fleet-wide non-split routing (``)**: per-vehicle out-degree
   bounds allow split customer visits (`exists_split_visit_isFeasibleMILP_explanatoryExample`),
   whereas `IsNonSplitRouted` ensures unique active vehicle visits
   (`subsingleton_activeVehicle_customer_of_isNonSplitRouted`).
-/

@[expose] public section

namespace Papers.arxiv_2104_09031

/-! ### Global flow conservation, horizon balance, and capacity bounds -/

section FlowAndInventoryBalance

variable {I P V : Type*} {H : ℕ}

private lemma sum_fin_succ_sub_castSucc (f : Fin (H + 1) → ℝ) :
    ∑ t : Fin H, (f t.succ - f t.castSucc) = f (Fin.last H) - f 0 := by
  induction H with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have ih' := ih (fun k ↦ f k.castSucc)
    have hcongr : ∑ t : Fin n, (f t.castSucc.succ - f t.castSucc.castSucc) =
        ∑ t : Fin n, (f t.succ.castSucc - f t.castSucc.castSucc) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [Fin.succ_castSucc]
    rw [hcongr, ih', Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma sum_filter_sub_eq_cut {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (f : α → α → ℝ) :
    (∑ u ∈ S, ∑ j : α, f j u) - (∑ u ∈ S, ∑ k : α, f u k) =
      (∑ u ∈ S, ∑ j ∈ Sᶜ, f j u) - (∑ u ∈ S, ∑ k ∈ Sᶜ, f u k) := by
  have h1 : ∑ u ∈ S, ∑ j : α, f j u =
      (∑ u ∈ S, ∑ j ∈ S, f j u) + ∑ u ∈ S, ∑ j ∈ Sᶜ, f j u := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_sum_compl S (fun j ↦ f j u)).symm
  have h2 : ∑ u ∈ S, ∑ k : α, f u k =
      (∑ u ∈ S, ∑ k ∈ S, f u k) + ∑ u ∈ S, ∑ k ∈ Sᶜ, f u k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_add_sum_compl S (fun k ↦ f u k)).symm
  have hdiag : ∑ u ∈ S, ∑ j ∈ S, f j u = ∑ u ∈ S, ∑ k ∈ S, f u k := Finset.sum_comm
  linarith

/-- For each vehicle `v`, period `t`, and product `p`, net vehicle deliveries sum to zero over
all network nodes `Option I`. -/
theorem sum_netVehicleDelivery_eq_zero [Fintype I] (sol : MMIRPSolution I P V H)
    (v : V) (t : Fin H) (p : P) :
    ∑ u : Option I, netVehicleDelivery sol v t p u = 0 := by
  simp_rw [netVehicleDelivery_apply]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.univ), sub_self]

/-- For each period `t` and product `p`, fleet-wide net deliveries sum to zero over all network
nodes `Option I`. -/
theorem sum_netNodeDelivery_eq_zero [Fintype I] [Fintype V] (sol : MMIRPSolution I P V H)
    (t : Fin H) (p : P) :
    ∑ u : Option I, netNodeDelivery sol t p u = 0 := by
  simp_rw [netNodeDelivery_apply]
  rw [Finset.sum_comm]
  simp_rw [sum_netVehicleDelivery_eq_zero, Finset.sum_const_zero]

/-- Per-vehicle net outflow from the supplier `none` equals the total net delivery of product `p`
to all customers `i : I` by vehicle `v` in period `t`. -/
theorem supplier_netVehicleOutflow_eq_sum_customer_netVehicleDelivery [Fintype I]
    (sol : MMIRPSolution I P V H) (v : V) (t : Fin H) (p : P) :
    -netVehicleDelivery sol v t p none = ∑ i : I, netVehicleDelivery sol v t p (some i) := by
  have h := sum_netVehicleDelivery_eq_zero sol v t p
  rw [Fintype.sum_option] at h
  linarith

/-- Fleet-wide net outflow from the supplier `none` equals the total net delivery of product `p`
to all customers `i : I` in period `t`. -/
theorem supplier_netOutflow_eq_sum_customer_netDelivery [Fintype I] [Fintype V]
    (sol : MMIRPSolution I P V H) (t : Fin H) (p : P) :
    -netNodeDelivery sol t p none = ∑ i : I, netNodeDelivery sol t p (some i) := by
  have h := sum_netNodeDelivery_eq_zero sol t p
  rw [Fintype.sum_option] at h
  linarith

/-- Under `IsInventoryBalanced`, the cumulative net delivery of product `p` to customer `i` across
the planning horizon `Fin H` telescopes to the end-of-horizon inventory change plus cumulative
customer demand. -/
theorem sum_horizon_netNodeDelivery_eq [Fintype I] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hbal : IsInventoryBalanced inst sol) (i : I) (p : P) :
    ∑ t : Fin H, netNodeDelivery sol t p (some i) =
      sol.inventory i (Fin.last H) p - inst.initInventory i p +
        ∑ t : Fin H, inst.demand i t p := by
  have hterm : ∀ t : Fin H,
      netNodeDelivery sol t p (some i) =
        (sol.inventory i t.succ p - sol.inventory i t.castSucc p) + inst.demand i t p := by
    intro t
    have hb := hbal.balance i t p
    linarith
  rw [Finset.sum_congr rfl fun t _ ↦ hterm t, Finset.sum_add_distrib,
    sum_fin_succ_sub_castSucc (fun k ↦ sol.inventory i k p), hbal.init i p]

/-- Under `IsInventoryBalanced` and `IsNonnegLoadInventory`, cumulative net deliveries to
customer `i` of product `p` cover cumulative demand minus initial inventory. -/
theorem sum_demand_sub_initInventory_le_sum_netNodeDelivery [Fintype I] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hbal : IsInventoryBalanced inst sol) (hnonneg : IsNonnegLoadInventory sol)
    (i : I) (p : P) :
    (∑ t : Fin H, inst.demand i t p) - inst.initInventory i p ≤
      ∑ t : Fin H, netNodeDelivery sol t p (some i) := by
  have hsum := sum_horizon_netNodeDelivery_eq hbal i p
  have hinv := hnonneg.inventory_nonneg i (Fin.last H) p
  linarith

/-- For any well-posed instance and LP-feasible solution, in each period `t`, total weighted
customer net delivery is bounded by dispatched vehicle capacity, which in turn is bounded by
total fleet capacity. -/
theorem weighted_netDelivery_le_sum_vehicleCap [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hlp : IsLPFeasible inst sol) (t : Fin H) :
    ∑ i : I, ∑ p : P, inst.prodWeight p * netNodeDelivery sol t p (some i) ≤
        ∑ v : V, inst.vehicleCap v * ∑ i : I, sol.route v t none (some i) ∧
      ∑ v : V, inst.vehicleCap v * ∑ i : I, sol.route v t none (some i) ≤
        ∑ v : V, inst.vehicleCap v := by
  rcases (isLPFeasible_iff inst sol).mp hlp with
    ⟨hout, _, hcap, _, _, _, hunit, hnonneg⟩
  constructor
  · have hswap :
        ∑ i : I, ∑ p : P, inst.prodWeight p * netNodeDelivery sol t p (some i) =
          ∑ p : P, inst.prodWeight p * ∑ i : I, netNodeDelivery sol t p (some i) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hswap]
    have hneg :
        ∑ p : P, inst.prodWeight p * ∑ i : I, netNodeDelivery sol t p (some i) =
          ∑ v : V, ∑ i : I, ∑ p : P, inst.prodWeight p *
            (sol.load v t p none (some i) - sol.load v t p (some i) none) := by
      simp_rw [← supplier_netOutflow_eq_sum_customer_netDelivery sol t, netNodeDelivery_apply,
        netVehicleDelivery_apply, Fintype.sum_option]
      have hsub : ∀ v : V, ∀ p : P,
          -((sol.load v t p none none + ∑ i : I, sol.load v t p (some i) none) -
              (sol.load v t p none none + ∑ i : I, sol.load v t p none (some i))) =
            ∑ i : I, (sol.load v t p none (some i) - sol.load v t p (some i) none) := by
        intro v p
        rw [Finset.sum_sub_distrib]
        ring
      have hre : ∀ p : P,
          inst.prodWeight p *
              -∑ v : V,
                ((sol.load v t p none none + ∑ i : I, sol.load v t p (some i) none) -
                  (sol.load v t p none none + ∑ i : I, sol.load v t p none (some i))) =
            ∑ v : V, ∑ i : I, inst.prodWeight p *
              (sol.load v t p none (some i) - sol.load v t p (some i) none) := by
        intro p
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hsub v p, Finset.mul_sum]
      simp_rw [hre]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm
    rw [hneg]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    calc
      ∑ p : P, inst.prodWeight p * (sol.load v t p none (some i) - sol.load v t p (some i) none)
        ≤ ∑ p : P, inst.prodWeight p * sol.load v t p none (some i) := by
          refine Finset.sum_le_sum fun p _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hinst.prodWeight_nonneg p)
          linarith [hnonneg.load_nonneg (some i) none p t v]
      _ ≤ inst.vehicleCap v * sol.route v t none (some i) :=
          (isVehicleCapacityBounded_iff inst sol).mp hcap none (some i) t v
  · refine Finset.sum_le_sum fun v _ ↦ ?_
    have hdisp : ∑ i : I, sol.route v t none (some i) ≤ 1 := by
      have hle : ∑ i : I, sol.route v t none (some i) ≤
          sol.route v t none none + ∑ i : I, sol.route v t none (some i) :=
        le_add_of_nonneg_left (hunit.route_nonneg v t none none)
      rw [← Fintype.sum_option (fun w ↦ sol.route v t none w)] at hle
      exact hle.trans ((isOutDegreeBounded_iff sol).mp hout none t v)
    simpa [mul_one] using mul_le_mul_of_nonneg_left hdisp (hinst.vehicleCap_nonneg v)

end FlowAndInventoryBalance

/-! ### All-node quantifier obstructions (`` and ``) -/

section AllNodeObstructions

variable {I P V : Type*} {H : ℕ}

/-- Under `IsAllNodeFlowNonneg` and strictly positive product weight `inst.prodWeight p`, net
vehicle delivery vanishes identically at every node `u : Option I`, vehicle `v`, and period `t`.
-/
theorem netVehicleDelivery_eq_zero_of_isAllNodeFlowNonneg [Fintype I]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hall : IsAllNodeFlowNonneg inst sol) {p : P} (hp : 0 < inst.prodWeight p)
    (v : V) (t : Fin H) (u : Option I) :
    netVehicleDelivery sol v t p u = 0 := by
  have hnonneg : ∀ w : Option I, 0 ≤ netVehicleDelivery sol v t p w := by
    intro w
    have hw := (isAllNodeFlowNonneg_iff inst sol).mp hall w t v p
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← netVehicleDelivery_apply] at hw
    exact nonneg_of_mul_nonneg_right hw hp
  have hsum := sum_netVehicleDelivery_eq_zero sol v t p
  exact (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hnonneg w).mp hsum u (Finset.mem_univ u)

/-- For any well-posed instance in which some customer-product cumulative demand exceeds initial
inventory, no solution satisfies `IsLiteralFeasibleMILP`. -/
theorem not_exists_isLiteralFeasibleMILP_of_initInventory_lt_sum_demand
    [Fintype I] [Fintype P] [Fintype V] {inst : MMIRPInstance I P V H}
    (hinst : inst.IsWellPosed)
    (hdem : ∃ i : I, ∃ p : P, inst.initInventory i p < ∑ t : Fin H, inst.demand i t p) :
    ¬ ∃ sol : MMIRPSolution I P V H, IsLiteralFeasibleMILP inst sol := by
  rintro ⟨sol, hlit⟩
  rcases (isLiteralFeasibleMILP_iff inst sol).mp hlit with
    ⟨_, _, _, hall, hbal, _, _, hnonneg⟩
  rcases hdem with ⟨i, p, hlt⟩
  have hzero : ∀ t : Fin H, netNodeDelivery sol t p (some i) = 0 := by
    intro t
    rw [netNodeDelivery_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    exact netVehicleDelivery_eq_zero_of_isAllNodeFlowNonneg hall (hinst.prodWeight_pos p)
      v t (some i)
  have hle := sum_demand_sub_initInventory_le_sum_netNodeDelivery hbal hnonneg i p
  simp_rw [hzero, Finset.sum_const_zero] at hle
  linarith

/-- The concrete four-customer explanatory instance `explanatoryExampleInst` admits no
`IsLiteralFeasibleMILP` solution. -/
theorem not_exists_isLiteralFeasibleMILP_explanatoryExample :
    ¬ ∃ sol : MMIRPSolution (Fin 4) (Fin 2) (Fin 2) 4,
      IsLiteralFeasibleMILP explanatoryExampleInst sol := by
  refine not_exists_isLiteralFeasibleMILP_of_initInventory_lt_sum_demand
    isWellPosed_explanatoryExampleInst ?_
  refine ⟨0, 0, ?_⟩
  simp only [explanatoryExampleInst_initInventory, explanatoryExampleInst_demand, Fin.sum_univ_four]
  norm_num [explanatoryExampleDemand_zero]

/-- If inventory balance holds at every extended node `u : Option I`, net node deliveries cancel
when summed over `Option I`, forcing total end-of-horizon inventory to equal initial total
inventory minus cumulative demand across `Option I`. -/
theorem sum_allNode_endInventory_eq [Fintype I] [Fintype V]
    (sol : MMIRPSolution I P V H)
    (rBar : Option I → Fin (H + 1) → P → ℝ)
    (dBar : Option I → Fin H → P → ℝ)
    (hbal : ∀ u t p, rBar u t.castSucc p - rBar u t.succ p + netNodeDelivery sol t p u = dBar u t p)
    (p : P) :
    ∑ u : Option I, rBar u (Fin.last H) p =
      (∑ u : Option I, rBar u 0 p) - ∑ t : Fin H, ∑ u : Option I, dBar u t p := by
  have hperiod : ∀ t : Fin H,
      (∑ u : Option I, rBar u t.succ p) - (∑ u : Option I, rBar u t.castSucc p) =
        - ∑ u : Option I, dBar u t p := by
    intro t
    have hsum : ∑ u : Option I,
        (rBar u t.castSucc p - rBar u t.succ p + netNodeDelivery sol t p u) =
          ∑ u : Option I, dBar u t p :=
      Finset.sum_congr rfl fun u _ ↦ hbal u t p
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, sum_netNodeDelivery_eq_zero sol t p,
      add_zero] at hsum
    linarith
  have htel :
      ∑ t : Fin H,
        ((∑ u : Option I, rBar u t.succ p) - (∑ u : Option I, rBar u t.castSucc p)) =
        (∑ u : Option I, rBar u (Fin.last H) p) - (∑ u : Option I, rBar u 0 p) :=
    sum_fin_succ_sub_castSucc (fun k ↦ ∑ u : Option I, rBar u k p)
  simp_rw [hperiod, Finset.sum_neg_distrib] at htel
  linarith

/-- Under extended inventory balance over all nodes `Option I` together with nonnegative
end-of-horizon extended inventory, total extended demand cannot exceed initial total extended
inventory. -/
theorem sum_allNode_demand_le_initInventory_of_nonneg [Fintype I] [Fintype V]
    (sol : MMIRPSolution I P V H)
    (rBar : Option I → Fin (H + 1) → P → ℝ)
    (dBar : Option I → Fin H → P → ℝ)
    (hbal : ∀ u t p, rBar u t.castSucc p - rBar u t.succ p + netNodeDelivery sol t p u = dBar u t p)
    (p : P) (hnonneg : ∀ u : Option I, 0 ≤ rBar u (Fin.last H) p) :
    ∑ t : Fin H, ∑ u : Option I, dBar u t p ≤ ∑ u : Option I, rBar u 0 p := by
  have heq := sum_allNode_endInventory_eq sol rBar dBar hbal p
  have hnn : 0 ≤ ∑ u : Option I, rBar u (Fin.last H) p :=
    Finset.sum_nonneg fun u _ ↦ hnonneg u
  linarith

end AllNodeObstructions

/-! ### Gavish–Graves subtour connectivity, counterexamples, and optimality pruning -/

section SubtourConnectivity

variable {I P V : Type*} {H : ℕ}

/-- Directed edge `(u, w)` is active for vehicle `v` in period `t` if `0 < sol.route v t u w`.
-/
def activeArc (sol : MMIRPSolution I P V H) (v : V) (t : Fin H) (u w : Option I) : Prop :=
  0 < sol.route v t u w

lemma activeArc_def (sol : MMIRPSolution I P V H) (v : V) (t : Fin H) (u w : Option I) :
    activeArc sol v t u w = (0 < sol.route v t u w) := rfl

@[simp, grind =] lemma activeArc_iff (sol : MMIRPSolution I P V H) (v : V) (t : Fin H)
    (u w : Option I) :
    activeArc sol v t u w ↔ 0 < sol.route v t u w := Iff.rfl

private lemma load_eq_zero_of_route_eq_zero [Fintype P]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hcap : IsVehicleCapacityBounded inst sol)
    (hnonneg : IsNonnegLoadInventory sol) {v : V} {t : Fin H} {u w : Option I}
    (hzero : sol.route v t u w = 0) (p : P) :
    sol.load v t p u w = 0 := by
  have hterm : inst.prodWeight p * sol.load v t p u w ≤
      ∑ q : P, inst.prodWeight q * sol.load v t q u w :=
    Finset.single_le_sum (f := fun q ↦ inst.prodWeight q * sol.load v t q u w)
      (fun q _ ↦ mul_nonneg (hinst.prodWeight_nonneg q) (hnonneg.load_nonneg u w q t v))
      (Finset.mem_univ p)
  have hbound := (isVehicleCapacityBounded_iff inst sol).mp hcap u w t v
  rw [hzero, mul_zero] at hbound
  have hmul : inst.prodWeight p * sol.load v t p u w = 0 :=
    le_antisymm (hterm.trans hbound)
      (mul_nonneg (hinst.prodWeight_nonneg p) (hnonneg.load_nonneg u w p t v))
  exact (mul_eq_zero.mp hmul).resolve_left (hinst.prodWeight_pos p).ne'

private lemma cut_route_in_eq_out [Fintype I] [DecidableEq (Option I)]
    {sol : MMIRPSolution I P V H} (hcon : IsRouteFlowConserved sol) (v : V) (t : Fin H)
    (S : Finset (Option I)) :
    ∑ u ∈ S, ∑ j ∈ Sᶜ, sol.route v t j u = ∑ u ∈ S, ∑ k ∈ Sᶜ, sol.route v t u k := by
  have h0 : ∑ u ∈ S, ((∑ k : Option I, sol.route v t u k) -
      ∑ j : Option I, sol.route v t j u) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ (isRouteFlowConserved_iff sol).mp hcon u t v
  rw [Finset.sum_sub_distrib] at h0
  have hcut := sum_filter_sub_eq_cut S (fun a b ↦ sol.route v t a b)
  linarith

private lemma cut_route_out_zero_of_in_zero [Fintype I] [DecidableEq (Option I)]
    {sol : MMIRPSolution I P V H} (hcon : IsRouteFlowConserved sol)
    (hnonneg : ∀ v t u w, 0 ≤ sol.route v t u w) (v : V) (t : Fin H)
    (S : Finset (Option I)) (hin : ∀ u ∈ S, ∀ j ∈ Sᶜ, sol.route v t j u = 0) :
    ∀ u ∈ S, ∀ k ∈ Sᶜ, sol.route v t u k = 0 := by
  have hin_sum : ∑ u ∈ S, ∑ j ∈ Sᶜ, sol.route v t j u = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun j hj ↦ hin u hu j hj
  have hout_sum : ∑ u ∈ S, ∑ k ∈ Sᶜ, sol.route v t u k = 0 :=
    (cut_route_in_eq_out hcon v t S).symm.trans hin_sum
  intro u hu k hk
  have hrow : ∑ k' ∈ Sᶜ, sol.route v t u k' = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
      Finset.sum_nonneg fun k' _ ↦ hnonneg v t u' k').mp hout_sum u hu
  exact (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦ hnonneg v t u k').mp hrow k hk

private lemma cut_route_in_zero_of_out_zero [Fintype I] [DecidableEq (Option I)]
    {sol : MMIRPSolution I P V H} (hcon : IsRouteFlowConserved sol)
    (hnonneg : ∀ v t u w, 0 ≤ sol.route v t u w) (v : V) (t : Fin H)
    (S : Finset (Option I)) (hout : ∀ u ∈ S, ∀ k ∈ Sᶜ, sol.route v t u k = 0) :
    ∀ u ∈ S, ∀ j ∈ Sᶜ, sol.route v t j u = 0 := by
  have hout_sum : ∑ u ∈ S, ∑ k ∈ Sᶜ, sol.route v t u k = 0 :=
    Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun k hk ↦ hout u hu k hk
  have hin_sum : ∑ u ∈ S, ∑ j ∈ Sᶜ, sol.route v t j u = 0 :=
    (cut_route_in_eq_out hcon v t S).trans hout_sum
  intro u hu j hj
  have hrow : ∑ j' ∈ Sᶜ, sol.route v t j' u = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun u' _ ↦
      Finset.sum_nonneg fun j' _ ↦ hnonneg v t j' u').mp hin_sum u hu
  exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hnonneg v t j' u).mp hrow j hj

/-- Gavish–Graves subtour elimination for positive deliveries: in any LP-feasible solution on a
well-posed instance, every customer receiving strictly positive net delivery of some product from
vehicle `v` in period `t` is reachable from the supplier `none` along `activeArc sol v t`. -/
theorem reachable_from_supplier_of_pos_netVehicleDelivery [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hlp : IsLPFeasible inst sol)
    {v : V} {t : Fin H} {p : P} {i : I}
    (hpos : 0 < netVehicleDelivery sol v t p (some i)) :
    Relation.ReflTransGen (activeArc sol v t) none (some i) := by
  classical
  rcases (isLPFeasible_iff inst sol).mp hlp with
    ⟨_, _, hcap, hcust, _, _, hunit, hnonneg⟩
  by_contra hnot
  let C : Finset (Option I) :=
    Finset.univ.filter fun u ↦ Relation.ReflTransGen (activeArc sol v t) u (some i)
  have hiC : some i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have hnoneC : none ∉ C := fun h ↦ hnot (Finset.mem_filter.mp h).2
  have hcustC : ∀ u ∈ C, 0 ≤ netVehicleDelivery sol v t p u := by
    intro u huC
    rcases u with _ | i'
    · exact absurd huC hnoneC
    · have hci := (isCustomerFlowNonneg_iff inst sol).mp hcust i' t v p
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← netVehicleDelivery_apply] at hci
      exact nonneg_of_mul_nonneg_right hci (hinst.prodWeight_pos p)
  have hpos_sum : 0 < ∑ u ∈ C, netVehicleDelivery sol v t p u :=
    lt_of_lt_of_le hpos (Finset.single_le_sum hcustC hiC)
  have hin_zero : ∀ u ∈ C, ∀ j ∈ Cᶜ, sol.load v t p j u = 0 := by
    intro u huC j hjC
    have huReach := (Finset.mem_filter.mp huC).2
    have hjNot : ¬ Relation.ReflTransGen (activeArc sol v t) j (some i) := fun hjReach ↦
      (Finset.mem_compl.mp hjC) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjReach⟩)
    have harc_not : ¬ activeArc sol v t j u :=
      fun harc ↦ hjNot (Relation.ReflTransGen.head harc huReach)
    rw [activeArc_iff, not_lt] at harc_not
    have hrzero : sol.route v t j u = 0 := le_antisymm harc_not (hunit.route_nonneg v t j u)
    exact load_eq_zero_of_route_eq_zero hinst hcap hnonneg hrzero p
  have hcut :
      ∑ u ∈ C, netVehicleDelivery sol v t p u =
        (∑ u ∈ C, ∑ j ∈ Cᶜ, sol.load v t p j u) - ∑ u ∈ C, ∑ k ∈ Cᶜ, sol.load v t p u k := by
    simp_rw [netVehicleDelivery_apply]
    rw [Finset.sum_sub_distrib]
    exact sum_filter_sub_eq_cut C (fun a b ↦ sol.load v t p a b)
  have hin_sum_zero : ∑ u ∈ C, ∑ j ∈ Cᶜ, sol.load v t p j u = 0 :=
    Finset.sum_eq_zero fun u huC ↦ Finset.sum_eq_zero fun j hjC ↦ hin_zero u huC j hjC
  have hout_nonneg : 0 ≤ ∑ u ∈ C, ∑ k ∈ Cᶜ, sol.load v t p u k :=
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun k _ ↦ hnonneg.load_nonneg u k p t v
  linarith

/-- Under `IsRouteFlowConserved` and `IsUnitIntervalRoute`, any node reachable from the supplier
`none` along `activeArc sol v t` can also return to `none`. -/
theorem reachable_to_supplier_of_reachable_from_supplier [Fintype I]
    {sol : MMIRPSolution I P V H}
    (hcon : IsRouteFlowConserved sol) (hunit : IsUnitIntervalRoute sol)
    {v : V} {t : Fin H} {u : Option I}
    (hreach : Relation.ReflTransGen (activeArc sol v t) none u) :
    Relation.ReflTransGen (activeArc sol v t) u none := by
  classical
  let D : Finset (Option I) :=
    Finset.univ.filter fun w ↦ Relation.ReflTransGen (activeArc sol v t) w none
  have hout_zero : ∀ w ∈ D, ∀ k ∈ Dᶜ, sol.route v t w k = 0 := by
    refine cut_route_out_zero_of_in_zero hcon hunit.route_nonneg v t D fun w hwD j hjD ↦ ?_
    have hwReach := (Finset.mem_filter.mp hwD).2
    have hjNot : ¬ Relation.ReflTransGen (activeArc sol v t) j none := fun hjReach ↦
      (Finset.mem_compl.mp hjD) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjReach⟩)
    have harc_not : ¬ activeArc sol v t j w :=
      fun harc ↦ hjNot (Relation.ReflTransGen.head harc hwReach)
    rw [activeArc_iff, not_lt] at harc_not
    exact le_antisymm harc_not (hunit.route_nonneg v t j w)
  have hclosed : ∀ w ∈ D, ∀ k : Option I, activeArc sol v t w k → k ∈ D := by
    intro w hwD k harc
    by_contra hkD
    have hz := hout_zero w hwD k (Finset.mem_compl.mpr hkD)
    rw [activeArc_iff] at harc
    linarith
  have hnoneD : none ∈ D :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
  have huD : u ∈ D := by
    induction hreach with
    | refl => exact hnoneD
    | tail _ harc ih => exact hclosed _ ih _ harc
  exact (Finset.mem_filter.mp huD).2

private def tour4Route (u w : Option (Fin 4)) : ℝ :=
  match u, w with
  | none, some 0 => 1
  | some 0, some 1 => 1
  | some 1, some 2 => 1
  | some 2, some 3 => 1
  | some 3, none => 1
  | _, _ => 0

private def tour4Load (deliv : Fin 4 → Fin 2 → ℝ) (p : Fin 2) (u w : Option (Fin 4)) : ℝ :=
  match u, w with
  | none, some 0 => deliv 0 p + deliv 1 p + deliv 2 p + deliv 3 p
  | some 0, some 1 => deliv 1 p + deliv 2 p + deliv 3 p
  | some 1, some 2 => deliv 2 p + deliv 3 p
  | some 2, some 3 => deliv 3 p
  | _, _ => 0

private lemma tour4Route_binary (u w : Option (Fin 4)) :
    tour4Route u w = 0 ∨ tour4Route u w = 1 := by
  rcases u with _ | i <;> rcases w with _ | j <;>
    [left; fin_cases j; fin_cases i; fin_cases i <;> fin_cases j] <;> simp [tour4Route]

private lemma tour4Route_out_sum (u : Option (Fin 4)) :
    ∑ w : Option (Fin 4), tour4Route u w = 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [tour4Route]; fin_cases i <;> norm_num [tour4Route]]

private lemma tour4Route_in_sum (u : Option (Fin 4)) :
    ∑ j : Option (Fin 4), tour4Route j u = 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [tour4Route]; fin_cases i <;> norm_num [tour4Route]]

private lemma tour4Load_net_some (deliv : Fin 4 → Fin 2 → ℝ) (p : Fin 2) (i : Fin 4) :
    (∑ j : Option (Fin 4), tour4Load deliv p j (some i)) -
        ∑ k : Option (Fin 4), tour4Load deliv p (some i) k = deliv i p := by
  simp_rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [tour4Load]

private lemma tour4Load_nonneg (deliv : Fin 4 → Fin 2 → ℝ) (hdeliv : ∀ i p, 0 ≤ deliv i p)
    (p : Fin 2) (u w : Option (Fin 4)) : 0 ≤ tour4Load deliv p u w := by
  rcases u with _ | i <;> rcases w with _ | j
  · exact le_refl 0
  · fin_cases j <;> simp [tour4Load]; linarith [hdeliv 0 p, hdeliv 1 p, hdeliv 2 p, hdeliv 3 p]
  · fin_cases i <;> exact le_refl 0
  · fin_cases i <;> fin_cases j <;> simp [tour4Load] <;>
      linarith [hdeliv 1 p, hdeliv 2 p, hdeliv 3 p]

private lemma tour4Load_cap (deliv : Fin 4 → Fin 2 → ℝ) (q : ℝ) (hdeliv : ∀ i p, 0 ≤ deliv i p)
    (htot : ∑ p : Fin 2, ![1, 2] p * (deliv 0 p + deliv 1 p + deliv 2 p + deliv 3 p) ≤ q)
    (hq : 0 ≤ q) (u w : Option (Fin 4)) :
    ∑ p : Fin 2, ![1, 2] p * tour4Load deliv p u w ≤ q * tour4Route u w := by
  rw [Fin.sum_univ_two] at htot ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htot ⊢
  rcases u with _ | i <;> rcases w with _ | j
  · simp [tour4Load, tour4Route]
  · fin_cases j
    · simpa [tour4Load, tour4Route] using htot
    all_goals simp [tour4Load, tour4Route]
  · fin_cases i <;> simp [tour4Load, tour4Route, hq]
  · fin_cases i <;> fin_cases j <;> simp [tour4Load, tour4Route] <;>
      linarith [hdeliv 0 0, hdeliv 0 1, hdeliv 1 0, hdeliv 1 1, hdeliv 2 0, hdeliv 2 1]

private def tour23Route (u w : Option (Fin 4)) : ℝ :=
  match u, w with | none, some 2 => 1 | some 2, some 3 => 1 | some 3, none => 1 | _, _ => 0

private lemma tour23Route_binary (u w : Option (Fin 4)) :
    tour23Route u w = 0 ∨ tour23Route u w = 1 := by
  rcases u with _ | i <;> rcases w with _ | j <;>
    [left; fin_cases j; fin_cases i; fin_cases i <;> fin_cases j] <;> simp [tour23Route]

private lemma tour23Route_out_sum (u : Option (Fin 4)) :
    ∑ w : Option (Fin 4), tour23Route u w ≤ 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [tour23Route]; fin_cases i <;> norm_num [tour23Route]]

private lemma tour23Route_flow (u : Option (Fin 4)) :
    (∑ w : Option (Fin 4), tour23Route u w) - ∑ j : Option (Fin 4), tour23Route j u = 0 := by
  rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [tour23Route]; fin_cases i <;> norm_num [tour23Route]]

private def tour23Load (deliv2 deliv3 : Fin 2 → ℝ) (p : Fin 2) (u w : Option (Fin 4)) : ℝ :=
  match u, w with | none, some 2 => deliv2 p + deliv3 p | some 2, some 3 => deliv3 p | _, _ => 0

private lemma tour23Load_nonneg (d2 d3 : Fin 2 → ℝ) (hd2 : ∀ p, 0 ≤ d2 p)
    (hd3 : ∀ p, 0 ≤ d3 p) (p : Fin 2) (u w : Option (Fin 4)) : 0 ≤ tour23Load d2 d3 p u w := by
  rcases u with _ | i <;> rcases w with _ | j
  · exact le_refl 0
  · fin_cases j <;> first | exact le_refl 0 | exact add_nonneg (hd2 p) (hd3 p)
  · fin_cases i <;> exact le_refl 0
  · fin_cases i <;> fin_cases j <;> simp [tour23Load, hd3 p]

private lemma tour23Load_net_some (d2 d3 : Fin 2 → ℝ) (p : Fin 2) (i : Fin 4) :
    (∑ j : Option (Fin 4), tour23Load d2 d3 p j (some i)) -
        ∑ k : Option (Fin 4), tour23Load d2 d3 p (some i) k =
      if i.val = 2 then d2 p else if i.val = 3 then d3 p else 0 := by
  simp_rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [tour23Load]

private lemma tour23Load_cap (d2 d3 : Fin 2 → ℝ) (q : ℝ) (hd2 : ∀ p, 0 ≤ d2 p)
    (htot : ∑ p : Fin 2, ![1, 2] p * (d2 p + d3 p) ≤ q) (hq : 0 ≤ q) (u w : Option (Fin 4)) :
    ∑ p : Fin 2, ![1, 2] p * tour23Load d2 d3 p u w ≤ q * tour23Route u w := by
  rw [Fin.sum_univ_two] at htot ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htot ⊢
  rcases u with _ | i <;> rcases w with _ | j
  · simp [tour23Load, tour23Route]
  · fin_cases j <;> simp [tour23Load, tour23Route]
    simpa [tour23Load, tour23Route] using htot
  · fin_cases i <;> simp [tour23Load, tour23Route, hq]
  · fin_cases i <;> fin_cases j <;> simp [tour23Load, tour23Route]; linarith [hd2 0, hd2 1]

private def cycle01Route (u w : Option (Fin 4)) : ℝ :=
  match u, w with | some 0, some 1 => 1 | some 1, some 0 => 1 | _, _ => 0

private lemma cycle01Route_binary (u w : Option (Fin 4)) :
    cycle01Route u w = 0 ∨ cycle01Route u w = 1 := by
  rcases u with _ | i <;> rcases w with _ | j <;>
    [left; fin_cases j; fin_cases i; fin_cases i <;> fin_cases j] <;> simp [cycle01Route]

private lemma cycle01Route_out_sum (u : Option (Fin 4)) :
    ∑ w : Option (Fin 4), cycle01Route u w ≤ 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [cycle01Route]; fin_cases i <;> norm_num [cycle01Route]]

private lemma cycle01Route_flow (u : Option (Fin 4)) :
    (∑ w : Option (Fin 4), cycle01Route u w) - ∑ j : Option (Fin 4), cycle01Route j u = 0 := by
  rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [cycle01Route]; fin_cases i <;> norm_num [cycle01Route]]

private noncomputable def subtourDeliv (t i : Fin 4) (p : Fin 2) : ℝ :=
  if t.val = 0 then
    if i.val = 0 then explanatoryExampleDemand 0 0 p + explanatoryExampleDemand 0 1 p
    else if i.val = 1 then explanatoryExampleDemand 1 0 p + explanatoryExampleDemand 1 1 p
    else explanatoryExampleDemand i 0 p
  else explanatoryExampleDemand i t p

private noncomputable def subtourCounterexampleSol : MMIRPSolution (Fin 4) (Fin 2) (Fin 2) 4 where
  route v t u w :=
    if v.val = 0 then (if t.val = 1 then cycle01Route u w else 0)
    else (if t.val = 1 then tour23Route u w else tour4Route u w)
  load v t p u w :=
    if v.val = 0 then 0
    else if t.val = 1 then
      tour23Load (explanatoryExampleDemand 2 1) (explanatoryExampleDemand 3 1) p u w
    else tour4Load (subtourDeliv t) p u w
  inventory i k p :=
    if k.val = 1 then
      if i.val = 0 then explanatoryExampleDemand 0 1 p
      else if i.val = 1 then explanatoryExampleDemand 1 1 p else 0
    else 0

private lemma subtourCounterexampleSol_route_zero_one {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val = 1) : subtourCounterexampleSol.route v t = cycle01Route := by
  funext u w; simp only [subtourCounterexampleSol, eq_true hv, eq_true ht, ite_true]

private lemma subtourCounterexampleSol_route_zero_ne {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val ≠ 1) : subtourCounterexampleSol.route v t = fun _ _ ↦ 0 := by
  funext u w; simp only [subtourCounterexampleSol, eq_true hv, eq_false ht, ite_true, ite_false]

private lemma subtourCounterexampleSol_route_one_one {v : Fin 2} {t : Fin 4}
    (hv : v.val ≠ 0) (ht : t.val = 1) : subtourCounterexampleSol.route v t = tour23Route := by
  funext u w; simp only [subtourCounterexampleSol, eq_false hv, eq_true ht, ite_false, ite_true]

private lemma subtourCounterexampleSol_route_one_ne {v : Fin 2} {t : Fin 4}
    (hv : v.val ≠ 0) (ht : t.val ≠ 1) : subtourCounterexampleSol.route v t = tour4Route := by
  funext u w; simp only [subtourCounterexampleSol, eq_false hv, eq_false ht, ite_false]

private lemma subtourCounterexampleSol_load_zero {v : Fin 2} (hv : v.val = 0) (t : Fin 4) :
    subtourCounterexampleSol.load v t = fun _ _ _ ↦ 0 := by
  funext p u w; simp only [subtourCounterexampleSol, eq_true hv, ite_true]

private lemma subtourCounterexampleSol_load_one_one {v : Fin 2} {t : Fin 4}
    (hv : v.val ≠ 0) (ht : t.val = 1) : subtourCounterexampleSol.load v t =
      tour23Load (explanatoryExampleDemand 2 1) (explanatoryExampleDemand 3 1) := by
  funext p u w; simp only [subtourCounterexampleSol, eq_false hv, eq_true ht, ite_false, ite_true]

private lemma subtourCounterexampleSol_load_one_ne {v : Fin 2} {t : Fin 4}
    (hv : v.val ≠ 0) (ht : t.val ≠ 1) :
    subtourCounterexampleSol.load v t = tour4Load (subtourDeliv t) := by
  funext p u w; simp only [subtourCounterexampleSol, eq_false hv, eq_false ht, ite_false]

private lemma subtourDeliv_nonneg (t i : Fin 4) (p : Fin 2) : 0 ≤ subtourDeliv t i p := by
  fin_cases t <;> fin_cases i <;> fin_cases p <;>
    norm_num [subtourDeliv, explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
      explanatoryExampleDemand_two, explanatoryExampleDemand_three]

private lemma subtourCounterexampleSol_isNonSplitFeasible :
    IsNonSplitFeasibleMILP explanatoryExampleInst subtourCounterexampleSol := by
  rw [isNonSplitFeasibleMILP_iff, isFeasibleMILP_iff]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [isOutDegreeBounded_iff]; intro u t v
    by_cases hv : v.val = 0 <;> by_cases ht : t.val = 1
    · rw [subtourCounterexampleSol_route_zero_one hv ht]; exact cycle01Route_out_sum u
    · rw [subtourCounterexampleSol_route_zero_ne hv ht]; simp
    · rw [subtourCounterexampleSol_route_one_one hv ht]; exact tour23Route_out_sum u
    · rw [subtourCounterexampleSol_route_one_ne hv ht]; exact (tour4Route_out_sum u).le
  · rw [isRouteFlowConserved_iff]; intro u t v
    by_cases hv : v.val = 0 <;> by_cases ht : t.val = 1
    · rw [subtourCounterexampleSol_route_zero_one hv ht]; exact cycle01Route_flow u
    · rw [subtourCounterexampleSol_route_zero_ne hv ht]; simp
    · rw [subtourCounterexampleSol_route_one_one hv ht]; exact tour23Route_flow u
    · rw [subtourCounterexampleSol_route_one_ne hv ht,
        tour4Route_out_sum u, tour4Route_in_sum u, sub_self]
  · rw [isVehicleCapacityBounded_iff]; intro u w t v
    simp only [explanatoryExampleInst_prodWeight, explanatoryExampleInst_vehicleCap]
    by_cases hv : v.val = 0
    · obtain rfl : v = 0 := Fin.ext hv
      rw [subtourCounterexampleSol_load_zero rfl]
      by_cases ht : t.val = 1
      · rw [subtourCounterexampleSol_route_zero_one rfl ht]
        simp only [Matrix.cons_val_zero, mul_zero, Finset.sum_const_zero]
        rcases cycle01Route_binary u w with h | h <;> rw [h] <;> norm_num
      · rw [subtourCounterexampleSol_route_zero_ne rfl ht]; simp
    · obtain rfl : v = 1 := Fin.ext (by omega)
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      by_cases ht : t.val = 1
      · rw [subtourCounterexampleSol_load_one_one (by decide) ht,
          subtourCounterexampleSol_route_one_one (by decide) ht]
        refine tour23Load_cap _ _ 400
          (fun q ↦ by fin_cases q <;> norm_num [explanatoryExampleDemand_two]) ?_ (by norm_num)
          u w
        rw [Fin.sum_univ_two]
        norm_num [explanatoryExampleDemand_two, explanatoryExampleDemand_three]
      · rw [subtourCounterexampleSol_load_one_ne (by decide) ht,
          subtourCounterexampleSol_route_one_ne (by decide) ht]
        refine tour4Load_cap (subtourDeliv t) 400 (subtourDeliv_nonneg t) ?_ (by norm_num) u w
        rw [Fin.sum_univ_two]
        fin_cases t <;> norm_num [subtourDeliv, explanatoryExampleDemand_zero,
          explanatoryExampleDemand_one, explanatoryExampleDemand_two,
          explanatoryExampleDemand_three]
  · rw [isCustomerFlowNonneg_iff]; intro i t v p
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    refine mul_nonneg (by fin_cases p <;> norm_num) ?_
    by_cases hv : v.val = 0
    · rw [subtourCounterexampleSol_load_zero hv]; simp
    · by_cases ht : t.val = 1
      · rw [subtourCounterexampleSol_load_one_one hv ht, tour23Load_net_some]
        fin_cases i <;> fin_cases p <;> norm_num [explanatoryExampleDemand_two,
          explanatoryExampleDemand_three]
      · rw [subtourCounterexampleSol_load_one_ne hv ht, tour4Load_net_some]
        exact subtourDeliv_nonneg t i p
  · rw [isInventoryBalanced_iff]
    refine ⟨fun i p ↦ by simp [subtourCounterexampleSol], fun i t p ↦ ?_⟩
    rw [netNodeDelivery_apply, Fin.sum_univ_two]
    simp only [netVehicleDelivery_apply,
      subtourCounterexampleSol_load_zero (rfl : (0 : Fin 2).val = 0),
      Finset.sum_const_zero, sub_self, zero_add, explanatoryExampleInst_demand]
    by_cases ht : t.val = 1
    · rw [subtourCounterexampleSol_load_one_one (by decide : (1 : Fin 2).val ≠ 0) ht,
        tour23Load_net_some]
      obtain rfl : t = 1 := Fin.ext ht
      fin_cases i <;> fin_cases p <;> norm_num [subtourCounterexampleSol,
        explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
        explanatoryExampleDemand_two, explanatoryExampleDemand_three]
    · rw [subtourCounterexampleSol_load_one_ne (by decide : (1 : Fin 2).val ≠ 0) ht,
        tour4Load_net_some]
      fin_cases t
      · fin_cases i <;> fin_cases p <;> norm_num [subtourCounterexampleSol, subtourDeliv,
          explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
          explanatoryExampleDemand_two, explanatoryExampleDemand_three]
      · exact absurd rfl ht
      all_goals
        fin_cases i <;> fin_cases p <;> norm_num [subtourCounterexampleSol, subtourDeliv,
          explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
          explanatoryExampleDemand_two, explanatoryExampleDemand_three]
  · rw [isStorageCapacityBounded_iff]
    intro i t
    rw [Fin.sum_univ_two]
    fin_cases t <;> fin_cases i <;>
      norm_num [subtourCounterexampleSol, explanatoryExampleDemand_zero,
        explanatoryExampleDemand_one]
  · rw [isBinaryRoute_iff]
    intro u w t v
    by_cases hv : v.val = 0 <;> by_cases ht : t.val = 1
    · rw [subtourCounterexampleSol_route_zero_one hv ht]; exact cycle01Route_binary u w
    · rw [subtourCounterexampleSol_route_zero_ne hv ht]; left; rfl
    · rw [subtourCounterexampleSol_route_one_one hv ht]; exact tour23Route_binary u w
    · rw [subtourCounterexampleSol_route_one_ne hv ht]; exact tour4Route_binary u w
  · rw [isNonnegLoadInventory_iff]
    refine ⟨fun i k p ↦ ?_, fun u w p t v ↦ ?_⟩
    · fin_cases k <;> fin_cases i <;> fin_cases p <;>
        norm_num [subtourCounterexampleSol, explanatoryExampleDemand_zero,
          explanatoryExampleDemand_one]
    · by_cases hv : v.val = 0
      · rw [subtourCounterexampleSol_load_zero hv]
      · by_cases ht : t.val = 1
        · rw [subtourCounterexampleSol_load_one_one hv ht]
          exact tour23Load_nonneg _ _
            (fun q ↦ by fin_cases q <;> norm_num [explanatoryExampleDemand_two])
            (fun q ↦ by fin_cases q <;> norm_num [explanatoryExampleDemand_three]) p u w
        · rw [subtourCounterexampleSol_load_one_ne hv ht]
          exact tour4Load_nonneg (subtourDeliv t) (subtourDeliv_nonneg t) p u w
  · rw [isNonSplitRouted_iff]
    intro i t
    rw [Fin.sum_univ_two]
    by_cases ht : t.val = 1
    · rw [subtourCounterexampleSol_route_zero_one rfl ht,
        subtourCounterexampleSol_route_one_one (by decide) ht]
      rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_four, Fin.sum_univ_four]
      fin_cases i <;> norm_num [cycle01Route, tour23Route]
    · rw [subtourCounterexampleSol_route_zero_ne rfl ht,
        subtourCounterexampleSol_route_one_ne (by decide) ht]
      simp only [Finset.sum_const_zero, zero_add]
      exact (tour4Route_out_sum (some i)).le

/-- Even under `IsNonSplitFeasibleMILP`, the MMIRP constraints admit a feasible solution on
`explanatoryExampleInst` containing an active zero-load customer subtour disconnected from the
supplier `none`. -/
theorem exists_customer_subtour_isNonSplitFeasibleMILP_explanatoryExample :
    ∃ sol : MMIRPSolution (Fin 4) (Fin 2) (Fin 2) 4,
      IsNonSplitFeasibleMILP explanatoryExampleInst sol ∧
        ∃ v : Fin 2, ∃ t : Fin 4, ∃ i j : Fin 4, i ≠ j ∧
          activeArc sol v t (some i) (some j) ∧
            ¬ Relation.ReflTransGen (activeArc sol v t) none (some i) := by
  refine ⟨subtourCounterexampleSol, subtourCounterexampleSol_isNonSplitFeasible,
    0, 1, 0, 1, by decide, ?_, ?_⟩
  · simp [activeArc_iff, subtourCounterexampleSol, cycle01Route]
  · intro hreach
    cases hreach using Relation.ReflTransGen.head_induction_on with
    | head harc _ =>
      rw [activeArc_iff] at harc
      rcases ‹Option (Fin 4)› with _ | k
      · norm_num [subtourCounterexampleSol, cycle01Route] at harc
      · fin_cases k <;> norm_num [subtourCounterexampleSol, cycle01Route] at harc

/-- Route-pruned solution keeping only edges whose both endpoints are reachable from the supplier
`none` along `activeArc sol v t` for each vehicle `v` and period `t`. -/
noncomputable def pruneUnreachableRoutes (sol : MMIRPSolution I P V H) :
    MMIRPSolution I P V H where
  route v t u w := by
    classical
    exact if Relation.ReflTransGen (activeArc sol v t) none u ∧
        Relation.ReflTransGen (activeArc sol v t) none w then
      sol.route v t u w
    else 0
  load v t p u w := by
    classical
    exact if Relation.ReflTransGen (activeArc sol v t) none u ∧
        Relation.ReflTransGen (activeArc sol v t) none w then
      sol.load v t p u w
    else 0
  inventory := sol.inventory

private lemma pruneUnreachableRoutes_route_eq (sol : MMIRPSolution I P V H)
    (v : V) (t : Fin H) (u w : Option I) :
    (pruneUnreachableRoutes sol).route v t u w = by
      classical
      exact if Relation.ReflTransGen (activeArc sol v t) none u ∧
          Relation.ReflTransGen (activeArc sol v t) none w then sol.route v t u w else 0 := rfl

private lemma pruneUnreachableRoutes_load_eq (sol : MMIRPSolution I P V H)
    (v : V) (t : Fin H) (p : P) (u w : Option I) :
    (pruneUnreachableRoutes sol).load v t p u w = by
      classical
      exact if Relation.ReflTransGen (activeArc sol v t) none u ∧
          Relation.ReflTransGen (activeArc sol v t) none w then sol.load v t p u w else 0 := rfl

private lemma pruneUnreachableRoutes_inventory_eq (sol : MMIRPSolution I P V H) :
    (pruneUnreachableRoutes sol).inventory = sol.inventory := rfl

private lemma cut_route_eq_zero_of_reachable [Fintype I] {sol : MMIRPSolution I P V H}
    (hcon : IsRouteFlowConserved sol) (hnonneg : ∀ v t u w, 0 ≤ sol.route v t u w)
    (v : V) (t : Fin H) :
    (∀ u w, Relation.ReflTransGen (activeArc sol v t) none u →
      ¬ Relation.ReflTransGen (activeArc sol v t) none w → sol.route v t u w = 0) ∧
    (∀ u w, ¬ Relation.ReflTransGen (activeArc sol v t) none u →
      Relation.ReflTransGen (activeArc sol v t) none w → sol.route v t u w = 0) := by
  classical
  have hout : ∀ u w, Relation.ReflTransGen (activeArc sol v t) none u →
      ¬ Relation.ReflTransGen (activeArc sol v t) none w → sol.route v t u w = 0 := by
    intro u w hu hnw
    have hna : ¬ activeArc sol v t u w := fun ha ↦ hnw (hu.tail ha)
    rw [activeArc_iff, not_lt] at hna
    exact le_antisymm hna (hnonneg v t u w)
  let F : Finset (Option I) :=
    Finset.univ.filter fun u ↦ Relation.ReflTransGen (activeArc sol v t) none u
  have hin := cut_route_in_zero_of_out_zero hcon hnonneg v t F fun u hu k hk ↦
    hout u k (Finset.mem_filter.mp hu).2 fun hk' ↦
      (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'⟩)
  exact ⟨hout, fun u w hnu hw ↦ hin w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩) u
    (Finset.mem_compl.mpr fun hu ↦ hnu (Finset.mem_filter.mp hu).2)⟩

private lemma prune_incident_eq [Fintype I] [Fintype P]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hcon : IsRouteFlowConserved sol)
    (hcap : IsVehicleCapacityBounded inst sol) (hroute : ∀ v t u w, 0 ≤ sol.route v t u w)
    (hnonneg : IsNonnegLoadInventory sol) (v : V) (t : Fin H) :
    (∀ u w, Relation.ReflTransGen (activeArc sol v t) none u →
      (pruneUnreachableRoutes sol).route v t u w = sol.route v t u w ∧
      (pruneUnreachableRoutes sol).route v t w u = sol.route v t w u ∧
      ∀ p, (pruneUnreachableRoutes sol).load v t p u w = sol.load v t p u w ∧
           (pruneUnreachableRoutes sol).load v t p w u = sol.load v t p w u) ∧
    (∀ u w, ¬ Relation.ReflTransGen (activeArc sol v t) none u →
      (pruneUnreachableRoutes sol).route v t u w = 0 ∧
      (pruneUnreachableRoutes sol).route v t w u = 0 ∧
      ∀ p, (pruneUnreachableRoutes sol).load v t p u w = 0 ∧
           (pruneUnreachableRoutes sol).load v t p w u = 0) := by
  classical
  rcases cut_route_eq_zero_of_reachable hcon hroute v t with ⟨hcut_out, hcut_in⟩
  constructor
  · intro u w hu
    by_cases hw : Relation.ReflTransGen (activeArc sol v t) none w
    · refine ⟨?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩ <;>
        simp [pruneUnreachableRoutes_route_eq, pruneUnreachableRoutes_load_eq, hu, hw]
    · have hr1 := hcut_out u w hu hw
      have hr2 := hcut_in w u hw hu
      refine ⟨?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩
      · simp [pruneUnreachableRoutes_route_eq, hw, hr1]
      · simp [pruneUnreachableRoutes_route_eq, hw, hr2]
      · simp [pruneUnreachableRoutes_load_eq, hw,
          load_eq_zero_of_route_eq_zero hinst hcap hnonneg hr1 p]
      · simp [pruneUnreachableRoutes_load_eq, hw,
          load_eq_zero_of_route_eq_zero hinst hcap hnonneg hr2 p]
  · intro u w hnu
    refine ⟨?_, ?_, fun p ↦ ⟨?_, ?_⟩⟩ <;>
      simp [pruneUnreachableRoutes_route_eq, pruneUnreachableRoutes_load_eq, hnu]

private lemma pruneUnreachableRoutes_netVehicleDelivery_eq [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hlp : IsLPFeasible inst sol)
    (v : V) (t : Fin H) (p : P) (i : I) :
    netVehicleDelivery (pruneUnreachableRoutes sol) v t p (some i) =
      netVehicleDelivery sol v t p (some i) := by
  classical
  rcases (isLPFeasible_iff inst sol).mp hlp with ⟨_, hcon, hcap, hcust, _, _, hunit, hnonneg⟩
  have hinc := prune_incident_eq hinst hcon hcap hunit.route_nonneg hnonneg v t
  by_cases hi : Relation.ReflTransGen (activeArc sol v t) none (some i)
  · simp_rw [netVehicleDelivery_apply]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ ((hinc.1 (some i) j hi).2.2 p).2
    · exact Finset.sum_congr rfl fun k _ ↦ ((hinc.1 (some i) k hi).2.2 p).1
  · have hprune_zero : netVehicleDelivery (pruneUnreachableRoutes sol) v t p (some i) = 0 := by
      rw [netVehicleDelivery_apply,
        Finset.sum_eq_zero fun j _ ↦ ((hinc.2 (some i) j hi).2.2 p).2,
        Finset.sum_eq_zero fun k _ ↦ ((hinc.2 (some i) k hi).2.2 p).1, sub_self]
    have hsol_nonneg : 0 ≤ netVehicleDelivery sol v t p (some i) := by
      have hci := (isCustomerFlowNonneg_iff inst sol).mp hcust i t v p
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← netVehicleDelivery_apply] at hci
      exact nonneg_of_mul_nonneg_right hci (hinst.prodWeight_pos p)
    have hsol_not_pos : ¬ 0 < netVehicleDelivery sol v t p (some i) :=
      fun hpos ↦ hi (reachable_from_supplier_of_pos_netVehicleDelivery hinst hlp hpos)
    rw [hprune_zero, le_antisymm (not_lt.mp hsol_not_pos) hsol_nonneg]

/-- Pruning unreachable route edges preserves LP feasibility on any well-posed instance. -/
theorem pruneUnreachableRoutes_isLPFeasible [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hlp : IsLPFeasible inst sol) :
    IsLPFeasible inst (pruneUnreachableRoutes sol) := by
  classical
  rcases (isLPFeasible_iff inst sol).mp hlp with
    ⟨hout, hcon, hcap, hcust, hbal, hstor, hunit, hnonneg⟩
  have hinc := fun v t ↦ prune_incident_eq hinst hcon hcap hunit.route_nonneg hnonneg v t
  have hdeliv : ∀ t p i,
      netNodeDelivery (pruneUnreachableRoutes sol) t p (some i) =
        netNodeDelivery sol t p (some i) := fun t p i ↦ by
    simp_rw [netNodeDelivery_apply]
    exact Finset.sum_congr rfl fun v _ ↦
      pruneUnreachableRoutes_netVehicleDelivery_eq hinst hlp v t p i
  rw [isLPFeasible_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOutDegreeBounded_iff]; intro u t v
    by_cases hu : Relation.ReflTransGen (activeArc sol v t) none u
    · rw [Finset.sum_congr rfl fun w _ ↦ ((hinc v t).1 u w hu).1]
      exact (isOutDegreeBounded_iff sol).mp hout u t v
    · rw [Finset.sum_eq_zero fun w _ ↦ ((hinc v t).2 u w hu).1]; exact zero_le_one
  · rw [isRouteFlowConserved_iff]; intro u t v
    by_cases hu : Relation.ReflTransGen (activeArc sol v t) none u
    · rw [Finset.sum_congr rfl fun w _ ↦ ((hinc v t).1 u w hu).1,
        Finset.sum_congr rfl fun k _ ↦ ((hinc v t).1 u k hu).2.1]
      exact (isRouteFlowConserved_iff sol).mp hcon u t v
    · rw [Finset.sum_eq_zero fun w _ ↦ ((hinc v t).2 u w hu).1,
        Finset.sum_eq_zero fun k _ ↦ ((hinc v t).2 u k hu).2.1, sub_self]
  · rw [isVehicleCapacityBounded_iff]; intro u w t v
    rw [pruneUnreachableRoutes_route_eq]; simp_rw [pruneUnreachableRoutes_load_eq]
    split_ifs
    · exact (isVehicleCapacityBounded_iff inst sol).mp hcap u w t v
    · simp
  · rw [isCustomerFlowNonneg_iff]; intro i t v p
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← netVehicleDelivery_apply,
      pruneUnreachableRoutes_netVehicleDelivery_eq hinst hlp v t p i, netVehicleDelivery_apply,
      mul_sub, Finset.mul_sum, Finset.mul_sum]
    exact (isCustomerFlowNonneg_iff inst sol).mp hcust i t v p
  · rw [isInventoryBalanced_iff]
    exact ⟨fun i p ↦ by rw [pruneUnreachableRoutes_inventory_eq]; exact hbal.init i p,
      fun i t p ↦ by rw [pruneUnreachableRoutes_inventory_eq, hdeliv]; exact hbal.balance i t p⟩
  · rw [isStorageCapacityBounded_iff]; intro i t
    simp_rw [pruneUnreachableRoutes_inventory_eq]
    exact (isStorageCapacityBounded_iff inst sol).mp hstor i t
  · rw [isUnitIntervalRoute_iff]; intro u w t v
    rw [pruneUnreachableRoutes_route_eq]; split_ifs
    · exact hunit u w t v
    · exact ⟨le_refl 0, zero_le_one⟩
  · rw [isNonnegLoadInventory_iff]
    refine ⟨fun i k p ↦ ?_, fun u w p t v ↦ ?_⟩
    · rw [pruneUnreachableRoutes_inventory_eq]; exact hnonneg.inventory_nonneg i k p
    · rw [pruneUnreachableRoutes_load_eq]; split_ifs
      · exact hnonneg.load_nonneg u w p t v
      · exact le_refl 0

/-- Pruning unreachable route edges preserves MILP feasibility on any well-posed instance. -/
theorem pruneUnreachableRoutes_isFeasibleMILP [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hfeas : IsFeasibleMILP inst sol) :
    IsFeasibleMILP inst (pruneUnreachableRoutes sol) := by
  classical
  rcases (isLPFeasible_iff inst (pruneUnreachableRoutes sol)).mp
    (pruneUnreachableRoutes_isLPFeasible hinst hfeas.isLPFeasible) with
    ⟨hout, hcon, hcap, hcust, hbal, hstor, _, hnonneg⟩
  rcases (isFeasibleMILP_iff inst sol).mp hfeas with ⟨_, _, _, _, _, _, hbin, _⟩
  rw [isFeasibleMILP_iff]
  refine ⟨hout, hcon, hcap, hcust, hbal, hstor, ?_, hnonneg⟩
  rw [isBinaryRoute_iff]; intro u w t v
  rw [pruneUnreachableRoutes_route_eq]; split_ifs
  · exact (isBinaryRoute_iff sol).mp hbin u w t v
  · left; rfl

/-- Pruning unreachable route edges preserves non-split MILP feasibility on any well-posed
instance. -/
theorem pruneUnreachableRoutes_isNonSplitFeasibleMILP [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hfeas : IsNonSplitFeasibleMILP inst sol) :
    IsNonSplitFeasibleMILP inst (pruneUnreachableRoutes sol) := by
  classical
  rw [isNonSplitFeasibleMILP_iff]
  refine ⟨pruneUnreachableRoutes_isFeasibleMILP hinst hfeas.isFeasibleMILP, ?_⟩
  rw [isNonSplitRouted_iff]; intro i t
  have hle : ∑ v : V, ∑ w : Option I, (pruneUnreachableRoutes sol).route v t (some i) w ≤
      ∑ v : V, ∑ w : Option I, sol.route v t (some i) w := by
    refine Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ ?_
    rw [pruneUnreachableRoutes_route_eq]; split_ifs
    · exact le_refl _
    · exact hfeas.isFeasibleMILP.isLPFeasible.2.2.2.2.2.2.1.route_nonneg v t (some i) w
  exact hle.trans ((isNonSplitRouted_iff sol).mp hfeas.isNonSplitRouted i t)

/-- Pruning unreachable active arcs strictly decreases the MMIRP objective whenever some
unreachable active arc has strictly positive travel cost. -/
theorem mmirpObjective_pruneUnreachableRoutes_lt [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hcon : IsRouteFlowConserved sol)
    (hroute : ∀ v t u w, 0 ≤ sol.route v t u w)
    {v₀ : V} {t₀ : Fin H} {u₀ w₀ : Option I}
    (harc : activeArc sol v₀ t₀ u₀ w₀) (hcost : 0 < inst.travelCost u₀ w₀)
    (hunreach : ¬ Relation.ReflTransGen (activeArc sol v₀ t₀) none u₀) :
    mmirpObjective inst (pruneUnreachableRoutes sol) < mmirpObjective inst sol := by
  classical
  have hfixed : fixedFleetCost inst (pruneUnreachableRoutes sol) = fixedFleetCost inst sol := by
    simp only [fixedFleetCost_apply]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun v _ ↦ ?_
    have hnone : Relation.ReflTransGen (activeArc sol v t) none none :=
      Relation.ReflTransGen.refl
    have hcut := (cut_route_eq_zero_of_reachable hcon hroute v t).1 none (some i) hnone
    rw [pruneUnreachableRoutes_route_eq]; split_ifs with hr
    · rfl
    · rw [hcut (fun hi ↦ hr ⟨hnone, hi⟩)]
  have hhold : inventoryHoldingCost inst (pruneUnreachableRoutes sol) =
      inventoryHoldingCost inst sol := by
    simp only [inventoryHoldingCost_apply, pruneUnreachableRoutes_inventory_eq]
  have hle_edge : ∀ t u w v,
      inst.travelCost u w * (pruneUnreachableRoutes sol).route v t u w ≤
        inst.travelCost u w * sol.route v t u w := fun t u w v ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (hinst.travelCost_nonneg u w)
    rw [pruneUnreachableRoutes_route_eq]; split_ifs
    · exact le_refl _
    · exact hroute v t u w
  have hlt_edge :
      inst.travelCost u₀ w₀ * (pruneUnreachableRoutes sol).route v₀ t₀ u₀ w₀ <
        inst.travelCost u₀ w₀ * sol.route v₀ t₀ u₀ w₀ := by
    have hnot : ¬ (Relation.ReflTransGen (activeArc sol v₀ t₀) none u₀ ∧
        Relation.ReflTransGen (activeArc sol v₀ t₀) none w₀) := fun h ↦ hunreach h.1
    rw [pruneUnreachableRoutes_route_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), mul_zero]
    exact mul_pos hcost ((activeArc_iff sol v₀ t₀ u₀ w₀).mp harc)
  have htrans : transportationCost inst (pruneUnreachableRoutes sol) <
      transportationCost inst sol := by
    simp only [transportationCost_apply]
    refine Finset.sum_lt_sum (fun t _ ↦ Finset.sum_le_sum fun u _ ↦
      Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun v _ ↦ hle_edge t u w v)
      ⟨t₀, Finset.mem_univ t₀, ?_⟩
    refine Finset.sum_lt_sum (fun u _ ↦ Finset.sum_le_sum fun w _ ↦
      Finset.sum_le_sum fun v _ ↦ hle_edge t₀ u w v) ⟨u₀, Finset.mem_univ u₀, ?_⟩
    refine Finset.sum_lt_sum (fun w _ ↦ Finset.sum_le_sum fun v _ ↦ hle_edge t₀ u₀ w v)
      ⟨w₀, Finset.mem_univ w₀, ?_⟩
    exact Finset.sum_lt_sum (fun v _ ↦ hle_edge t₀ u₀ w₀ v) ⟨v₀, Finset.mem_univ v₀, hlt_edge⟩
  rw [mmirpObjective_apply, mmirpObjective_apply, hfixed, hhold]
  linarith

/-- Any MILP-feasible solution containing an unreachable active arc with strictly positive travel
cost admits a strictly better MILP-feasible solution (preserving `IsNonSplitRouted`). -/
theorem exists_strictly_smaller_objective_of_disconnected_arc
    [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hfeas : IsFeasibleMILP inst sol)
    {v : V} {t : Fin H} {u w : Option I}
    (harc : activeArc sol v t u w) (hcost : 0 < inst.travelCost u w)
    (hunreach : ¬ Relation.ReflTransGen (activeArc sol v t) none u) :
    ∃ sol' : MMIRPSolution I P V H,
      IsFeasibleMILP inst sol' ∧
        (IsNonSplitRouted sol → IsNonSplitRouted sol') ∧
        mmirpObjective inst sol' < mmirpObjective inst sol := by
  refine ⟨pruneUnreachableRoutes sol, pruneUnreachableRoutes_isFeasibleMILP hinst hfeas,
    fun hns ↦ (pruneUnreachableRoutes_isNonSplitFeasibleMILP hinst ⟨hfeas, hns⟩).isNonSplitRouted,
    ?_⟩
  rcases (isFeasibleMILP_iff inst sol).mp hfeas with ⟨_, hcon, _, _, _, _, hbin, _⟩
  exact mmirpObjective_pruneUnreachableRoutes_lt hinst hcon
    hbin.isUnitIntervalRoute.route_nonneg harc hcost hunreach

/-- In any global minimizer of `mmirpObjective` over `IsFeasibleMILP` on a well-posed instance,
every active arc with strictly positive travel cost has both endpoints reachable from the
supplier `none`. -/
theorem reachable_from_supplier_of_isMin_mmirpObjective
    [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hfeas : IsFeasibleMILP inst sol)
    (hmin : ∀ sol' : MMIRPSolution I P V H, IsFeasibleMILP inst sol' →
      mmirpObjective inst sol ≤ mmirpObjective inst sol')
    {v : V} {t : Fin H} {u w : Option I}
    (hcost : 0 < inst.travelCost u w) (harc : activeArc sol v t u w) :
    Relation.ReflTransGen (activeArc sol v t) none u ∧
      Relation.ReflTransGen (activeArc sol v t) none w := by
  have hu : Relation.ReflTransGen (activeArc sol v t) none u := by
    by_contra hunreach
    rcases exists_strictly_smaller_objective_of_disconnected_arc hinst hfeas harc hcost hunreach
      with ⟨sol', hfeas', _, hlt⟩
    linarith [hmin sol' hfeas']
  exact ⟨hu, hu.tail harc⟩

/-- In any global minimizer of `mmirpObjective` over `IsNonSplitFeasibleMILP` on a well-posed
instance, every active arc with strictly positive travel cost has both endpoints reachable from the
supplier `none`. -/
theorem reachable_from_supplier_of_isMin_mmirpObjective_nonSplit
    [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {sol : MMIRPSolution I P V H}
    (hinst : inst.IsWellPosed) (hfeas : IsNonSplitFeasibleMILP inst sol)
    (hmin : ∀ sol' : MMIRPSolution I P V H, IsNonSplitFeasibleMILP inst sol' →
      mmirpObjective inst sol ≤ mmirpObjective inst sol')
    {v : V} {t : Fin H} {u w : Option I}
    (hcost : 0 < inst.travelCost u w) (harc : activeArc sol v t u w) :
    Relation.ReflTransGen (activeArc sol v t) none u ∧
      Relation.ReflTransGen (activeArc sol v t) none w := by
  have hu : Relation.ReflTransGen (activeArc sol v t) none u := by
    by_contra hunreach
    rcases exists_strictly_smaller_objective_of_disconnected_arc hinst hfeas.isFeasibleMILP
      harc hcost hunreach with ⟨sol', hfeas', hns', hlt⟩
    have hns_sol' : IsNonSplitFeasibleMILP inst sol' :=
      (isNonSplitFeasibleMILP_iff inst sol').mpr ⟨hfeas', hns' hfeas.isNonSplitRouted⟩
    linarith [hmin sol' hns_sol']
  exact ⟨hu, hu.tail harc⟩

end SubtourConnectivity

/-! ### Per-vehicle out-degree versus fleet-wide non-split routing (``) -/

section SplitVsNonSplitRouting

variable {I P V : Type*} {H : ℕ}

private def shuttle0Route (u w : Option (Fin 4)) : ℝ :=
  match u, w with | none, some 0 => 1 | some 0, none => 1 | _, _ => 0

private lemma shuttle0Route_binary (u w : Option (Fin 4)) :
    shuttle0Route u w = 0 ∨ shuttle0Route u w = 1 := by
  rcases u with _ | i <;> rcases w with _ | j <;>
    [left; fin_cases j; fin_cases i; fin_cases i <;> fin_cases j] <;> simp [shuttle0Route]

private lemma shuttle0Route_out_sum (u : Option (Fin 4)) :
    ∑ w : Option (Fin 4), shuttle0Route u w ≤ 1 := by
  rw [Fintype.sum_option, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [shuttle0Route]; fin_cases i <;> norm_num [shuttle0Route]]

private lemma shuttle0Route_flow (u : Option (Fin 4)) :
    (∑ w : Option (Fin 4), shuttle0Route u w) - ∑ j : Option (Fin 4), shuttle0Route j u = 0 := by
  rw [Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_four, Fin.sum_univ_four]
  rcases u with _ | i <;> [norm_num [shuttle0Route]; fin_cases i <;> norm_num [shuttle0Route]]

private def shuttle0Load (q0 q1 : ℝ) (p : Fin 2) (u w : Option (Fin 4)) : ℝ :=
  match u, w with | none, some 0 => ![q0, q1] p | _, _ => 0

private lemma shuttle0Load_nonneg (q0 q1 : ℝ) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (p : Fin 2) (u w : Option (Fin 4)) : 0 ≤ shuttle0Load q0 q1 p u w := by
  rcases u with _ | i <;> rcases w with _ | j
  · exact le_refl 0
  · fin_cases j <;> first | exact le_refl 0 | fin_cases p <;> [exact hq0; exact hq1]
  · fin_cases i <;> exact le_refl 0
  · fin_cases i <;> fin_cases j <;> exact le_refl 0

private lemma shuttle0Load_net_some (q0 q1 : ℝ) (p : Fin 2) (i : Fin 4) :
    (∑ j : Option (Fin 4), shuttle0Load q0 q1 p j (some i)) -
        ∑ k : Option (Fin 4), shuttle0Load q0 q1 p (some i) k =
      if i.val = 0 then ![q0, q1] p else 0 := by
  simp_rw [Fintype.sum_option, Fin.sum_univ_four]
  fin_cases i <;> simp [shuttle0Load]

private lemma shuttle0Load_cap (q0 q1 q : ℝ) (htot : ∑ p : Fin 2, ![1, 2] p * ![q0, q1] p ≤ q)
    (hq : 0 ≤ q) (u w : Option (Fin 4)) :
    ∑ p : Fin 2, ![1, 2] p * shuttle0Load q0 q1 p u w ≤ q * shuttle0Route u w := by
  rw [Fin.sum_univ_two] at htot ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at htot ⊢
  rcases u with _ | i <;> rcases w with _ | j
  · simp [shuttle0Load, shuttle0Route]
  · fin_cases j <;> simp [shuttle0Load, shuttle0Route]
    simpa [shuttle0Load, shuttle0Route] using htot
  · fin_cases i <;> simp [shuttle0Load, shuttle0Route, hq]
  · fin_cases i <;> fin_cases j <;> simp [shuttle0Load, shuttle0Route]

private noncomputable def splitDeliv (t i : Fin 4) (p : Fin 2) : ℝ :=
  if t.val = 0 ∧ i.val = 0 then (if p.val = 0 then 11 else 3)
  else explanatoryExampleDemand i t p

private noncomputable def splitVisitCounterexampleSol :
    MMIRPSolution (Fin 4) (Fin 2) (Fin 2) 4 where
  route v t u w :=
    if v.val = 0 then (if t.val = 0 then shuttle0Route u w else 0) else tour4Route u w
  load v t p u w :=
    if v.val = 0 then (if t.val = 0 then shuttle0Load 11 3 p u w else 0)
    else tour4Load (splitDeliv t) p u w
  inventory _ _ _ := 0

private lemma splitVisitCounterexampleSol_route_zero_zero {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val = 0) :
    splitVisitCounterexampleSol.route v t = shuttle0Route := by
  funext u w; simp only [splitVisitCounterexampleSol, eq_true hv, eq_true ht, ite_true]

private lemma splitVisitCounterexampleSol_route_zero_ne {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val ≠ 0) :
    splitVisitCounterexampleSol.route v t = fun _ _ ↦ 0 := by
  funext u w; simp only [splitVisitCounterexampleSol, eq_true hv, eq_false ht, ite_true, ite_false]

private lemma splitVisitCounterexampleSol_route_one {v : Fin 2} (hv : v.val ≠ 0) (t : Fin 4) :
    splitVisitCounterexampleSol.route v t = tour4Route := by
  funext u w; simp only [splitVisitCounterexampleSol, eq_false hv, ite_false]

private lemma splitVisitCounterexampleSol_load_zero_zero {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val = 0) :
    splitVisitCounterexampleSol.load v t = shuttle0Load 11 3 := by
  funext p u w; simp only [splitVisitCounterexampleSol, eq_true hv, eq_true ht, ite_true]

private lemma splitVisitCounterexampleSol_load_zero_ne {v : Fin 2} {t : Fin 4}
    (hv : v.val = 0) (ht : t.val ≠ 0) :
    splitVisitCounterexampleSol.load v t = fun _ _ _ ↦ 0 := by
  funext p u w
  simp only [splitVisitCounterexampleSol, eq_true hv, eq_false ht, ite_true, ite_false]

private lemma splitVisitCounterexampleSol_load_one {v : Fin 2} (hv : v.val ≠ 0) (t : Fin 4) :
    splitVisitCounterexampleSol.load v t = tour4Load (splitDeliv t) := by
  funext p u w; simp only [splitVisitCounterexampleSol, eq_false hv, ite_false]

private lemma splitDeliv_nonneg (t i : Fin 4) (p : Fin 2) : 0 ≤ splitDeliv t i p := by
  fin_cases t <;> fin_cases i <;> fin_cases p <;>
    norm_num [splitDeliv, explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
      explanatoryExampleDemand_two, explanatoryExampleDemand_three]

private lemma splitVisitCounterexampleSol_isFeasible :
    IsFeasibleMILP explanatoryExampleInst splitVisitCounterexampleSol := by
  rw [isFeasibleMILP_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isOutDegreeBounded_iff]; intro u t v
    by_cases hv : v.val = 0
    · by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_route_zero_zero hv ht]; exact shuttle0Route_out_sum u
      · rw [splitVisitCounterexampleSol_route_zero_ne hv ht]; simp
    · rw [splitVisitCounterexampleSol_route_one hv]; exact (tour4Route_out_sum u).le
  · rw [isRouteFlowConserved_iff]; intro u t v
    by_cases hv : v.val = 0
    · by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_route_zero_zero hv ht]; exact shuttle0Route_flow u
      · rw [splitVisitCounterexampleSol_route_zero_ne hv ht]; simp
    · rw [splitVisitCounterexampleSol_route_one hv, tour4Route_out_sum u, tour4Route_in_sum u,
        sub_self]
  · rw [isVehicleCapacityBounded_iff]; intro u w t v
    simp only [explanatoryExampleInst_prodWeight, explanatoryExampleInst_vehicleCap]
    by_cases hv : v.val = 0
    · obtain rfl : v = 0 := Fin.ext hv
      simp only [Matrix.cons_val_zero]
      by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_load_zero_zero rfl ht,
          splitVisitCounterexampleSol_route_zero_zero rfl ht]
        exact shuttle0Load_cap 11 3 300 (by rw [Fin.sum_univ_two]; norm_num) (by norm_num) u w
      · rw [splitVisitCounterexampleSol_load_zero_ne rfl ht,
          splitVisitCounterexampleSol_route_zero_ne rfl ht]; simp
    · obtain rfl : v = 1 := Fin.ext (by omega)
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [splitVisitCounterexampleSol_load_one (by decide),
        splitVisitCounterexampleSol_route_one (by decide)]
      refine tour4Load_cap (splitDeliv t) 400 (splitDeliv_nonneg t) ?_ (by norm_num) u w
      rw [Fin.sum_univ_two]
      fin_cases t <;> norm_num [splitDeliv, explanatoryExampleDemand_zero,
        explanatoryExampleDemand_one, explanatoryExampleDemand_two, explanatoryExampleDemand_three]
  · rw [isCustomerFlowNonneg_iff]; intro i t v p
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub]
    refine mul_nonneg (by fin_cases p <;> norm_num) ?_
    by_cases hv : v.val = 0
    · by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_load_zero_zero hv ht, shuttle0Load_net_some]
        fin_cases i <;> fin_cases p <;> norm_num
      · rw [splitVisitCounterexampleSol_load_zero_ne hv ht]; simp
    · rw [splitVisitCounterexampleSol_load_one hv, tour4Load_net_some]
      exact splitDeliv_nonneg t i p
  · rw [isInventoryBalanced_iff]
    refine ⟨fun i p ↦ by simp [splitVisitCounterexampleSol], fun i t p ↦ ?_⟩
    rw [netNodeDelivery_apply, Fin.sum_univ_two]
    simp only [netVehicleDelivery_apply, explanatoryExampleInst_demand]
    rw [splitVisitCounterexampleSol_load_one (by decide : (1 : Fin 2).val ≠ 0),
      tour4Load_net_some]
    have hinv0 : ∀ k, splitVisitCounterexampleSol.inventory i k p = 0 := fun _ ↦ rfl
    rw [hinv0, hinv0, sub_self, zero_add]
    by_cases ht : t.val = 0
    · rw [splitVisitCounterexampleSol_load_zero_zero rfl ht, shuttle0Load_net_some]
      obtain rfl : t = 0 := Fin.ext ht
      fin_cases i <;> fin_cases p <;> norm_num [splitDeliv,
        explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
        explanatoryExampleDemand_two, explanatoryExampleDemand_three]
    · rw [splitVisitCounterexampleSol_load_zero_ne rfl ht]
      simp only [Finset.sum_const_zero, sub_self, zero_add]
      fin_cases t
      · exact absurd rfl ht
      all_goals
        fin_cases i <;> fin_cases p <;> norm_num [splitDeliv,
          explanatoryExampleDemand_zero, explanatoryExampleDemand_one,
          explanatoryExampleDemand_two, explanatoryExampleDemand_three]
  · rw [isStorageCapacityBounded_iff]; intro i t; norm_num [splitVisitCounterexampleSol]
  · rw [isBinaryRoute_iff]; intro u w t v
    by_cases hv : v.val = 0
    · by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_route_zero_zero hv ht]; exact shuttle0Route_binary u w
      · rw [splitVisitCounterexampleSol_route_zero_ne hv ht]; left; rfl
    · rw [splitVisitCounterexampleSol_route_one hv]; exact tour4Route_binary u w
  · rw [isNonnegLoadInventory_iff]
    refine ⟨fun _ _ _ ↦ le_refl 0, fun u w p t v ↦ ?_⟩
    by_cases hv : v.val = 0
    · by_cases ht : t.val = 0
      · rw [splitVisitCounterexampleSol_load_zero_zero hv ht]
        exact shuttle0Load_nonneg 11 3 (by norm_num) (by norm_num) p u w
      · rw [splitVisitCounterexampleSol_load_zero_ne hv ht]
    · rw [splitVisitCounterexampleSol_load_one hv]
      exact tour4Load_nonneg (splitDeliv t) (splitDeliv_nonneg t) p u w

/-- The per-vehicle out-degree constraint `IsOutDegreeBounded` in `IsFeasibleMILP` allows split
customer visits across distinct vehicles: on `explanatoryExampleInst`, there is a feasible MILP
solution in which both vehicles visit customer `0` in period `0`. -/
theorem exists_split_visit_isFeasibleMILP_explanatoryExample :
    ∃ sol : MMIRPSolution (Fin 4) (Fin 2) (Fin 2) 4,
      IsFeasibleMILP explanatoryExampleInst sol ∧
        ¬ IsNonSplitRouted sol ∧
        ∑ v : Fin 2, ∑ w : Option (Fin 4), sol.route v 0 (some 0) w = 2 := by
  refine ⟨splitVisitCounterexampleSol, splitVisitCounterexampleSol_isFeasible, ?_⟩
  have hsum : ∑ v : Fin 2, ∑ w : Option (Fin 4),
      splitVisitCounterexampleSol.route v 0 (some 0) w = 2 := by
    rw [Fin.sum_univ_two, Fintype.sum_option, Fintype.sum_option, Fin.sum_univ_four,
      Fin.sum_univ_four]
    norm_num [splitVisitCounterexampleSol, shuttle0Route, tour4Route]
  refine ⟨?_, hsum⟩
  intro hns
  have hle := (isNonSplitRouted_iff splitVisitCounterexampleSol).mp hns 0 0
  linarith

/-- Fleet-wide non-split customer routing `IsNonSplitRouted` implies the per-vehicle out-degree
bound at every customer `some i` whenever route variables are nonnegative. -/
theorem isOutDegreeBounded_customer_of_isNonSplitRouted [Fintype I] [Fintype V]
    {sol : MMIRPSolution I P V H}
    (hns : IsNonSplitRouted sol) (hnonneg : ∀ v t u w, 0 ≤ sol.route v t u w)
    (i : I) (t : Fin H) (v : V) :
    ∑ w : Option I, sol.route v t (some i) w ≤ 1 := by
  have hle : ∑ w : Option I, sol.route v t (some i) w ≤
      ∑ v' : V, ∑ w : Option I, sol.route v' t (some i) w :=
    Finset.single_le_sum (f := fun v' ↦ ∑ w : Option I, sol.route v' t (some i) w)
      (fun v' _ ↦ Finset.sum_nonneg fun w _ ↦ hnonneg v' t (some i) w) (Finset.mem_univ v)
  exact hle.trans ((isNonSplitRouted_iff sol).mp hns i t)

/-- Under fleet-wide non-split routing `IsNonSplitRouted` and binary route variables
`IsBinaryRoute`, at most one vehicle has an active outgoing arc from customer `some i` in period
`t`. -/
theorem subsingleton_activeVehicle_customer_of_isNonSplitRouted [Fintype I] [Fintype V]
    {sol : MMIRPSolution I P V H}
    (hns : IsNonSplitRouted sol) (hbin : IsBinaryRoute sol)
    (i : I) (t : Fin H) :
    Subsingleton {v : V // ∃ w : Option I, activeArc sol v t (some i) w} := by
  classical
  constructor
  rintro ⟨v₁, w₁, h₁⟩ ⟨v₂, w₂, h₂⟩
  apply Subtype.ext
  by_contra hne
  have hnonneg : ∀ v t u w, 0 ≤ sol.route v t u w := hbin.isUnitIntervalRoute.route_nonneg
  have hone₁ : sol.route v₁ t (some i) w₁ = 1 := by
    rcases (isBinaryRoute_iff sol).mp hbin (some i) w₁ t v₁ with h0 | h1
    · rw [activeArc_iff] at h₁
      linarith
    · exact h1
  have hone₂ : sol.route v₂ t (some i) w₂ = 1 := by
    rcases (isBinaryRoute_iff sol).mp hbin (some i) w₂ t v₂ with h0 | h1
    · rw [activeArc_iff] at h₂
      linarith
    · exact h1
  have hsum₁ : 1 ≤ ∑ w : Option I, sol.route v₁ t (some i) w := by
    rw [← hone₁]
    exact Finset.single_le_sum (fun w _ ↦ hnonneg v₁ t (some i) w) (Finset.mem_univ w₁)
  have hsum₂ : 1 ≤ ∑ w : Option I, sol.route v₂ t (some i) w := by
    rw [← hone₂]
    exact Finset.single_le_sum (fun w _ ↦ hnonneg v₂ t (some i) w) (Finset.mem_univ w₂)
  have hpair : ∑ v ∈ ({v₁, v₂} : Finset V), ∑ w : Option I, sol.route v t (some i) w ≤
      ∑ v : V, ∑ w : Option I, sol.route v t (some i) w :=
    Finset.sum_le_univ_sum_of_nonneg fun v ↦ Finset.sum_nonneg fun w _ ↦ hnonneg v t (some i) w
  rw [Finset.sum_pair hne] at hpair
  linarith [(isNonSplitRouted_iff sol).mp hns i t]

end SplitVsNonSplitRouting

/-! ### Linear-programming relaxation lower bound -/

section LPRelaxation

variable {I P V : Type*} {H : ℕ}

/-- Any valid lower bound on `mmirpObjective` over all LP-feasible solutions is also a valid lower
bound on `mmirpObjective` for every MILP-feasible solution. -/
theorem le_mmirpObjective_of_lpLowerBound [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {lb : ℝ}
    (hlp : ∀ lpSol : MMIRPSolution I P V H,
      IsLPFeasible inst lpSol → lb ≤ mmirpObjective inst lpSol)
    {sol : MMIRPSolution I P V H} (hfeas : IsFeasibleMILP inst sol) :
    lb ≤ mmirpObjective inst sol :=
  hlp sol hfeas.isLPFeasible

/-- Any valid lower bound on `mmirpObjective` over all LP-feasible solutions is also a valid lower
bound on `mmirpObjective` for every non-split MILP-feasible solution. -/
theorem le_mmirpObjective_of_lpLowerBound_nonSplit [Fintype I] [Fintype P] [Fintype V]
    {inst : MMIRPInstance I P V H} {lb : ℝ}
    (hlp : ∀ lpSol : MMIRPSolution I P V H,
      IsLPFeasible inst lpSol → lb ≤ mmirpObjective inst lpSol)
    {sol : MMIRPSolution I P V H} (hfeas : IsNonSplitFeasibleMILP inst sol) :
    lb ≤ mmirpObjective inst sol :=
  hlp sol hfeas.isFeasibleMILP.isLPFeasible

end LPRelaxation

end Papers.arxiv_2104_09031
