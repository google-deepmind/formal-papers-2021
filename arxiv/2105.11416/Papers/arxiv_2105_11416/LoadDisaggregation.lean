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

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2105_11416.StaticModels

import PaperLib.Optimization.LinearProgramming.UnrestrictedDual
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Flexible Consumer Load Disaggregation and Hub-Spoke Virtual-Link Equivalence

Formalization of the static electricity market clearing formulation with a flexible consumer
capable of spatial load disaggregation (`\eqref{opt:disagg}`), its partial Lagrangian profit
decomposition (`\eqref{eq:disagg_lagrange}`), unconditional strong linear programming duality for
competitive equilibrium prices, revenue adequacy, cost recovery, flexible nodal price upper bounds,
the equivalent hub-spoke virtual-link clearing formulation (`\eqref{opt:disagg_vl}`), prosumer
profit identity, and a concrete non-injectivity witness when a self-shift variable at the hub is
not excluded, from Sections 2.3–2.4 of Zhang and Zavala (`arXiv:2105.11416v3`).

## Main declarations

- `FlexDisaggGrid`, `FlexDisaggGrid.Nonneg`, `DisaggSol`, `IsFeasibleDisagg`, `disaggObj`,
  `IsOptimalDisagg`: spatial load disaggregation clearing problem `\eqref{opt:disagg}`.
- `flexConsumerProfit`, `flexSupplierProfit`, `flexDirEdgeProfit`, `disaggLagrangian`,
  `disaggLagrangian_eq_neg_sum_profits`, `IsDisaggCompetitiveEquilibrium`,
  `exists_disaggCompetitiveEquilibrium_of_isOptimalDisagg`,
  `exists_disaggCompetitiveEquilibrium_of_nonneg`, `disagg_revenue_adequacy`,
  `disagg_cost_recovery`, `disagg_supplier_price_ge`, `disagg_cleared_price_le`,
  `disagg_cleared_price_bounds`: Lagrangian profit decomposition, strong LP duality, economic
  properties, and cleared supplier/consumer nodal price bounds across allowed nodes.
- `HubVLSol`, `IsFeasibleHubVL`, `hubVLObj`, `IsOptimalHubVL`, `disagg_equiv_hubVL`,
  `isFeasibleHubVL_iff`, `hubVLObj_eq_disaggObj`, `isOptimalHubVL_iff`, `hubVLLagrangian`,
  `hubVLLagrangian_eq_neg_sum_profits`, `hubVL_prosumer_profit_eq`,
  `exists_counterexample_hubVL_self_shift_not_injective`: hub-spoke virtual-link clearing problem
  `\eqref{opt:disagg_vl}`, bijection, prosumer profit identity, and self-shift witness.

## Source correspondence

- Load disaggregation `\eqref{opt:disagg}`, partial Lagrangian `\eqref{eq:disagg_lagrange}`,
  subproblems `\eqref{opt:load_max}`–`\eqref{opt:trans_max}`, and price bounds (Section 2.3):
  `FlexDisaggGrid`, `DisaggSol`, `IsFeasibleDisagg`, `disaggObj`, `disaggLagrangian`,
  `disaggLagrangian_eq_neg_sum_profits`, `IsDisaggCompetitiveEquilibrium`,
  `exists_disaggCompetitiveEquilibrium_of_isOptimalDisagg`, `disagg_revenue_adequacy`,
  `disagg_cost_recovery`, `disagg_supplier_price_ge`, `disagg_cleared_price_le`,
  `disagg_cleared_price_bounds`.
- Hub-spoke virtual links `\eqref{opt:disagg_vl}`, Lagrangian `\eqref{eq:lagrange_vl_single}`,
  bijection, and prosumer profit identity (Section 2.4): `HubVLSol`, `IsFeasibleHubVL`, `hubVLObj`,
  `disagg_equiv_hubVL`, `isFeasibleHubVL_iff`, `hubVLObj_eq_disaggObj`, `isOptimalHubVL_iff`,
  `hubVLLagrangian`, `hubVL_prosumer_profit_eq`.

## Formalization Notes

- In Section 2.4 (`\eqref{opt:disagg_vl}`), writing `\delta_{n_h, n}` over all `n \in \mathcal{N}_d`
  including a free self-shift variable `\delta_{n_h, n_h} \ge 0` breaks injectivity of the map to
  disaggregated loads (`exists_counterexample_hubVL_self_shift_not_injective`); indexing virtual
  links over alternate nodes `\mathcal{N}_d \setminus \{n_h\}` yields an exact bijection
  (`disagg_equiv_hubVL`).
-/

public section

namespace Papers.arxiv_2105_11416

open scoped Matrix

/-! ### 1. Flexible Consumer Load Disaggregation Formulation -/

/-- A static electricity market with a flexible consumer that can disaggregate its requested
demand across a subset `allowedNodes` of grid buses containing reference `hub`. -/
@[ext]
structure FlexDisaggGrid (N S L : Type*) where
  /-- Grid node to which each supplier is connected. -/
  supplierNode : S → N
  /-- Marginal bid price `\alpha^p_i` offered by each supplier. -/
  bidPriceP : S → ℝ
  /-- Maximum active power generation capacity `\bar{p}_i` of each supplier. -/
  capP : S → ℝ
  /-- Sending node `\mathrm{snd}(l)` of each transmission line. -/
  snd : L → N
  /-- Receiving node `\mathrm{rec}(l)` of each transmission line. -/
  recNode : L → N
  /-- Electrical susceptance `B_l` of each transmission line in the DC power flow model. -/
  susceptance : L → ℝ
  /-- Marginal transmission service bid price `\alpha^f_l` of each line. -/
  bidPriceF : L → ℝ
  /-- Symmetric phase-angle difference bound `\Delta\bar{\theta}_l` across each line. -/
  angleLimit : L → ℝ
  /-- Reference (hub) node `n_h` of the flexible consumer. -/
  hub : N
  /-- Set of allowed delivery nodes `\mathcal{N}_d \subseteq \mathcal{N}` for the consumer. -/
  allowedNodes : Finset N
  /-- Marginal bid price `\alpha^d` of the flexible consumer. -/
  bidPriceD : ℝ
  /-- Total requested demand capacity `\bar{d}` of the flexible consumer. -/
  capD : ℝ

/-- Standing nonnegativity and hub-membership conditions for a `FlexDisaggGrid`. -/
def FlexDisaggGrid.Nonneg {N S L : Type*} (G : FlexDisaggGrid N S L) : Prop :=
  G.hub ∈ G.allowedNodes ∧ (∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
  (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l) ∧
  0 ≤ G.bidPriceD ∧ 0 ≤ G.capD

lemma FlexDisaggGrid.nonneg_def {N S L : Type*} (G : FlexDisaggGrid N S L) :
    G.Nonneg = (G.hub ∈ G.allowedNodes ∧ (∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
      (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l) ∧
      0 ≤ G.bidPriceD ∧ 0 ≤ G.capD) := by rfl

@[simp, grind =]
lemma FlexDisaggGrid.nonneg_iff {N S L : Type*} (G : FlexDisaggGrid N S L) :
    G.Nonneg ↔ G.hub ∈ G.allowedNodes ∧ (∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
      (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l) ∧
      0 ≤ G.bidPriceD ∧ 0 ≤ G.capD := by rfl

section FlexDirEdges
variable {N S L : Type*} (G : FlexDisaggGrid N S L)

/-- Sending node of a directed transmission edge `k : DirEdge L` in `G`. -/
def flexDirSnd (k : DirEdge L) : N := if k.2 then G.snd k.1 else G.recNode k.1

/-- Receiving node of a directed transmission edge `k : DirEdge L` in `G`. -/
def flexDirRec (k : DirEdge L) : N := if k.2 then G.recNode k.1 else G.snd k.1

/-- Transmission bid price of a directed edge `k : DirEdge L` in `G`. -/
def flexDirBidPrice (k : DirEdge L) : ℝ := G.bidPriceF k.1

@[simp, grind =] lemma flexDirSnd_true (l : L) : flexDirSnd G (l, true) = G.snd l := by rfl
@[simp, grind =] lemma flexDirSnd_false (l : L) : flexDirSnd G (l, false) = G.recNode l := by rfl
@[simp, grind =] lemma flexDirRec_true (l : L) : flexDirRec G (l, true) = G.recNode l := by rfl
@[simp, grind =] lemma flexDirRec_false (l : L) : flexDirRec G (l, false) = G.snd l := by rfl
@[simp, grind =] lemma flexDirBidPrice_apply (k : DirEdge L) :
    flexDirBidPrice G k = G.bidPriceF k.1 := by rfl

end FlexDirEdges

/-- Primal decision variables for the spatial load disaggregation market clearing problem. -/
@[ext]
structure DisaggSol {N : Type*} (allowedNodes : Finset N) (S L : Type*) where
  /-- Partial demand `d_n` delivered at each allowed node `n \in \mathcal{N}_d`. -/
  d : allowedNodes → ℝ
  /-- Cleared generation `p_i` at each supplier. -/
  p : S → ℝ
  /-- Nonnegative directed power flow `f_k` on each directed transmission edge. -/
  f : DirEdge L → ℝ
  /-- Voltage phase angle `\theta_n` at each node. -/
  θ : N → ℝ

/-- Nodal demand withdrawn at bus `n` under a disaggregated demand vector `d : allowedNodes → ℝ`. -/
def disaggNodeDemand {N : Type*} [DecidableEq N] (allowedNodes : Finset N)
    (d : allowedNodes → ℝ) (n : N) : ℝ :=
  if hn : n ∈ allowedNodes then d ⟨n, hn⟩ else 0

@[simp, grind =]
lemma disaggNodeDemand_of_mem {N : Type*} [DecidableEq N] {allowedNodes : Finset N}
    (d : allowedNodes → ℝ) {n : N} (hn : n ∈ allowedNodes) :
    disaggNodeDemand allowedNodes d n = d ⟨n, hn⟩ := by
  dsimp [disaggNodeDemand]; split_ifs; rfl

@[simp, grind =]
lemma disaggNodeDemand_of_notMem {N : Type*} [DecidableEq N] {allowedNodes : Finset N}
    (d : allowedNodes → ℝ) {n : N} (hn : n ∉ allowedNodes) :
    disaggNodeDemand allowedNodes d n = 0 := by
  dsimp [disaggNodeDemand]; simp [hn]

/-- Feasibility predicate for the spatial load disaggregation clearing problem. -/
@[ext]
structure IsFeasibleDisagg {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) : Prop where
  /-- Nodal power balance at every node `n \in \mathcal{N}`. -/
  balance : ∀ n : N, (∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
    (∑ k with flexDirSnd G k = n, x.f k) + disaggNodeDemand G.allowedNodes x.d n
  /-- Total disaggregated load is nonnegative. -/
  total_d_nonneg : 0 ≤ ∑ n : G.allowedNodes, x.d n
  /-- Total disaggregated load does not exceed requested capacity `\bar{d}`. -/
  total_d_le : (∑ n : G.allowedNodes, x.d n) ≤ G.capD
  /-- Partial demand at each allowed node is nonnegative. -/
  d_nonneg : ∀ n : G.allowedNodes, 0 ≤ x.d n
  /-- DC power flow equation on every transmission line. -/
  kvl : ∀ l : L, x.f (l, true) - x.f (l, false) =
    G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))
  /-- Nonnegativity of cleared supply. -/
  p_nonneg : ∀ i : S, 0 ≤ x.p i
  /-- Upper capacity bound on cleared supply. -/
  p_le : ∀ i : S, x.p i ≤ G.capP i
  /-- Lower phase-angle difference bound on every line. -/
  angle_lower : ∀ l : L, -G.angleLimit l ≤ x.θ (G.recNode l) - x.θ (G.snd l)
  /-- Upper phase-angle difference bound on every line. -/
  angle_upper : ∀ l : L, x.θ (G.recNode l) - x.θ (G.snd l) ≤ G.angleLimit l
  /-- Nonnegativity of directed edge flows. -/
  f_nonneg : ∀ k : DirEdge L, 0 ≤ x.f k

/-- Negative social surplus for the spatial load disaggregation formulation. -/
def disaggObj {N S L : Type*} [Fintype S] [Fintype L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) : ℝ :=
  (∑ i, G.bidPriceP i * x.p i) + (∑ k, flexDirBidPrice G k * x.f k) -
    G.bidPriceD * ∑ n : G.allowedNodes, x.d n

lemma disaggObj_def {N S L : Type*} [Fintype S] [Fintype L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    disaggObj G x = (∑ i, G.bidPriceP i * x.p i) + (∑ k, flexDirBidPrice G k * x.f k) -
      G.bidPriceD * ∑ n : G.allowedNodes, x.d n := by rfl

/-- Global optimality predicate for the spatial load disaggregation problem. -/
def IsOptimalDisagg {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) : Prop :=
  IsFeasibleDisagg G x ∧ ∀ y, IsFeasibleDisagg G y → disaggObj G x ≤ disaggObj G y

@[simp, grind =]
lemma isOptimalDisagg_iff {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    IsOptimalDisagg G x ↔
      IsFeasibleDisagg G x ∧ ∀ y, IsFeasibleDisagg G y → disaggObj G x ≤ disaggObj G y := by rfl

/-! ### 2. Disaggregation Lagrangian, Strong LP Duality, and Economic Properties -/

section DisaggProfits
variable {N S L : Type*} (G : FlexDisaggGrid N S L) (π : N → ℝ)

/-- Profit `\phi^d(\pi, d) = \sum_{n \in \mathcal{N}_d} (\alpha^d - \pi_n) d_n` of the flexible
consumer. -/
def flexConsumerProfit (d : G.allowedNodes → ℝ) : ℝ :=
  ∑ n : G.allowedNodes, (G.bidPriceD - π n.1) * d n

/-- Profit `\phi^p_i` of supplier `i` in `FlexDisaggGrid`. -/
def flexSupplierProfit (p : S → ℝ) (i : S) : ℝ := (π (G.supplierNode i) - G.bidPriceP i) * p i

/-- Profit `\phi^f_k` of directed transmission edge `k` in `FlexDisaggGrid`. -/
def flexDirEdgeProfit (f : DirEdge L → ℝ) (k : DirEdge L) : ℝ :=
  (π (flexDirRec G k) - π (flexDirSnd G k) - flexDirBidPrice G k) * f k

lemma flexConsumerProfit_def (d : G.allowedNodes → ℝ) :
    flexConsumerProfit G π d = ∑ n : G.allowedNodes, (G.bidPriceD - π n.1) * d n := by rfl
lemma flexSupplierProfit_def (p : S → ℝ) (i : S) :
    flexSupplierProfit G π p i = (π (G.supplierNode i) - G.bidPriceP i) * p i := by rfl
lemma flexDirEdgeProfit_def (f : DirEdge L → ℝ) (k : DirEdge L) :
    flexDirEdgeProfit G π f k =
      (π (flexDirRec G k) - π (flexDirSnd G k) - flexDirBidPrice G k) * f k := by rfl

end DisaggProfits

/-- Partial Lagrangian dualizing nodal power balance with multipliers `\pi`. -/
def disaggLagrangian {N S L : Type*} [Fintype N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ) : ℝ :=
  disaggObj G x - ∑ n : N, π n *
    ((∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
      (∑ k with flexDirSnd G k = n, x.f k) - disaggNodeDemand G.allowedNodes x.d n)

lemma disaggLagrangian_def {N S L : Type*} [Fintype N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ) :
    disaggLagrangian G x π = disaggObj G x - ∑ n : N, π n *
      ((∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
        (∑ k with flexDirSnd G k = n, x.f k) - disaggNodeDemand G.allowedNodes x.d n) := by rfl

private lemma sum_node_mul_filter {α N : Type*} [Fintype α] [Fintype N] [DecidableEq N]
    (loc : α → N) (π : N → ℝ) (g : α → ℝ) :
    (∑ n : N, π n * ∑ a with loc a = n, g a) = ∑ a : α, π (loc a) * g a := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset N)) (fun _ _ => Finset.mem_univ _) (fun a => π (loc a) * g a)]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ ha => by rw [(Finset.mem_filter.mp ha).2]

private lemma sum_pi_disaggNodeDemand {N : Type*} [Fintype N] [DecidableEq N]
    (allowedNodes : Finset N) (π : N → ℝ) (d : allowedNodes → ℝ) :
    (∑ n : N, π n * disaggNodeDemand allowedNodes d n) = ∑ m : allowedNodes, π m.1 * d m := by
  rw [← Finset.sum_subset (Finset.subset_univ allowedNodes) fun n _ hn => by
      rw [disaggNodeDemand_of_notMem d hn, mul_zero],
    ← Finset.sum_coe_sort allowedNodes]
  exact Finset.sum_congr rfl fun m _ => by rw [disaggNodeDemand_of_mem d m.2]

/-- Exact profit decomposition of `disaggLagrangian`. -/
theorem disaggLagrangian_eq_neg_sum_profits {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    [DecidableEq N] (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ) :
    disaggLagrangian G x π =
      -flexConsumerProfit G π x.d - (∑ i, flexSupplierProfit G π x.p i) -
        (∑ k, flexDirEdgeProfit G π x.f k) := by
  rw [disaggLagrangian_def, disaggObj_def, flexConsumerProfit_def, Finset.mul_sum]
  simp only [flexSupplierProfit_def, flexDirEdgeProfit_def, sub_mul, Finset.sum_sub_distrib]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_node_mul_filter (flexDirRec G) π x.f, sum_node_mul_filter G.supplierNode π x.p,
    sum_node_mul_filter (flexDirSnd G) π x.f, sum_pi_disaggNodeDemand G.allowedNodes π x.d]
  ring

private lemma disaggLagrangian_eq_obj_of_balance {N S L : Type*} [Fintype N] [Fintype S]
    [Fintype L] [DecidableEq N] (G : FlexDisaggGrid N S L)
    (x : DisaggSol G.allowedNodes S L) (π : N → ℝ)
    (hbal : ∀ n : N, (∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
      (∑ k with flexDirSnd G k = n, x.f k) + disaggNodeDemand G.allowedNodes x.d n) :
    disaggLagrangian G x π = disaggObj G x := by
  rw [disaggLagrangian_def, Finset.sum_eq_zero (fun n _ => ?_), sub_zero]
  rw [show (∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
    (∑ k with flexDirSnd G k = n, x.f k) - disaggNodeDemand G.allowedNodes x.d n = 0 by
    linarith [hbal n], mul_zero]

/-- Revenue adequacy for the flexible-consumer load disaggregation market: on any nodal-balanced
allocation, flexible consumer payments equal total supplier and transmission revenues. -/
theorem disagg_revenue_adequacy {N S L : Type*} [Finite N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ)
    (hbal : ∀ n : N, (∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
      (∑ k with flexDirSnd G k = n, x.f k) + disaggNodeDemand G.allowedNodes x.d n) :
    (∑ n : G.allowedNodes, π n.1 * x.d n) = (∑ i, π (G.supplierNode i) * x.p i) +
      (∑ k, (π (flexDirRec G k) - π (flexDirSnd G k)) * x.f k) := by
  cases nonempty_fintype N
  have h1 := disaggLagrangian_eq_obj_of_balance G x π hbal
  have h2 := disaggLagrangian_eq_neg_sum_profits G x π
  rw [disaggObj_def, Finset.mul_sum] at h1
  simp only [flexConsumerProfit_def, flexSupplierProfit_def, flexDirEdgeProfit_def, sub_mul,
    Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-- Competitive equilibrium for the spatial load disaggregation market: primal feasibility together
with profit maximization for the flexible consumer, suppliers, and DC-constrained transmission
network. -/
def IsDisaggCompetitiveEquilibrium {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ) : Prop :=
  IsFeasibleDisagg G x ∧
  (∀ d' : G.allowedNodes → ℝ, (∀ n, 0 ≤ d' n) → (∑ n, d' n) ≤ G.capD →
    flexConsumerProfit G π d' ≤ flexConsumerProfit G π x.d) ∧
  (∀ i p_val, 0 ≤ p_val → p_val ≤ G.capP i →
    (π (G.supplierNode i) - G.bidPriceP i) * p_val ≤ flexSupplierProfit G π x.p i) ∧
  (∀ (f' : DirEdge L → ℝ) (θ' : N → ℝ),
    (∀ l, f' (l, true) - f' (l, false) = G.susceptance l * (θ' (G.snd l) - θ' (G.recNode l))) →
    (∀ l, -G.angleLimit l ≤ θ' (G.recNode l) - θ' (G.snd l) ∧
      θ' (G.recNode l) - θ' (G.snd l) ≤ G.angleLimit l) →
    (∀ k, 0 ≤ f' k) → (∑ k, flexDirEdgeProfit G π f' k) ≤ ∑ k, flexDirEdgeProfit G π x.f k)

@[simp, grind =]
lemma isDisaggCompetitiveEquilibrium_iff {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (π : N → ℝ) :
    IsDisaggCompetitiveEquilibrium G x π ↔ IsFeasibleDisagg G x ∧
      (∀ d' : G.allowedNodes → ℝ, (∀ n, 0 ≤ d' n) → (∑ n, d' n) ≤ G.capD →
        flexConsumerProfit G π d' ≤ flexConsumerProfit G π x.d) ∧
      (∀ i p_val, 0 ≤ p_val → p_val ≤ G.capP i →
        (π (G.supplierNode i) - G.bidPriceP i) * p_val ≤ flexSupplierProfit G π x.p i) ∧
      (∀ (f' : DirEdge L → ℝ) (θ' : N → ℝ),
        (∀ l, f' (l, true) - f' (l, false) =
          G.susceptance l * (θ' (G.snd l) - θ' (G.recNode l))) →
        (∀ l, -G.angleLimit l ≤ θ' (G.recNode l) - θ' (G.snd l) ∧
          θ' (G.recNode l) - θ' (G.snd l) ≤ G.angleLimit l) →
        (∀ k, 0 ≤ f' k) →
          (∑ k, flexDirEdgeProfit G π f' k) ≤ ∑ k, flexDirEdgeProfit G π x.f k) := by
  rfl

section DisaggStrongDuality

private lemma matrixOf_mulVec_apply {m n : Type*} [Fintype n] (f : m → n → ℝ) (z : n → ℝ)
    (r : m) : (Matrix.of f *ᵥ z) r = f r ⬝ᵥ z := rfl

private abbrev DisaggCol {N : Type*} (allowed : Finset N) (S L : Type*) :=
  allowed ⊕ S ⊕ DirEdge L ⊕ N
private abbrev DisaggRow₂ {N : Type*} (allowed : Finset N) (S L : Type*) :=
  (Bool × L) ⊕ allowed ⊕ Unit ⊕ (Bool × S) ⊕ (Bool × L) ⊕ DirEdge L

private def packDisagg {N S L : Type*} {allowed : Finset N} (x : DisaggSol allowed S L) :
    DisaggCol allowed S L → ℝ
  | .inl m => x.d m
  | .inr (.inl i) => x.p i
  | .inr (.inr (.inl k)) => x.f k
  | .inr (.inr (.inr n)) => x.θ n

private def unpackDisagg {N S L : Type*} {allowed : Finset N} (z : DisaggCol allowed S L → ℝ) :
    DisaggSol allowed S L :=
  ⟨fun m => z (.inl m), fun i => z (.inr (.inl i)),
   fun k => z (.inr (.inr (.inl k))), fun n => z (.inr (.inr (.inr n)))⟩

private lemma packDisagg_unpackDisagg {N S L : Type*} {allowed : Finset N}
    (z : DisaggCol allowed S L → ℝ) : packDisagg (unpackDisagg z) = z := by
  ext c; rcases c with m | i | k | n <;> rfl

private lemma packDisagg_dot {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    {allowed : Finset N} (u v : DisaggSol allowed S L) :
    packDisagg u ⬝ᵥ packDisagg v =
      (∑ m, u.d m * v.d m) + (∑ i, u.p i * v.p i) + (∑ k, u.f k * v.f k) +
        (∑ n, u.θ n * v.θ n) := by
  simp only [dotProduct, Fintype.sum_sum_type, packDisagg]; ring

private def disaggCost {N S L : Type*} (G : FlexDisaggGrid N S L) :
    DisaggCol G.allowedNodes S L → ℝ :=
  packDisagg ⟨fun _ => -G.bidPriceD, G.bidPriceP, flexDirBidPrice G, 0⟩

private lemma disaggCost_dot {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    disaggCost G ⬝ᵥ packDisagg x = disaggObj G x := by
  rw [disaggCost, packDisagg_dot, disaggObj_def, Finset.mul_sum]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, neg_mul,
    Finset.sum_neg_distrib]
  ring

private def disaggBalRow {N S L : Type*} [DecidableEq N] (G : FlexDisaggGrid N S L) (n : N) :
    DisaggCol G.allowedNodes S L → ℝ :=
  packDisagg ⟨fun m => if m.1 = n then -1 else 0,
    fun i => if G.supplierNode i = n then 1 else 0,
    fun k => (if flexDirRec G k = n then 1 else 0) - (if flexDirSnd G k = n then 1 else 0), 0⟩

private lemma disaggBalRow_dot {N S L : Type*} [Fintype N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) (n : N) :
    disaggBalRow G n ⬝ᵥ packDisagg x =
      (∑ k with flexDirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
        (∑ k with flexDirSnd G k = n, x.f k) - disaggNodeDemand G.allowedNodes x.d n := by
  rw [disaggBalRow, packDisagg_dot]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, ite_mul, neg_mul, one_mul,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_filter]
  have hd : (∑ m : G.allowedNodes, if m.1 = n then -x.d m else 0) =
      -disaggNodeDemand G.allowedNodes x.d n := by
    by_cases hn : n ∈ G.allowedNodes
    · rw [disaggNodeDemand_of_mem x.d hn, Finset.sum_eq_single ⟨n, hn⟩]
      · simp
      · intro m _ hm; exact ite_eq_right_iff.mpr fun h => absurd (Subtype.ext h) hm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [disaggNodeDemand_of_notMem x.d hn, neg_zero]
      exact Finset.sum_eq_zero fun m _ => ite_eq_right_iff.mpr fun h => absurd (h ▸ m.2) hn
  rw [hd]; ring

private def disaggMat₁ {N S L : Type*} [DecidableEq N] (G : FlexDisaggGrid N S L) :
    Matrix (N ⊕ N) (DisaggCol G.allowedNodes S L) ℝ :=
  Matrix.of fun r => Sum.casesOn r (disaggBalRow G) (fun n => -disaggBalRow G n)

private def disaggKvlRow {N S L : Type*} [DecidableEq N] [DecidableEq L]
    (G : FlexDisaggGrid N S L) (l : L) : DisaggCol G.allowedNodes S L → ℝ :=
  packDisagg ⟨0, 0, fun k => (if k = (l, true) then 1 else 0) - (if k = (l, false) then 1 else 0),
    fun n => G.susceptance l *
      ((if n = G.recNode l then 1 else 0) - (if n = G.snd l then 1 else 0))⟩

private def disaggAngRow {N S L : Type*} [DecidableEq N] (G : FlexDisaggGrid N S L) (l : L) :
    DisaggCol G.allowedNodes S L → ℝ :=
  packDisagg ⟨0, 0, 0, fun n => (if n = G.recNode l then 1 else 0) - (if n = G.snd l then 1 else 0)⟩

private def disaggMat₂ {N S L : Type*} [DecidableEq N] [DecidableEq S] [DecidableEq L]
    (G : FlexDisaggGrid N S L) :
    Matrix (DisaggRow₂ G.allowedNodes S L) (DisaggCol G.allowedNodes S L) ℝ :=
  Matrix.of fun
    | .inl (b, l) => if b then disaggKvlRow G l else -disaggKvlRow G l
    | .inr (.inl m) => packDisagg ⟨fun m' => if m' = m then 1 else 0, 0, 0, 0⟩
    | .inr (.inr (.inl _)) => packDisagg ⟨fun _ => -1, 0, 0, 0⟩
    | .inr (.inr (.inr (.inl (b, i)))) =>
        if b then packDisagg ⟨0, fun i' => if i' = i then 1 else 0, 0, 0⟩
        else -packDisagg ⟨0, fun i' => if i' = i then 1 else 0, 0, 0⟩
    | .inr (.inr (.inr (.inr (.inl (b, l))))) => if b then disaggAngRow G l else -disaggAngRow G l
    | .inr (.inr (.inr (.inr (.inr k)))) => packDisagg ⟨0, 0, fun k' => if k' = k then 1 else 0, 0⟩

private def disaggRhs₂ {N S L : Type*} (G : FlexDisaggGrid N S L) :
    DisaggRow₂ G.allowedNodes S L → ℝ
  | .inl _ => 0
  | .inr (.inl _) => 0
  | .inr (.inr (.inl _)) => -G.capD
  | .inr (.inr (.inr (.inl (b, i)))) => if b then 0 else -G.capP i
  | .inr (.inr (.inr (.inr (.inl (_, l))))) => -G.angleLimit l
  | .inr (.inr (.inr (.inr (.inr _)))) => 0

private lemma disaggRow₂_iff {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    [DecidableEq N] [DecidableEq S] [DecidableEq L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (disaggMat₂ G) (disaggRhs₂ G) (packDisagg x) ↔
      (∀ l, x.f (l, true) - x.f (l, false) =
        G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))) ∧
      (∀ m, 0 ≤ x.d m) ∧ (∑ m, x.d m) ≤ G.capD ∧ (∀ i, 0 ≤ x.p i ∧ x.p i ≤ G.capP i) ∧
      (∀ l, -G.angleLimit l ≤ x.θ (G.recNode l) - x.θ (G.snd l) ∧
        x.θ (G.recNode l) - x.θ (G.snd l) ≤ G.angleLimit l) ∧ (∀ k, 0 ≤ x.f k) := by
  have hkvl : ∀ l, disaggKvlRow G l ⬝ᵥ packDisagg x =
      x.f (l, true) - x.f (l, false) - G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l)) := by
    intro l; rw [disaggKvlRow, packDisagg_dot]
    simp [ite_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have hang : ∀ l, disaggAngRow G l ⬝ᵥ packDisagg x = x.θ (G.recNode l) - x.θ (G.snd l) := by
    intro l; rw [disaggAngRow, packDisagg_dot]; simp [ite_mul, sub_mul, Finset.sum_sub_distrib]
  have hdm : ∀ m, (packDisagg ⟨fun m' => if m' = m then 1 else 0, 0, 0, 0⟩ :
      DisaggCol G.allowedNodes S L → ℝ) ⬝ᵥ packDisagg x = x.d m := fun m => by
    rw [packDisagg_dot]; simp
  have hdsum : (packDisagg ⟨fun _ => -1, 0, 0, 0⟩ :
      DisaggCol G.allowedNodes S L → ℝ) ⬝ᵥ packDisagg x = -∑ m, x.d m := by
    rw [packDisagg_dot]; simp
  have hp : ∀ i, (packDisagg ⟨0, fun i' => if i' = i then 1 else 0, 0, 0⟩ :
      DisaggCol G.allowedNodes S L → ℝ) ⬝ᵥ packDisagg x = x.p i := fun i => by
    rw [packDisagg_dot]; simp
  have hf : ∀ k, (packDisagg ⟨0, 0, fun k' => if k' = k then 1 else 0, 0⟩ :
      DisaggCol G.allowedNodes S L → ℝ) ⬝ᵥ packDisagg x = x.f k := fun k => by
    rw [packDisagg_dot]; simp
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  simp only [Sum.forall, Prod.forall, Bool.forall_bool, disaggMat₂,
    matrixOf_mulVec_apply, disaggRhs₂, ↓reduceIte, Bool.false_eq_true, neg_dotProduct,
    hkvl, hang, hdm, hdsum, hp, hf]
  exact ⟨fun ⟨⟨hk2, hk1⟩, hd1, hd2, ⟨hp2, hp1⟩, ⟨ha2, ha1⟩, hf0⟩ =>
    ⟨fun l => by linarith [hk1 l, hk2 l], hd1, by linarith [hd2 ()],
     fun i => ⟨hp1 i, by linarith [hp2 i]⟩, fun l => ⟨ha1 l, by linarith [ha2 l]⟩, hf0⟩,
    fun ⟨hk, hd1, hd2, hp0, ha0, hf0⟩ =>
    ⟨⟨fun l => by linarith [hk l], fun l => by linarith [hk l]⟩, hd1, fun _ => neg_le_neg hd2,
     ⟨fun i => neg_le_neg (hp0 i).2, fun i => (hp0 i).1⟩,
     ⟨fun l => neg_le_neg (ha0 l).2, fun l => (ha0 l).1⟩, hf0⟩⟩

private lemma isFeasibleDisagg_iff_lp {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    [DecidableEq N] [DecidableEq S] [DecidableEq L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (Matrix.fromRows (disaggMat₁ G) (disaggMat₂ G))
      (Sum.elim 0 (disaggRhs₂ G)) (packDisagg x) ↔ IsFeasibleDisagg G x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalFeasible_fromRows_iff, disaggRow₂_iff,
    LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
  simp only [Sum.forall, disaggMat₁, matrixOf_mulVec_apply, Pi.zero_apply, neg_dotProduct,
    disaggBalRow_dot]
  exact ⟨fun ⟨⟨hb1, hb2⟩, hkvl, hd0, hdcap, hp, ha, hf⟩ =>
    ⟨fun n => by linarith [hb1 n, hb2 n], Finset.sum_nonneg fun m _ => hd0 m, hdcap, hd0, hkvl,
     fun i => (hp i).1, fun i => (hp i).2, fun l => (ha l).1, fun l => (ha l).2, hf⟩,
    fun hx => ⟨⟨fun n => by linarith [hx.balance n], fun n => by linarith [hx.balance n]⟩,
      hx.kvl, hx.d_nonneg, hx.total_d_le, fun i => ⟨hx.p_nonneg i, hx.p_le i⟩,
      fun l => ⟨hx.angle_lower l, hx.angle_upper l⟩, hx.f_nonneg⟩⟩

private lemma isOptimalDisagg_iff_lp {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    [DecidableEq N] [DecidableEq S] [DecidableEq L]
    (G : FlexDisaggGrid N S L) (x : DisaggSol G.allowedNodes S L) :
    LinearProgramming.IsUnrestrictedIneqPrimalOptimal
      (Matrix.fromRows (disaggMat₁ G) (disaggMat₂ G))
      (Sum.elim 0 (disaggRhs₂ G)) (disaggCost G) (packDisagg x) ↔ IsOptimalDisagg G x := by
  rw [LinearProgramming.isUnrestrictedIneqPrimalOptimal_iff, isOptimalDisagg_iff,
    isFeasibleDisagg_iff_lp]
  refine and_congr_right' ⟨fun h y hy => ?_, fun h z hz => ?_⟩
  · simpa [disaggCost_dot] using h (packDisagg y) ((isFeasibleDisagg_iff_lp G y).mpr hy)
  · rw [← packDisagg_unpackDisagg z] at hz ⊢
    simpa [disaggCost_dot] using h (unpackDisagg z) ((isFeasibleDisagg_iff_lp G _).mp hz)

end DisaggStrongDuality

/-- **Unconditional existence of competitive equilibrium prices from `IsOptimalDisagg`**: for any
optimal disaggregated allocation `x`, there exist nodal prices `\pi` forming a competitive
equilibrium `(x, \pi)`. -/
theorem exists_disaggCompetitiveEquilibrium_of_isOptimalDisagg {N S L : Type*}
    [Finite N] [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} {x : DisaggSol G.allowedNodes S L} (hx : IsOptimalDisagg G x) :
    ∃ π : N → ℝ, IsDisaggCompetitiveEquilibrium G x π := by
  cases nonempty_fintype N
  classical
  obtain ⟨w, hwOpt, hwEq⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqDualOptimal_of_isUnrestrictedIneqPrimalOptimal
      ((isOptimalDisagg_iff_lp G x).mpr hx)
  rw [disaggCost_dot] at hwEq
  let y₁ : N ⊕ N → ℝ := w ∘ Sum.inl
  let μ : DisaggRow₂ G.allowedNodes S L → ℝ := w ∘ Sum.inr
  let π : N → ℝ := fun n => y₁ (.inl n) - y₁ (.inr n)
  have hgap_all : ∀ y : DisaggSol G.allowedNodes S L,
      LinearProgramming.IsUnrestrictedIneqPrimalFeasible (disaggMat₂ G) (disaggRhs₂ G)
        (packDisagg y) →
      flexConsumerProfit G π y.d + (∑ i, flexSupplierProfit G π y.p i) +
          (∑ k, flexDirEdgeProfit G π y.f k) ≤
        flexConsumerProfit G π x.d + (∑ i, flexSupplierProfit G π x.p i) +
          (∑ k, flexDirEdgeProfit G π x.f k) := by
    intro y hy₂
    have hw_eq : w = Sum.elim y₁ μ := (Sum.elim_comp_inl_inr w).symm
    have hgap := hwOpt.1.primalObj_sub_dualObj_eq (Sum.elim 0 (disaggRhs₂ G)) (packDisagg y)
    rw [disaggCost_dot, hwEq, Matrix.fromRows_mulVec] at hgap
    have hsub : Sum.elim (disaggMat₁ G *ᵥ packDisagg y) (disaggMat₂ G *ᵥ packDisagg y) -
        Sum.elim (0 : N ⊕ N → ℝ) (disaggRhs₂ G) =
        Sum.elim (disaggMat₁ G *ᵥ packDisagg y) (disaggMat₂ G *ᵥ packDisagg y - disaggRhs₂ G) := by
      ext r; cases r <;> simp
    rw [hsub, hw_eq, dotProduct, Fintype.sum_sum_type] at hgap
    simp only [Sum.elim_inl, Sum.elim_inr] at hgap
    have hμ : 0 ≤ ∑ r, (disaggMat₂ G *ᵥ packDisagg y - disaggRhs₂ G) r * μ r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (sub_nonneg.mpr (hy₂ r)) (hwOpt.1.nonneg (.inr r))
    have hy₁ : (∑ n, (disaggMat₁ G *ᵥ packDisagg y) (.inl n) * y₁ (.inl n) +
        ∑ n, (disaggMat₁ G *ᵥ packDisagg y) (.inr n) * y₁ (.inr n)) =
        ∑ n, π n * ((∑ k with flexDirRec G k = n, y.f k) + (∑ i with G.supplierNode i = n, y.p i) -
          (∑ k with flexDirSnd G k = n, y.f k) - disaggNodeDemand G.allowedNodes y.d n) := by
      simp only [disaggMat₁, matrixOf_mulVec_apply, neg_dotProduct, disaggBalRow_dot, π]
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hlag : disaggObj G x ≤ disaggLagrangian G y π := by
      rw [disaggLagrangian_def]
      have hbal_term :
          (∑ x_1, (disaggMat₁ G *ᵥ packDisagg y) x_1 * y₁ x_1) =
          (∑ n, (disaggMat₁ G *ᵥ packDisagg y) (.inl n) * y₁ (.inl n) +
            ∑ n, (disaggMat₁ G *ᵥ packDisagg y) (.inr n) * y₁ (.inr n)) := by
        rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      linarith
    rw [← disaggLagrangian_eq_obj_of_balance G x π hx.1.balance,
      disaggLagrangian_eq_neg_sum_profits, disaggLagrangian_eq_neg_sum_profits] at hlag
    linarith
  refine ⟨π, hx.1, fun d' hd'0 hd'cap => ?_, fun i p_val hp0 hpcap => ?_,
    fun f' θ' hkvl hang hf0 => ?_⟩
  · let y : DisaggSol G.allowedNodes S L := { x with d := d' }
    have hy := hgap_all y ((disaggRow₂_iff G y).mpr ⟨hx.1.kvl, hd'0, hd'cap,
      fun i => ⟨hx.1.p_nonneg i, hx.1.p_le i⟩,
      fun l => ⟨hx.1.angle_lower l, hx.1.angle_upper l⟩, hx.1.f_nonneg⟩)
    dsimp only [y] at hy; linarith
  · let y : DisaggSol G.allowedNodes S L := { x with p := Function.update x.p i p_val }
    have hy := hgap_all y ((disaggRow₂_iff G y).mpr ⟨hx.1.kvl, hx.1.d_nonneg, hx.1.total_d_le,
      fun i' => by rcases eq_or_ne i' i with rfl | hne <;> simp [y, *, hx.1.p_nonneg, hx.1.p_le],
      fun l => ⟨hx.1.angle_lower l, hx.1.angle_upper l⟩, hx.1.f_nonneg⟩)
    have hsum_p : (∑ i', flexSupplierProfit G π (Function.update x.p i p_val) i') ≤
        ∑ i', flexSupplierProfit G π x.p i' := by dsimp only [y] at hy; linarith
    rw [← Finset.add_sum_erase Finset.univ
        (fun i' => flexSupplierProfit G π (Function.update x.p i p_val) i') (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ
        (fun i' => flexSupplierProfit G π x.p i') (Finset.mem_univ i)] at hsum_p
    have hrest : (∑ i' ∈ Finset.univ.erase i,
        flexSupplierProfit G π (Function.update x.p i p_val) i') =
        ∑ i' ∈ Finset.univ.erase i, flexSupplierProfit G π x.p i' :=
      Finset.sum_congr rfl fun i' hi' => by
        simp [flexSupplierProfit_def, Function.update_of_ne (Finset.ne_of_mem_erase hi')]
    rw [hrest] at hsum_p
    simp only [flexSupplierProfit_def, Function.update_self] at hsum_p ⊢; linarith
  · let y : DisaggSol G.allowedNodes S L := { x with f := f', θ := θ' }
    have hy := hgap_all y ((disaggRow₂_iff G y).mpr ⟨hkvl, hx.1.d_nonneg, hx.1.total_d_le,
      fun i => ⟨hx.1.p_nonneg i, hx.1.p_le i⟩, hang, hf0⟩)
    dsimp only [y] at hy; linarith

/-- **Unconditional existence of primal optimal allocation and competitive equilibrium** for any
nonnegative `FlexDisaggGrid`. -/
theorem exists_disaggCompetitiveEquilibrium_of_nonneg {N S L : Type*}
    [Finite N] [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} (hG : G.Nonneg) :
    ∃ (x : DisaggSol G.allowedNodes S L) (π : N → ℝ),
      IsOptimalDisagg G x ∧ IsDisaggCompetitiveEquilibrium G x π := by
  cases nonempty_fintype N
  classical
  rcases (FlexDisaggGrid.nonneg_iff G).mp hG with ⟨_, hbpP, hcapP, _, hbpF, hang, hbpD, hcapD⟩
  have hP₀ : LinearProgramming.IsUnrestrictedIneqPrimalFeasible
      (Matrix.fromRows (disaggMat₁ G) (disaggMat₂ G)) (Sum.elim 0 (disaggRhs₂ G))
      (packDisagg ⟨0, 0, 0, 0⟩) :=
    (isFeasibleDisagg_iff_lp G ⟨0, 0, 0, 0⟩).mpr
      ⟨fun _ => by simp [disaggNodeDemand], by simp, by simpa using hcapD, fun _ => le_rfl,
       fun _ => by simp, fun _ => le_rfl, hcapP, fun l => by simpa using neg_nonpos.mpr (hang l),
       fun l => by simpa using hang l, fun _ => le_rfl⟩
  have hbdd : BddBelow ((disaggCost G ⬝ᵥ ·) ''
      {z | LinearProgramming.IsUnrestrictedIneqPrimalFeasible
        (Matrix.fromRows (disaggMat₁ G) (disaggMat₂ G)) (Sum.elim 0 (disaggRhs₂ G)) z}) := by
    refine ⟨-(G.bidPriceD * G.capD), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    change LinearProgramming.IsUnrestrictedIneqPrimalFeasible _ _ z at hz
    rw [← packDisagg_unpackDisagg z] at hz ⊢
    dsimp only; rw [disaggCost_dot, disaggObj_def]
    have hy := (isFeasibleDisagg_iff_lp G (unpackDisagg z)).mp hz
    have hp0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => mul_nonneg (hbpP i) (hy.p_nonneg i)
    have hf0 : 0 ≤ ∑ k : DirEdge L, flexDirBidPrice G k * (unpackDisagg z).f k :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hbpF k.1) (hy.f_nonneg k)
    have hd_le := mul_le_mul_of_nonneg_left hy.total_d_le hbpD
    linarith
  obtain ⟨zStar, _, hzOpt, _, _⟩ :=
    LinearProgramming.exists_isUnrestrictedIneqPrimalOptimal_and_dualOptimal_of_bddBelow
      ⟨_, hP₀⟩ hbdd
  rw [← packDisagg_unpackDisagg zStar] at hzOpt
  have hxOpt := (isOptimalDisagg_iff_lp G (unpackDisagg zStar)).mp hzOpt
  obtain ⟨π, hce⟩ := exists_disaggCompetitiveEquilibrium_of_isOptimalDisagg hxOpt
  exact ⟨unpackDisagg zStar, π, hxOpt, hce⟩

/-- Cost recovery for the load disaggregation market: at any competitive equilibrium `(x, \pi)` of
a nonnegative grid, the flexible consumer, every supplier, and the aggregated transmission network
earn nonnegative profit. -/
theorem disagg_cost_recovery {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} (hG : G.Nonneg)
    {x : DisaggSol G.allowedNodes S L} {π : N → ℝ}
    (hce : IsDisaggCompetitiveEquilibrium G x π) :
    0 ≤ flexConsumerProfit G π x.d ∧ (∀ i, 0 ≤ flexSupplierProfit G π x.p i) ∧
    (0 ≤ ∑ k, flexDirEdgeProfit G π x.f k) := by
  rcases (FlexDisaggGrid.nonneg_iff G).mp hG with ⟨_, _, hcapP, _, _, hang, _, hcapD⟩
  rcases hce with ⟨_, hd, hp, hf⟩
  refine ⟨by simpa [flexConsumerProfit_def] using hd 0 (fun _ => le_rfl) (by simpa using hcapD),
    fun i => by simpa using hp i 0 le_rfl (hcapP i), ?_⟩
  simpa [flexDirEdgeProfit_def] using hf 0 0 (fun _ => by simp)
    (fun l => ⟨by simpa using neg_nonpos.mpr (hang l), by simpa using hang l⟩) (fun _ => le_rfl)

/-- Cleared nodal price upper bound under flexible load disaggregation: at any competitive
equilibrium `(x, \pi)`, every allowed node `n₀ \in \mathcal{N}_d` receiving strictly positive
partial load (`0 < x.d n₀`) satisfies `\pi_{n₀} \le \alpha^d`. -/
theorem disagg_cleared_price_le {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} {x : DisaggSol G.allowedNodes S L} {π : N → ℝ}
    (hce : IsDisaggCompetitiveEquilibrium G x π) {n₀ : G.allowedNodes} (hn₀ : 0 < x.d n₀) :
    π n₀.1 ≤ G.bidPriceD := by
  rcases hce with ⟨hx, hd_max, _, _⟩
  let d' : G.allowedNodes → ℝ := Function.update x.d n₀ 0
  have hd'_nonneg : ∀ n, 0 ≤ d' n := fun n => by
    rcases eq_or_ne n n₀ with rfl | hne <;> simp [d', *, hx.d_nonneg]
  have hsum_le : (∑ n, d' n) ≤ G.capD := by
    have hle : (∑ n, d' n) ≤ ∑ n, x.d n := by
      rw [← Finset.add_sum_erase Finset.univ d' (Finset.mem_univ n₀),
        ← Finset.add_sum_erase Finset.univ x.d (Finset.mem_univ n₀)]
      have hrest : (∑ n ∈ Finset.univ.erase n₀, d' n) = ∑ n ∈ Finset.univ.erase n₀, x.d n :=
        Finset.sum_congr rfl fun n hn => by
          dsimp only [d']
          exact Function.update_of_ne (Finset.ne_of_mem_erase hn) 0 x.d
      dsimp only [d']
      rw [Function.update_self, hrest, zero_add]
      linarith [hx.d_nonneg n₀]
    exact hle.trans hx.total_d_le
  have hprofit := hd_max d' hd'_nonneg hsum_le
  rw [flexConsumerProfit_def, flexConsumerProfit_def,
    ← Finset.add_sum_erase Finset.univ (fun n : G.allowedNodes => (G.bidPriceD - π n.1) * d' n)
      (Finset.mem_univ n₀),
    ← Finset.add_sum_erase Finset.univ (fun n : G.allowedNodes => (G.bidPriceD - π n.1) * x.d n)
      (Finset.mem_univ n₀)] at hprofit
  have hrest_profit : (∑ n ∈ Finset.univ.erase n₀, (G.bidPriceD - π n.1) * d' n) =
      ∑ n ∈ Finset.univ.erase n₀, (G.bidPriceD - π n.1) * x.d n :=
    Finset.sum_congr rfl fun n hn => by
      dsimp only [d']
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hn)]
  rw [hrest_profit] at hprofit
  dsimp only [d'] at hprofit
  rw [Function.update_self, mul_zero, zero_add] at hprofit
  linarith [nonneg_of_mul_nonneg_left (show 0 ≤ (G.bidPriceD - π n₀.1) * x.d n₀ by linarith) hn₀]

/-- Cleared supplier price lower bound under flexible load disaggregation: at any competitive
equilibrium `(x, \pi)`, every supplier `i` with `0 < x.p i` satisfies
`\alpha^p_i \le \pi_{n(i)}`. -/
theorem disagg_supplier_price_ge {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} {x : DisaggSol G.allowedNodes S L} {π : N → ℝ}
    (hce : IsDisaggCompetitiveEquilibrium G x π) {i : S} (hi : 0 < x.p i) :
    G.bidPriceP i ≤ π (G.supplierNode i) := by
  have h0 : 0 ≤ flexSupplierProfit G π x.p i := by
    simpa [flexSupplierProfit_def] using
      hce.2.2.1 i 0 le_rfl ((hce.1.p_nonneg i).trans (hce.1.p_le i))
  rw [flexSupplierProfit_def] at h0
  linarith [nonneg_of_mul_nonneg_left h0 hi]

/-- Cleared price bounds under flexible load disaggregation: at any competitive equilibrium
`(x, \pi)`, cleared suppliers satisfy `\alpha^p_i \le \pi_{n(i)}` and cleared allowed demand
nodes satisfy `\pi_{n₀} \le \alpha^d`. -/
theorem disagg_cleared_price_bounds {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    {G : FlexDisaggGrid N S L} {x : DisaggSol G.allowedNodes S L} {π : N → ℝ}
    (hce : IsDisaggCompetitiveEquilibrium G x π) :
    (∀ i, 0 < x.p i → G.bidPriceP i ≤ π (G.supplierNode i)) ∧
    (∀ n₀ : G.allowedNodes, 0 < x.d n₀ → π n₀.1 ≤ G.bidPriceD) :=
  ⟨fun _ hi => disagg_supplier_price_ge hce hi, fun _ hn₀ => disagg_cleared_price_le hce hn₀⟩

/-! ### 3. Hub-Spoke Virtual-Link Formulation and Exact Bijection -/

/-- Primal decision variables for the hub-spoke virtual-link clearing problem, indexed over
alternate delivery nodes `\mathcal{N}_d \setminus \{n_h\}`. -/
@[ext]
structure HubVLSol {N : Type*} [DecidableEq N] (allowedNodes : Finset N) (hub : N)
    (S L : Type*) where
  /-- Total demand `d` requested by the flexible consumer at hub node `n_h`. -/
  dHub : ℝ
  /-- Virtual load shift `\delta_{n_h, n}` from `hub` to each alternate node. -/
  δ : (allowedNodes.erase hub) → ℝ
  /-- Cleared generation `p_i` at each supplier. -/
  p : S → ℝ
  /-- Nonnegative directed power flow `f_k` on each directed transmission edge. -/
  f : DirEdge L → ℝ
  /-- Voltage phase angle `\theta_n` at each node. -/
  θ : N → ℝ

/-- Net nodal demand withdrawn at bus `n` under hub-spoke virtual-link variables
`(dHub, \delta)`. -/
def hubVLNodeDemand {N : Type*} [DecidableEq N] (allowedNodes : Finset N) (hub : N)
    (dHub : ℝ) (δ : (allowedNodes.erase hub) → ℝ) (n : N) : ℝ :=
  if h : n = hub then dHub - ∑ m : allowedNodes.erase hub, δ m
  else if hn : n ∈ allowedNodes then δ ⟨n, Finset.mem_erase.mpr ⟨h, hn⟩⟩
  else 0

/-- Feasibility predicate for the hub-spoke virtual-link clearing problem. -/
@[ext]
structure IsFeasibleHubVL {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) : Prop where
  /-- Nodal power balance at every node `n \in \mathcal{N}`. -/
  balance : ∀ n : N, (∑ k with flexDirRec G k = n, y.f k) + (∑ i with G.supplierNode i = n, y.p i) =
    (∑ k with flexDirSnd G k = n, y.f k) + hubVLNodeDemand G.allowedNodes G.hub y.dHub y.δ n
  /-- Total hub demand is nonnegative. -/
  dHub_nonneg : 0 ≤ y.dHub
  /-- Total hub demand does not exceed requested capacity `\bar{d}`. -/
  dHub_le : y.dHub ≤ G.capD
  /-- Virtual link shifts to alternate nodes are nonnegative. -/
  δ_nonneg : ∀ m : G.allowedNodes.erase G.hub, 0 ≤ y.δ m
  /-- Remaining load served locally at the hub node is nonnegative. -/
  hub_load_nonneg : 0 ≤ y.dHub - ∑ m : G.allowedNodes.erase G.hub, y.δ m
  /-- DC power flow equation on every transmission line. -/
  kvl : ∀ l : L, y.f (l, true) - y.f (l, false) =
    G.susceptance l * (y.θ (G.snd l) - y.θ (G.recNode l))
  /-- Nonnegativity of cleared supply. -/
  p_nonneg : ∀ i : S, 0 ≤ y.p i
  /-- Upper capacity bound on cleared supply. -/
  p_le : ∀ i : S, y.p i ≤ G.capP i
  /-- Lower phase-angle difference bound on every line. -/
  angle_lower : ∀ l : L, -G.angleLimit l ≤ y.θ (G.recNode l) - y.θ (G.snd l)
  /-- Upper phase-angle difference bound on every line. -/
  angle_upper : ∀ l : L, y.θ (G.recNode l) - y.θ (G.snd l) ≤ G.angleLimit l
  /-- Nonnegativity of directed edge flows. -/
  f_nonneg : ∀ k : DirEdge L, 0 ≤ y.f k

/-- Negative social surplus for the hub-spoke virtual-link clearing problem. -/
def hubVLObj {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) : ℝ :=
  (∑ i, G.bidPriceP i * y.p i) + (∑ k, flexDirBidPrice G k * y.f k) - G.bidPriceD * y.dHub

lemma hubVLObj_def {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) :
    hubVLObj G y = (∑ i, G.bidPriceP i * y.p i) +
      (∑ k, flexDirBidPrice G k * y.f k) - G.bidPriceD * y.dHub := by rfl

/-- Global optimality predicate for the hub-spoke virtual-link clearing problem. -/
def IsOptimalHubVL {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) : Prop :=
  IsFeasibleHubVL G y ∧ ∀ z, IsFeasibleHubVL G z → hubVLObj G y ≤ hubVLObj G z

lemma isOptimalHubVL_def {N S L : Type*} [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) :
    IsOptimalHubVL G y =
      (IsFeasibleHubVL G y ∧ ∀ z, IsFeasibleHubVL G z → hubVLObj G y ≤ hubVLObj G z) := by rfl

private lemma sum_allowed_eq_hub_add_erase {N : Type*} [DecidableEq N]
    (allowedNodes : Finset N) (hub : N) (hhub : hub ∈ allowedNodes) (d : allowedNodes → ℝ) :
    (∑ n : allowedNodes, d n) =
      d ⟨hub, hhub⟩ + ∑ m : allowedNodes.erase hub, d ⟨m.1, Finset.mem_of_mem_erase m.2⟩ := by
  let g : N → ℝ := disaggNodeDemand allowedNodes d
  have h1 : (∑ n : allowedNodes, d n) = ∑ a ∈ allowedNodes, g a := by
    rw [← Finset.sum_coe_sort allowedNodes g]
    exact Finset.sum_congr rfl fun n _ => (disaggNodeDemand_of_mem d n.2).symm
  have h2 : (∑ m : allowedNodes.erase hub, d ⟨m.1, Finset.mem_of_mem_erase m.2⟩) =
      ∑ a ∈ allowedNodes.erase hub, g a := by
    rw [← Finset.sum_coe_sort (allowedNodes.erase hub) g]
    exact Finset.sum_congr rfl fun m _ =>
      (disaggNodeDemand_of_mem d (Finset.mem_of_mem_erase m.2)).symm
  rw [h1, h2, ← disaggNodeDemand_of_mem d hhub, Finset.add_sum_erase allowedNodes g hhub]

private lemma sum_disagg_of_hubVL {N : Type*} [DecidableEq N]
    (allowedNodes : Finset N) (hub : N) (hhub : hub ∈ allowedNodes)
    (dHub : ℝ) (δ : (allowedNodes.erase hub) → ℝ) :
    (∑ n : allowedNodes, if h : n.1 = hub then dHub - ∑ m : allowedNodes.erase hub, δ m
      else δ ⟨n.1, Finset.mem_erase.mpr ⟨h, n.2⟩⟩) = dHub := by
  rw [sum_allowed_eq_hub_add_erase allowedNodes hub hhub]
  simp only [↓reduceDIte]
  have hrest : (∑ m : allowedNodes.erase hub,
      if h : m.1 = hub then dHub - ∑ m' : allowedNodes.erase hub, δ m'
      else δ ⟨m.1, Finset.mem_erase.mpr ⟨h, Finset.mem_of_mem_erase m.2⟩⟩) =
      ∑ m : allowedNodes.erase hub, δ m :=
    Finset.sum_congr rfl fun m _ => by
      split_ifs with h
      · exact absurd h (Finset.ne_of_mem_erase m.2)
      · rfl
  rw [hrest, sub_add_cancel]

/-- Exact bijection between `DisaggSol` and `HubVLSol` whenever `G.hub ∈ G.allowedNodes`. -/
def disagg_equiv_hubVL {N S L : Type*} [DecidableEq N]
    (G : FlexDisaggGrid N S L) (hhub : G.hub ∈ G.allowedNodes) :
    DisaggSol G.allowedNodes S L ≃ HubVLSol G.allowedNodes G.hub S L where
  toFun x := ⟨∑ n, x.d n, fun m => x.d ⟨m.1, Finset.mem_of_mem_erase m.2⟩, x.p, x.f, x.θ⟩
  invFun y :=
    ⟨fun n => if h : n.1 = G.hub then y.dHub - ∑ m, y.δ m
      else y.δ ⟨n.1, Finset.mem_erase.mpr ⟨h, n.2⟩⟩, y.p, y.f, y.θ⟩
  left_inv x := by
    ext n
    · dsimp only; split_ifs with h
      · have hn : n = ⟨G.hub, hhub⟩ := Subtype.ext h
        subst hn
        linarith [sum_allowed_eq_hub_add_erase G.allowedNodes G.hub hhub x.d]
      · rfl
    all_goals rfl
  right_inv y := by
    ext m
    · exact sum_disagg_of_hubVL G.allowedNodes G.hub hhub y.dHub y.δ
    · dsimp only; split_ifs with h
      · exact absurd h (Finset.ne_of_mem_erase m.2)
      · rfl
    all_goals rfl

section HubVLEquivAPI
variable {N S L : Type*} [DecidableEq N] (G : FlexDisaggGrid N S L)
  (hhub : G.hub ∈ G.allowedNodes) (x : DisaggSol G.allowedNodes S L)

@[simp, grind =] lemma disagg_equiv_hubVL_dHub :
    (disagg_equiv_hubVL G hhub x).dHub = ∑ n, x.d n := by rfl
@[simp, grind =] lemma disagg_equiv_hubVL_δ (m : G.allowedNodes.erase G.hub) :
    (disagg_equiv_hubVL G hhub x).δ m = x.d ⟨m.1, Finset.mem_of_mem_erase m.2⟩ := by rfl
@[simp, grind =] lemma disagg_equiv_hubVL_p : (disagg_equiv_hubVL G hhub x).p = x.p := by rfl
@[simp, grind =] lemma disagg_equiv_hubVL_f : (disagg_equiv_hubVL G hhub x).f = x.f := by rfl
@[simp, grind =] lemma disagg_equiv_hubVL_θ : (disagg_equiv_hubVL G hhub x).θ = x.θ := by rfl

private lemma hubVLNodeDemand_disagg_equiv_hubVL (n : N) :
    hubVLNodeDemand G.allowedNodes G.hub
      (disagg_equiv_hubVL G hhub x).dHub (disagg_equiv_hubVL G hhub x).δ n =
      disaggNodeDemand G.allowedNodes x.d n := by
  dsimp only [hubVLNodeDemand, disaggNodeDemand, disagg_equiv_hubVL_dHub, disagg_equiv_hubVL_δ]
  split_ifs with h1 h2
  · subst h1
    rw [disagg_equiv_hubVL_dHub]
    simp_rw [disagg_equiv_hubVL_δ]
    linarith [sum_allowed_eq_hub_add_erase G.allowedNodes G.hub h2 x.d]
  · subst h1; exact absurd hhub h2
  all_goals rfl

variable [Fintype S] [Fintype L]

/-- Exact feasibility equivalence between `IsFeasibleHubVL` and `IsFeasibleDisagg` under
`disagg_equiv_hubVL`. -/
theorem isFeasibleHubVL_iff :
    IsFeasibleHubVL G (disagg_equiv_hubVL G hhub x) ↔ IsFeasibleDisagg G x := by
  have hhub_load : (∑ n, x.d n) -
      (∑ m : G.allowedNodes.erase G.hub, x.d ⟨m.1, Finset.mem_of_mem_erase m.2⟩) =
      x.d ⟨G.hub, hhub⟩ := by
    linarith [sum_allowed_eq_hub_add_erase G.allowedNodes G.hub hhub x.d]
  constructor
  · intro hy
    refine ⟨fun n => ?_, hy.dHub_nonneg, hy.dHub_le, fun n => ?_, hy.kvl, hy.p_nonneg, hy.p_le,
      hy.angle_lower, hy.angle_upper, hy.f_nonneg⟩
    · have hbal := hy.balance n
      rw [disagg_equiv_hubVL_f, disagg_equiv_hubVL_p,
        hubVLNodeDemand_disagg_equiv_hubVL G hhub x] at hbal
      exact hbal
    · by_cases hn : n.1 = G.hub
      · have h0 := hy.hub_load_nonneg
        simp only [disagg_equiv_hubVL_dHub, disagg_equiv_hubVL_δ, hhub_load] at h0
        rw [show n = ⟨G.hub, hhub⟩ from Subtype.ext hn]
        exact h0
      · exact hy.δ_nonneg ⟨n.1, Finset.mem_erase.mpr ⟨hn, n.2⟩⟩
  · intro hx
    refine ⟨fun n => ?_, hx.total_d_nonneg, hx.total_d_le,
      fun m => hx.d_nonneg ⟨m.1, Finset.mem_of_mem_erase m.2⟩,
      ?_, hx.kvl, hx.p_nonneg, hx.p_le, hx.angle_lower, hx.angle_upper, hx.f_nonneg⟩
    · have hbal := hx.balance n
      rw [disagg_equiv_hubVL_f, disagg_equiv_hubVL_p,
        hubVLNodeDemand_disagg_equiv_hubVL G hhub x]
      exact hbal
    · simp only [disagg_equiv_hubVL_dHub, disagg_equiv_hubVL_δ, hhub_load]
      exact hx.d_nonneg ⟨G.hub, hhub⟩

/-- Exact objective preservation under `disagg_equiv_hubVL`. -/
theorem hubVLObj_eq_disaggObj :
    hubVLObj G (disagg_equiv_hubVL G hhub x) = disaggObj G x := by
  rw [hubVLObj_def, disaggObj_def]; simp

/-- Exact global optimality equivalence between `IsOptimalHubVL` and `IsOptimalDisagg` under
`disagg_equiv_hubVL`. -/
theorem isOptimalHubVL_iff :
    IsOptimalHubVL G (disagg_equiv_hubVL G hhub x) ↔ IsOptimalDisagg G x := by
  rw [isOptimalHubVL_def, isOptimalDisagg_iff, isFeasibleHubVL_iff G hhub x,
    hubVLObj_eq_disaggObj G hhub x]
  refine and_congr_right' ⟨fun h y hy => ?_, fun h z hz => ?_⟩
  · rw [← hubVLObj_eq_disaggObj G hhub y]; exact h _ ((isFeasibleHubVL_iff G hhub y).mpr hy)
  · let y := (disagg_equiv_hubVL G hhub).symm z
    have hyz : disagg_equiv_hubVL G hhub y = z := (disagg_equiv_hubVL G hhub).apply_symm_apply z
    rw [← hyz] at hz ⊢; rw [hubVLObj_eq_disaggObj G hhub y]
    exact h y ((isFeasibleHubVL_iff G hhub y).mp hz)

end HubVLEquivAPI

/-! ### 4. Hub-Spoke Partial Lagrangian, Prosumer Profit, and Self-Shift Witness -/

/-- Partial Lagrangian dualizing nodal power balance in `HubVLSol` with multipliers `\pi`. -/
def hubVLLagrangian {N S L : Type*} [Fintype N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) (π : N → ℝ) : ℝ :=
  hubVLObj G y - ∑ n : N, π n *
    ((∑ k with flexDirRec G k = n, y.f k) + (∑ i with G.supplierNode i = n, y.p i) -
      (∑ k with flexDirSnd G k = n, y.f k) - hubVLNodeDemand G.allowedNodes G.hub y.dHub y.δ n)

lemma hubVLLagrangian_def {N S L : Type*} [Fintype N] [Fintype S] [Fintype L] [DecidableEq N]
    (G : FlexDisaggGrid N S L) (y : HubVLSol G.allowedNodes G.hub S L) (π : N → ℝ) :
    hubVLLagrangian G y π = hubVLObj G y - ∑ n : N, π n *
      ((∑ k with flexDirRec G k = n, y.f k) + (∑ i with G.supplierNode i = n, y.p i) -
        (∑ k with flexDirSnd G k = n, y.f k) -
        hubVLNodeDemand G.allowedNodes G.hub y.dHub y.δ n) := by rfl

/-- Prosumer profit identity for flexible consumers: charging `dHub` at `\pi_{n_h}` and
remunerating virtual shifts `\delta_m` by `(\pi_{n_h} - \pi_m) \delta_m` equals disaggregated
node-by-node consumer surplus across `\mathcal{N}_d`. -/
theorem hubVL_prosumer_profit_eq {N : Type*} [DecidableEq N]
    (allowedNodes : Finset N) (hub : N) (αd : ℝ) (π : N → ℝ)
    (dHub : ℝ) (δ : (allowedNodes.erase hub) → ℝ) :
    (αd - π hub) * dHub + ∑ m : allowedNodes.erase hub, (π hub - π m.1) * δ m =
      (αd - π hub) * (dHub - ∑ m : allowedNodes.erase hub, δ m) +
        ∑ m : allowedNodes.erase hub, (αd - π m.1) * δ m := by
  rw [mul_sub, Finset.mul_sum]
  have hsum : (∑ m : allowedNodes.erase hub, (αd - π m.1) * δ m) -
      (∑ m : allowedNodes.erase hub, (αd - π hub) * δ m) =
      ∑ m : allowedNodes.erase hub, (π hub - π m.1) * δ m := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Exact Lagrangian profit decomposition for `hubVLLagrangian` separating prosumer, supplier,
and directed transmission profits. -/
theorem hubVLLagrangian_eq_neg_sum_profits {N S L : Type*} [Fintype N] [Fintype S] [Fintype L]
    [DecidableEq N] (G : FlexDisaggGrid N S L) (hhub : G.hub ∈ G.allowedNodes)
    (y : HubVLSol G.allowedNodes G.hub S L) (π : N → ℝ) :
    hubVLLagrangian G y π =
      -((G.bidPriceD - π G.hub) * y.dHub +
          ∑ m : G.allowedNodes.erase G.hub, (π G.hub - π m.1) * y.δ m) -
        (∑ i, flexSupplierProfit G π y.p i) - (∑ k, flexDirEdgeProfit G π y.f k) := by
  let x := (disagg_equiv_hubVL G hhub).symm y
  rw [← (disagg_equiv_hubVL G hhub).apply_symm_apply y]
  have hlag_eq : hubVLLagrangian G (disagg_equiv_hubVL G hhub x) π = disaggLagrangian G x π := by
    rw [hubVLLagrangian_def, disaggLagrangian_def, hubVLObj_eq_disaggObj G hhub x]
    simp only [disagg_equiv_hubVL_f, disagg_equiv_hubVL_p,
      hubVLNodeDemand_disagg_equiv_hubVL G hhub x]
  rw [hlag_eq, disaggLagrangian_eq_neg_sum_profits, flexConsumerProfit_def,
    sum_allowed_eq_hub_add_erase G.allowedNodes G.hub hhub]
  have hhub_d : x.d ⟨G.hub, hhub⟩ = (disagg_equiv_hubVL G hhub x).dHub -
      ∑ m : G.allowedNodes.erase G.hub, (disagg_equiv_hubVL G hhub x).δ m := by
    simp only [disagg_equiv_hubVL_dHub, disagg_equiv_hubVL_δ]
    linarith [sum_allowed_eq_hub_add_erase G.allowedNodes G.hub hhub x.d]
  rw [hhub_d]
  have hpros := hubVL_prosumer_profit_eq G.allowedNodes G.hub G.bidPriceD π
    (disagg_equiv_hubVL G hhub x).dHub (disagg_equiv_hubVL G hhub x).δ
  simp only [disagg_equiv_hubVL_p, disagg_equiv_hubVL_f, disagg_equiv_hubVL_δ] at hpros ⊢
  linarith

/-- Literal map from `(d, \delta)` with `\delta` indexed over all `allowedNodes` (including a
self-shift `\delta_{n_h, n_h}`) to disaggregated nodal demands `d_n`. -/
def hubVLSelfShiftToDisagg {N : Type*} [DecidableEq N] (allowedNodes : Finset N) (hub : N)
    (dHub : ℝ) (δ : allowedNodes → ℝ) : allowedNodes → ℝ :=
  fun n => if n.1 = hub then dHub - ∑ m : allowedNodes, δ m else δ n

/-- **Self-shift non-injectivity witness**: if a free self-shift variable `\delta_{n_h, n_h} \ge 0`
is included in the sum over all `n \in \mathcal{N}_d`, two distinct feasible pairs `(d₀, 0)` and
`(d₀ + c, \mathrm{single}\; n_h\; c)` induce the exact same disaggregated load vector. -/
theorem exists_counterexample_hubVL_self_shift_not_injective :
    ∃ (G : FlexDisaggGrid (Fin 2) (Fin 1) (Fin 1)) (d₁ d₂ : ℝ) (δ₁ δ₂ : G.allowedNodes → ℝ),
      G.Nonneg ∧ (d₁, δ₁) ≠ (d₂, δ₂) ∧
      (0 ≤ d₁ ∧ d₁ ≤ G.capD ∧ (∀ n, 0 ≤ δ₁ n) ∧ 0 ≤ d₁ - ∑ n, δ₁ n) ∧
      (0 ≤ d₂ ∧ d₂ ≤ G.capD ∧ (∀ n, 0 ≤ δ₂ n) ∧ 0 ≤ d₂ - ∑ n, δ₂ n) ∧
      hubVLSelfShiftToDisagg G.allowedNodes G.hub d₁ δ₁ =
        hubVLSelfShiftToDisagg G.allowedNodes G.hub d₂ δ₂ := by
  let G : FlexDisaggGrid (Fin 2) (Fin 1) (Fin 1) :=
    ⟨fun _ => 0, fun _ => 1, fun _ => 5, fun _ => 0, fun _ => 1, fun _ => 1,
     fun _ => 0, fun _ => 5, 0, Finset.univ, 10, 4⟩
  let h₀ : G.allowedNodes := ⟨0, Finset.mem_univ _⟩
  let δ₁ : G.allowedNodes → ℝ := fun _ => 0
  let δ₂ : G.allowedNodes → ℝ := fun n => if n = h₀ then 1 else 0
  have hsum1 : (∑ m : G.allowedNodes, δ₁ m) = 0 := by simp [δ₁]
  have hsum2 : (∑ m : G.allowedNodes, δ₂ m) = 1 := by simp [δ₂]
  refine ⟨G, 1, 2, δ₁, δ₂, ?_, fun h => by have := congrArg Prod.fst h; norm_num at this,
    ⟨by norm_num, by norm_num [G], fun _ => le_rfl, by rw [hsum1]; norm_num⟩,
    ⟨by norm_num, by norm_num [G], fun n => by dsimp [δ₂]; split_ifs <;> norm_num,
      by rw [hsum2]; norm_num⟩, ?_⟩
  · rw [FlexDisaggGrid.nonneg_iff]
    refine ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, by norm_num [G], by norm_num [G]⟩
    · intro i; fin_cases i; norm_num [G]
    · intro i; fin_cases i; norm_num [G]
    · intro l; fin_cases l; norm_num [G]
    · intro l; fin_cases l; norm_num [G]
    · intro l; fin_cases l; norm_num [G]
  · ext n
    dsimp only [hubVLSelfShiftToDisagg]
    rw [hsum1, hsum2]
    by_cases h1 : n.1 = G.hub
    · simp [h1]; norm_num
    · simp only [h1, ↓reduceIte, δ₁, δ₂]
      split_ifs with h_eq0
      · exact absurd (congrArg Subtype.val h_eq0) h1
      · rfl

end Papers.arxiv_2105_11416
