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

public import Mathlib.Data.Finset.Lattice.Fold
public import Papers.arxiv_2105_11416.MarketProperties

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Space-Time Pricing Bounds, Virtual-Link Congestion, and Capacity Sensitivity

Pricing properties and parametric virtual-link capacity sensitivity of the space-time electricity
market clearing formulation from Section 3.2 of Zhang and Zavala (`arXiv:2105.11416v3`).

## Main declarations

- `Papers.arxiv_2105_11416.clearedSuppliers`, `Papers.arxiv_2105_11416.clearedConsumers`,
  `Papers.arxiv_2105_11416.st_cleared_supplier_le_price`,
  `Papers.arxiv_2105_11416.st_price_le_cleared_consumer`,
  `Papers.arxiv_2105_11416.st_price_bound`,
  `Papers.arxiv_2105_11416.st_price_bound_of_omega_eq_zero`:
  cleared supplier/consumer `Finset`s and nodal LMP bounds.
- `Papers.arxiv_2105_11416.st_virtualLink_pos_imp_le`,
  `Papers.arxiv_2105_11416.st_virtualLink_eq_zero_of_lt_bidPrice`,
  `Papers.arxiv_2105_11416.st_piHat_recv_le_snd_of_pos_flow`,
  `Papers.arxiv_2105_11416.st_virtualLink_strict_profit_imp_eq_cap`,
  `Papers.arxiv_2105_11416.st_unitProfit_nonpos_of_lt_cap`,
  `Papers.arxiv_2105_11416.st_virtualLink_interior_imp_eq_bidPrice`,
  `Papers.arxiv_2105_11416.st_virtualLink_interior_piHat_eq_of_bidPrice_zero`,
  `Papers.arxiv_2105_11416.st_compCap_mul_eq_zero`,
  `Papers.arxiv_2105_11416.st_omega_trichotomy`,
  `Papers.arxiv_2105_11416.exists_counterexample_omega_lower_sign`:
  virtual-link activation, congestion complementarity, `\omega` sign trichotomy, and sign-typo
  witness.
- `Papers.arxiv_2105_11416.isSTPrimalFeasible_expandVirtualLinkCap_of_nonneg`,
  `Papers.arxiv_2105_11416.stDualFun_sub_expandVirtualLinkCap`,
  `Papers.arxiv_2105_11416.st_no_effect_persists`,
  `Papers.arxiv_2105_11416.st_no_effect_pos_part_eq`,
  `Papers.arxiv_2105_11416.st_no_effect_of_pos_flow`,
  `Papers.arxiv_2105_11416.st_no_effect_ce_of_pos_flow`,
  `Papers.arxiv_2105_11416.exists_counterexample_no_effect_dual_degeneracy`:
  uncongested virtual-link capacity expansion and dual-degeneracy boundary witness.
- `Papers.arxiv_2105_11416.st_max_unitProfit_antitone`,
  `Papers.arxiv_2105_11416.st_decrease_price_diff_zero`,
  `Papers.arxiv_2105_11416.st_decrease_price_diff_step`,
  `Papers.arxiv_2105_11416.st_decrease_price_diff`,
  `Papers.arxiv_2105_11416.exists_counterexample_decrease_price_diff_zero_cap`:
  congested virtual-link capacity expansion and zero-base-capacity boundary witness.

## Source correspondence

- Cleared supplier/consumer sets and LMP bounds (`thm:st_price_bound`, Section 3.2):
  `clearedSuppliers`, `clearedConsumers`, `st_price_bound`, `st_price_bound_of_omega_eq_zero`.
- Virtual-link activation, congestion complementarity, and `\omega` sign trichotomy (Section 3.2):
  `st_virtualLink_pos_imp_le`, `st_virtualLink_strict_profit_imp_eq_cap`,
  `st_virtualLink_interior_imp_eq_bidPrice`, `st_compCap_mul_eq_zero`, `st_omega_trichotomy`,
  `exists_counterexample_omega_lower_sign`.
- Uncongested virtual-link capacity expansion (`thm:no_effect`, `\eqref{eq:unitprofitsame}`,
  Section 3.2): `st_no_effect_persists`, `st_no_effect_pos_part_eq`, `st_no_effect_of_pos_flow`,
  `exists_counterexample_no_effect_dual_degeneracy`.
- Congested virtual-link capacity expansion (`thm:decrease_price_diff`, `\eqref{thm_eq1}`,
  `\eqref{thm_eq2}`, Section 3.2): `st_max_unitProfit_antitone`, `st_decrease_price_diff_zero`,
  `st_decrease_price_diff_step`, `st_decrease_price_diff`,
  `exists_counterexample_decrease_price_diff_zero_cap`.

## Formalization Notes

- In `arXiv:2105.11416v3` Section 3.2, the third bullet of the `\omega_{n,t}` sign interpretation
  writes `\omega^l_{n,t} < 0` in place of `\omega^l_{n,t} > 0`; `st_omega_trichotomy` states the
  positivity condition `0 < y.ωl n t` and `exists_counterexample_omega_lower_sign` exhibits a
  competitive equilibrium where `y.omega () () < 0` and `0 < y.ωl () ()`.
- In `thm:no_effect`, when `\delta^{*0}_v = 0 < \bar{\delta}^0_v` under dual degeneracy, alternate
  dual optima at `0` and `\epsilon` can have distinct negative unit profits
  (`exists_counterexample_no_effect_dual_degeneracy`), whereas
  `0 < \delta^{*0}_v < \bar{\delta}^0_v` forces exact equality across all dual optima
  (`st_no_effect_of_pos_flow`).
- In `thm:decrease_price_diff`, when `\bar{\delta}^0_v = 0`, dual degeneracy allows negative unit
  profit to increase across `\epsilon > 0` (`exists_counterexample_decrease_price_diff_zero_cap`),
  whereas `0 < \bar{\delta}^0_v` guarantees monotonicity across all dual optima
  (`st_decrease_price_diff`).
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Cleared supplier and consumer price bounds -/

/-- Set `\mathcal{S}^*_{n,t}` of cleared suppliers connected to node `n` with `0 < x.p i t`. -/
noncomputable def clearedSuppliers {N T S D L V : Type*} [Fintype S]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (n : N) (t : T) : Finset S :=
  have := Classical.propDecidable
  Finset.univ.filter fun i ↦ M.supplierNode i = n ∧ 0 < x.p i t

@[simp, grind =]
lemma mem_clearedSuppliers_iff {N T S D L V : Type*} [Fintype S]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (n : N) (t : T) (i : S) :
    i ∈ clearedSuppliers M x n t ↔ M.supplierNode i = n ∧ 0 < x.p i t := by
  simp [clearedSuppliers]

/-- Set `\mathcal{D}^*_{n,t}` of cleared consumers connected to node `n` with `0 < x.d j t`. -/
noncomputable def clearedConsumers {N T S D L V : Type*} [Fintype D]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (n : N) (t : T) : Finset D :=
  have := Classical.propDecidable
  Finset.univ.filter fun j ↦ M.consumerNode j = n ∧ 0 < x.d j t

@[simp, grind =]
lemma mem_clearedConsumers_iff {N T S D L V : Type*} [Fintype D]
    (M : SpaceTimeMarket N T S D L) (x : STPrimalSol N T S D L V) (n : N) (t : T) (j : D) :
    j ∈ clearedConsumers M x n t ↔ M.consumerNode j = n ∧ 0 < x.d j t := by
  simp [clearedConsumers]

/-- At any competitive equilibrium, the nodal LMP at `(n, t)` is bounded below by the bid price of
every cleared supplier at `(n, t)`. -/
theorem st_cleared_supplier_le_price {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {n : N} {t : T} {i : S} (hi : i ∈ clearedSuppliers M x n t) :
    M.bidPriceP i t ≤ y.π n t := by
  rw [mem_clearedSuppliers_iff] at hi
  have hprof := (st_cost_recovery M links δbar hce).1 i t
  rw [stSupplierProfit_def, hi.1] at hprof
  by_contra hlt; push Not at hlt; nlinarith [hi.2]

/-- At any competitive equilibrium, the nodal LMP at `(n, t)` is bounded above by the
`\omega`-adjusted bid price `\alpha^d_{j,t} - \omega_{n,t}` of every cleared consumer at
`(n, t)`. -/
theorem st_price_le_cleared_consumer {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {n : N} {t : T} {j : D} (hj : j ∈ clearedConsumers M x n t) :
    y.π n t ≤ M.bidPriceD j t - y.omega n t := by
  rw [mem_clearedConsumers_iff] at hj
  have hprof := (st_cost_recovery M links δbar hce).2.1 j t
  rw [stConsumerProfit_def, hj.1, STDualSol.piHat_def] at hprof
  by_contra hlt; push Not at hlt; nlinarith [hj.2]

/-- **Cleared supplier and consumer LMP bounds**: at any competitive equilibrium, whenever both
`clearedSuppliers M x n t` and `clearedConsumers M x n t` are nonempty, `\pi_{n,t}` lies between the
maximum cleared supplier bid price and the minimum `\omega`-adjusted cleared consumer bid price. -/
theorem st_price_bound {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {n : N} {t : T}
    (hs : (clearedSuppliers M x n t).Nonempty) (hd : (clearedConsumers M x n t).Nonempty) :
    (clearedSuppliers M x n t).sup' hs (fun i ↦ M.bidPriceP i t) ≤ y.π n t ∧
      y.π n t ≤ (clearedConsumers M x n t).inf' hd (fun j ↦ M.bidPriceD j t - y.omega n t) :=
  ⟨Finset.sup'_le hs _ fun _ hi ↦ st_cleared_supplier_le_price M links δbar hce hi,
   Finset.le_inf' hd _ fun _ hj ↦ st_price_le_cleared_consumer M links δbar hce hj⟩

/-- When computing capacity constraints are inactive (`y.omega n t = 0`), the nodal LMP at `(n, t)`
is bounded directly between cleared supplier bid prices and cleared consumer bid prices. -/
theorem st_price_bound_of_omega_eq_zero {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {n : N} {t : T} (hω : y.omega n t = 0)
    (hs : (clearedSuppliers M x n t).Nonempty) (hd : (clearedConsumers M x n t).Nonempty) :
    (clearedSuppliers M x n t).sup' hs (fun i ↦ M.bidPriceP i t) ≤ y.π n t ∧
      y.π n t ≤ (clearedConsumers M x n t).inf' hd (fun j ↦ M.bidPriceD j t) :=
  ⟨Finset.sup'_le hs _ fun _ hi ↦ st_cleared_supplier_le_price M links δbar hce hi,
   Finset.le_inf' hd _ fun _ hj ↦ by
     have h := st_price_le_cleared_consumer M links δbar hce hj; linarith⟩

/-! ### 2. Virtual-link activation, congestion complementarity, and `\omega` sign trichotomy -/

/-- **Virtual-link activation threshold**: at any competitive equilibrium, `0 < x.δ v` implies that
the adjusted price difference between sending and receiving nodes covers `(links v).bidPrice`. -/
theorem st_virtualLink_pos_imp_le {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {v : V} (hpos : 0 < x.δ v) :
    (links v).bidPrice ≤
      y.piHat (links v).snd.1 (links v).snd.2 - y.piHat (links v).recv.1 (links v).recv.2 := by
  have hprof := (st_cost_recovery M links δbar hce).2.2.1 v
  rw [stVirtualLinkProfit_def] at hprof
  by_contra hlt; push Not at hlt; nlinarith

/-- Contrapositive of virtual-link activation: if the adjusted price difference is strictly below
`(links v).bidPrice`, virtual link `v` carries zero flow. -/
theorem st_virtualLink_eq_zero_of_lt_bidPrice {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {v : V}
    (hlt : y.piHat (links v).snd.1 (links v).snd.2 -
      y.piHat (links v).recv.1 (links v).recv.2 < (links v).bidPrice) :
    x.δ v = 0 := by
  have hx := ((isSTCompetitiveEquilibrium_iff M links δbar x y).mp hce).1
  have hδ0 := ((isSTPrimalFeasible_iff M links δbar x).mp hx).2.2.2.2.2.2.1 v
  by_contra hne
  linarith [st_virtualLink_pos_imp_le M links δbar hce (lt_of_le_of_ne hδ0.1 (Ne.symm hne))]

/-- When a virtual link has nonnegative shifting bid cost and positive flow, the adjusted price at
its receiving node does not exceed that at its sending node. -/
theorem st_piHat_recv_le_snd_of_pos_flow {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {v : V} (hbp : 0 ≤ (links v).bidPrice) (hpos : 0 < x.δ v) :
    y.piHat (links v).recv.1 (links v).recv.2 ≤ y.piHat (links v).snd.1 (links v).snd.2 := by
  linarith [st_virtualLink_pos_imp_le M links δbar hce hpos]

/-- **Strict unit profit implies congestion**: at any competitive equilibrium, if the adjusted
price difference strictly exceeds `(links v).bidPrice`, then `x.δ v = δbar v`. -/
theorem st_virtualLink_strict_profit_imp_eq_cap {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {v : V}
    (hgt : (links v).bidPrice <
      y.piHat (links v).snd.1 (links v).snd.2 - y.piHat (links v).recv.1 (links v).recv.2) :
    x.δ v = δbar v := by
  rw [isSTCompetitiveEquilibrium_iff] at hce
  rcases hce with ⟨hx, _, _, _, hVopt, _, _, _⟩
  have hδ := ((isSTPrimalFeasible_iff M links δbar x).mp hx).2.2.2.2.2.2.1 v
  have hmax := hVopt v (δbar v) (hδ.1.trans hδ.2) le_rfl
  rw [stVirtualLinkProfit_def] at hmax
  by_contra hne
  have hlt : x.δ v < δbar v := lt_of_le_of_ne hδ.2 hne
  nlinarith

/-- Contrapositive of congestion complementarity: if `x.δ v < δbar v`, the unit profit of `v` at
equilibrium adjusted prices is nonpositive. -/
theorem st_unitProfit_nonpos_of_lt_cap {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {v : V} (hlt : x.δ v < δbar v) :
    virtualLinkUnitProfit (links v) y.piHat ≤ 0 := by
  rw [virtualLinkUnitProfit_def]
  by_contra hpos; push Not at hpos
  linarith [st_virtualLink_strict_profit_imp_eq_cap M links δbar hce (by linarith)]

/-- **Interior virtual-link flow pins the adjusted price difference**: if `0 < x.δ v < δbar v` at
a competitive equilibrium, the adjusted price difference across `v` equals `(links v).bidPrice`. -/
theorem st_virtualLink_interior_imp_eq_bidPrice {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {v : V} (hpos : 0 < x.δ v) (hlt : x.δ v < δbar v) :
    y.piHat (links v).snd.1 (links v).snd.2 -
      y.piHat (links v).recv.1 (links v).recv.2 = (links v).bidPrice := by
  have hge := st_virtualLink_pos_imp_le M links δbar hce hpos
  have hle := st_unitProfit_nonpos_of_lt_cap M links δbar hce hlt
  rw [virtualLinkUnitProfit_def] at hle; linarith

/-- Zero-bid-price homogenization corollary: an uncongested active virtual link with zero bid cost
equalizes the adjusted prices at its sending and receiving space-time nodes. -/
theorem st_virtualLink_interior_piHat_eq_of_bidPrice_zero {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y)
    {v : V} (hbp : (links v).bidPrice = 0) (hpos : 0 < x.δ v) (hlt : x.δ v < δbar v) :
    y.piHat (links v).snd.1 (links v).snd.2 = y.piHat (links v).recv.1 (links v).recv.2 := by
  linarith [st_virtualLink_interior_imp_eq_bidPrice M links δbar hce hpos hlt]

/-- **Computing-capacity multiplier complementarity**: at any competitive equilibrium with
`0 < M.compCap n t`, the upper and lower multipliers satisfy `y.ωu n t * y.ωl n t = 0`. -/
theorem st_compCap_mul_eq_zero {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {n : N} {t : T} (hcap : 0 < M.compCap n t) :
    y.ωu n t * y.ωl n t = 0 := by
  rw [isSTCompetitiveEquilibrium_iff] at hce
  have hU := hce.2.2.2.2.2.2.1 n t
  have hL := hce.2.2.2.2.2.2.2 n t
  have hprod : (y.ωu n t * y.ωl n t) * M.compCap n t = 0 := by
    calc
      (y.ωu n t * y.ωl n t) * M.compCap n t
        = y.ωl n t * (y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t)) +
            y.ωu n t * (y.ωl n t * withdrawnLoad M links x n t) := by ring
      _ = 0 := by rw [hU, hL]; ring
  exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hcap)

/-- **Sign trichotomy for net computing-capacity dual `\omega_{n,t}`**: at any competitive
equilibrium with `0 < M.compCap n t`, the sign of `y.omega n t` uniquely determines which bound
multiplier is positive and pins `withdrawnLoad` when nonzero. -/
theorem st_omega_trichotomy {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) {n : N} {t : T} (hcap : 0 < M.compCap n t) :
    (y.omega n t = 0 ↔ y.ωu n t = 0 ∧ y.ωl n t = 0) ∧
    (0 < y.omega n t ↔ 0 < y.ωu n t ∧ y.ωl n t = 0) ∧
    (y.omega n t < 0 ↔ y.ωu n t = 0 ∧ 0 < y.ωl n t) ∧
    (0 < y.omega n t → withdrawnLoad M links x n t = M.compCap n t) ∧
    (y.omega n t < 0 → withdrawnLoad M links x n t = 0) := by
  have hmul := st_compCap_mul_eq_zero M links δbar hce hcap
  rw [isSTCompetitiveEquilibrium_iff] at hce
  have hy := (isSTDualFeasible_iff y).mp hce.2.1
  have hωu0 := hy.1 n t
  have hωl0 := hy.2 n t
  have hU := hce.2.2.2.2.2.2.1 n t
  have hL := hce.2.2.2.2.2.2.2 n t
  rw [STDualSol.omega_def]
  rcases mul_eq_zero.mp hmul with hu0 | hl0
  · refine ⟨⟨fun _ ↦ ⟨hu0, by linarith⟩, fun ⟨_, _⟩ ↦ by linarith⟩,
      ⟨fun _ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith⟩,
      ⟨fun _ ↦ ⟨hu0, by linarith⟩, fun ⟨_, _⟩ ↦ by linarith⟩,
      fun _ ↦ by linarith, fun _ ↦ (mul_eq_zero.mp hL).resolve_left (by linarith)⟩
  · refine ⟨⟨fun _ ↦ ⟨by linarith, hl0⟩, fun ⟨_, _⟩ ↦ by linarith⟩,
      ⟨fun _ ↦ ⟨by linarith, hl0⟩, fun ⟨_, _⟩ ↦ by linarith⟩,
      ⟨fun _ ↦ by linarith, fun ⟨_, _⟩ ↦ by linarith⟩, fun _ ↦ ?_, fun _ ↦ by linarith⟩
    have hsub := (mul_eq_zero.mp hU).resolve_left (by linarith); linarith

/-- **Witness refuting the printed lower computing-capacity dual sign convention**: on a
nonnegative 1-bus 1-period market with `0 < M.compCap () ()`, there exists a competitive
equilibrium `(x, y)` where `y.omega () () < 0` and `0 < y.ωl () ()` (so `¬ y.ωl () () < 0`). -/
theorem exists_counterexample_omega_lower_sign :
    ∃ (M : SpaceTimeMarket Unit Unit Unit Unit Empty)
      (links : Unit → VirtualLink Unit Unit) (δbar : Unit → ℝ)
      (x : STPrimalSol Unit Unit Unit Unit Empty Unit) (y : STDualSol Unit Unit),
      M.Nonneg ∧ AreNonnegVirtualLinks links δbar ∧ 0 < M.compCap () () ∧
      IsSTCompetitiveEquilibrium M links δbar x y ∧
      y.omega () () < 0 ∧ 0 < y.ωl () () ∧ ¬ y.ωl () () < 0 := by
  let M : SpaceTimeMarket Unit Unit Unit Unit Empty :=
    SpaceTimeMarket.ofTemporal (fun _ _ ↦ 20) (fun _ _ ↦ 10)
      (fun _ ↦ 5) (fun _ ↦ 10) (fun _ ↦ 10)
  let links : Unit → VirtualLink Unit Unit :=
    fun _ ↦ { snd := ((), ()), recv := ((), ()), bidPrice := 1 }
  let δbar : Unit → ℝ := fun _ ↦ 1
  let x : STPrimalSol Unit Unit Unit Unit Empty Unit := STPrimalSol.zero
  let y : STDualSol Unit Unit := ⟨fun _ _ ↦ 15, fun _ _ ↦ 0, fun _ _ ↦ 10⟩
  have hM : M.Nonneg := by
    dsimp only [M]; rw [SpaceTimeMarket.nonneg_ofTemporal_iff]; norm_num
  have hlinks : AreNonnegVirtualLinks links δbar := by
    rw [areNonnegVirtualLinks_iff]; intro _; simp [links, δbar]
  have hce : IsSTCompetitiveEquilibrium M links δbar x y := by
    rw [isSTCompetitiveEquilibrium_iff]
    refine ⟨zero_isSTPrimalFeasible M links δbar hM (fun _ ↦ zero_le_one),
      (isSTDualFeasible_iff y).mpr ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ by norm_num⟩,
      fun i t p' hp'0 _ ↦ ?_, fun j t d' hd'0 _ ↦ ?_, fun v δ' hδ'0 _ ↦ ?_,
      fun _ _ _ _ _ _ ↦ ?_, fun _ _ ↦ by simp [y], fun _ _ ↦ by simp [x, y]⟩
    · simp only [stSupplierProfit_def, M, x, y, SpaceTimeMarket.ofTemporal_bidPriceP,
        STPrimalSol.zero_p, mul_zero]
      linarith
    · simp only [stConsumerProfit_def, STDualSol.piHat_apply, M, x, y,
        SpaceTimeMarket.ofTemporal_bidPriceD, STPrimalSol.zero_d, mul_zero]
      norm_num
    · simp only [stVirtualLinkProfit_def, STDualSol.piHat_apply, links, x, y,
        STPrimalSol.zero_δ, mul_zero]
      linarith
    · simp [stDirEdgeProfit_def]
  refine ⟨M, links, δbar, x, y, hM, hlinks, by norm_num [M], hce, ?_, ?_, ?_⟩ <;> simp [y]

/-! ### 3. Uncongested virtual-link capacity expansion -/

/-- Expanding a single virtual-link capacity by `0 ≤ ε` preserves primal feasibility. -/
theorem isSTPrimalFeasible_expandVirtualLinkCap_of_nonneg {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) {ε : ℝ} (hε : 0 ≤ ε)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalFeasible M links δbar₀ x) :
    IsSTPrimalFeasible M links (expandVirtualLinkCap δbar₀ v₀ ε) x := by
  rw [isSTPrimalFeasible_iff] at hx ⊢
  rcases hx with ⟨hbal, hkvl, hcomp, hd, hp, hang, hδ, hf⟩
  refine ⟨hbal, hkvl, hcomp, hd, hp, hang, fun v ↦ ⟨(hδ v).1, ?_⟩, hf⟩
  by_cases hv : v = v₀
  · subst hv; rw [expandVirtualLinkCap_self]; linarith [(hδ v).2]
  · rw [expandVirtualLinkCap_of_ne δbar₀ ε hv]; exact (hδ v).2

private lemma isSTPrimalFeasible_of_expandVirtualLinkCap_le {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (ε : ℝ) {x : STPrimalSol N T S D L V}
    (hx : IsSTPrimalFeasible M links (expandVirtualLinkCap δbar₀ v₀ ε) x)
    (hle : x.δ v₀ ≤ δbar₀ v₀) :
    IsSTPrimalFeasible M links δbar₀ x := by
  rw [isSTPrimalFeasible_iff] at hx ⊢
  rcases hx with ⟨hbal, hkvl, hcomp, hd, hp, hang, hδ, hf⟩
  refine ⟨hbal, hkvl, hcomp, hd, hp, hang, fun v ↦ ⟨(hδ v).1, ?_⟩, hf⟩
  by_cases hv : v = v₀
  · subst hv; exact hle
  · have hv' := (hδ v).2; rwa [expandVirtualLinkCap_of_ne δbar₀ ε hv] at hv'

/-- Exact difference between `\mathcal{D}^0(y)` and `\mathcal{D}^\epsilon(y)` when adding capacity
`\epsilon` to virtual link `v₀`. -/
theorem stDualFun_sub_expandVirtualLinkCap {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (ε : ℝ) (y : STDualSol N T) :
    stDualFun M links δbar₀ y - stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) y =
      max (virtualLinkUnitProfit (links v₀) y.piHat) 0 * ε := by
  rw [stDualFun_def, stDualFun_def]
  have hsum : (∑ v : V,
        max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 *
          expandVirtualLinkCap δbar₀ v₀ ε v) -
      (∑ v : V,
        max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar₀ v) =
      max (virtualLinkUnitProfit (links v₀) y.piHat) 0 * ε := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ v : V,
        max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 *
          expandVirtualLinkCap δbar₀ v₀ ε v -
        max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar₀ v =
        if v = v₀ then max (virtualLinkUnitProfit (links v₀) y.piHat) 0 * ε else 0 := fun v ↦ by
      by_cases hv : v = v₀
      · subst hv; simp only [ite_true, expandVirtualLinkCap_self, virtualLinkUnitProfit_def]; ring
      · simp [hv]
    simp_rw [hterm]; simp
  linarith

private lemma stDualFun_expandVirtualLinkCap_le {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) {ε : ℝ} (hε : 0 ≤ ε) (y : STDualSol N T) :
    stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) y ≤ stDualFun M links δbar₀ y := by
  have hdiff := stDualFun_sub_expandVirtualLinkCap M links δbar₀ v₀ ε y
  have hnn : 0 ≤ max (virtualLinkUnitProfit (links v₀) y.piHat) 0 * ε :=
    mul_nonneg (le_max_right _ 0) hε
  linarith

/-- **Persistence of uncongested equilibrium under capacity expansion**: if `(x₀, y₀)` is a
competitive equilibrium for `δbar₀` with `x₀.δ v₀ < δbar₀ v₀` and `0 ≤ ε`, then `(x₀, y₀)` remains
a competitive equilibrium for `expandVirtualLinkCap δbar₀ v₀ ε` with unchanged dual value. -/
theorem st_no_effect_persists {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) {ε : ℝ} (hε : 0 ≤ ε)
    {x₀ : STPrimalSol N T S D L V} {y₀ : STDualSol N T}
    (hce₀ : IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀) (hlt : x₀.δ v₀ < δbar₀ v₀) :
    IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ v₀ ε) x₀ y₀ ∧
      stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) y₀ = stDualFun M links δbar₀ y₀ := by
  have hnp : virtualLinkUnitProfit (links v₀) y₀.piHat ≤ 0 :=
    st_unitProfit_nonpos_of_lt_cap M links δbar₀ hce₀ hlt
  have hcr := (st_cost_recovery M links δbar₀ hce₀).2.2.1 v₀
  rcases (isSTCompetitiveEquilibrium_iff M links δbar₀ x₀ y₀).mp hce₀ with
    ⟨hx₀, hy₀, hS, hD, hV, hF, hU, hL⟩
  have hδ0 := ((isSTPrimalFeasible_iff M links δbar₀ x₀).mp hx₀).2.2.2.2.2.2.1 v₀
  have hprof0 : stVirtualLinkProfit links y₀.piHat v₀ x₀.δ = 0 := by
    rw [stVirtualLinkProfit_eq_unitProfit_mul] at hcr ⊢
    exact le_antisymm (mul_nonpos_of_nonpos_of_nonneg hnp hδ0.1) hcr
  refine ⟨?_, ?_⟩
  · rw [isSTCompetitiveEquilibrium_iff]
    refine ⟨isSTPrimalFeasible_expandVirtualLinkCap_of_nonneg M links δbar₀ v₀ hε hx₀,
      hy₀, hS, hD, fun v δ' hδ'0 hδ'u ↦ ?_, hF, hU, hL⟩
    by_cases hv : v = v₀
    · subst hv; rw [hprof0, ← virtualLinkUnitProfit_def]
      exact mul_nonpos_of_nonpos_of_nonneg hnp hδ'0
    · rw [expandVirtualLinkCap_of_ne δbar₀ ε hv] at hδ'u; exact hV v δ' hδ'0 hδ'u
  · have hdiff := stDualFun_sub_expandVirtualLinkCap M links δbar₀ v₀ ε y₀
    rw [max_eq_right hnp, zero_mul] at hdiff; linarith

/-- When `x₀.δ v₀ < δbar₀ v₀` at `(x₀, y₀)` and `0 < ε`, every dual optimal solution `yε` of the
expanded market attains the same dual value as `y₀` and has nonpositive unit profit on `v₀`. -/
theorem st_no_effect_pos_part_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t) {ε : ℝ} (hε : 0 < ε)
    {x₀ : STPrimalSol N T S D L V} {y₀ yε : STDualSol N T}
    (hce₀ : IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀) (hlt : x₀.δ v₀ < δbar₀ v₀)
    (hyε : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε) :
    stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) yε = stDualFun M links δbar₀ y₀ ∧
      virtualLinkUnitProfit (links v₀) yε.piHat ≤ 0 ∧
      max (virtualLinkUnitProfit (links v₀) yε.piHat) 0 =
        max (virtualLinkUnitProfit (links v₀) y₀.piHat) 0 := by
  have hy₀Opt := isSTDualOptimal_of_competitive_equilibrium M links δbar₀ hbpF hce₀
  have hpers := st_no_effect_persists M links δbar₀ v₀ hε.le hce₀ hlt
  rw [isSTDualOptimal_iff] at hy₀Opt hyε
  have h1 := hyε.2 y₀ hy₀Opt.1
  have h2 := stDualFun_expandVirtualLinkCap_le M links δbar₀ v₀ hε.le yε
  have h3 := hy₀Opt.2 yε hyε.1
  have hval : stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) yε =
      stDualFun M links δbar₀ y₀ := by linarith [hpers.2]
  have hsub : stDualFun M links δbar₀ yε -
      stDualFun M links (expandVirtualLinkCap δbar₀ v₀ ε) yε = 0 := by linarith [hpers.2]
  rw [stDualFun_sub_expandVirtualLinkCap] at hsub
  have hmaxε : max (virtualLinkUnitProfit (links v₀) yε.piHat) 0 = 0 :=
    (mul_eq_zero.mp hsub).resolve_right (ne_of_gt hε)
  have hleε : virtualLinkUnitProfit (links v₀) yε.piHat ≤ 0 := by
    linarith [le_max_left (virtualLinkUnitProfit (links v₀) yε.piHat) 0]
  have hle₀ := st_unitProfit_nonpos_of_lt_cap M links δbar₀ hce₀ hlt
  exact ⟨hval, hleε, by rw [hmaxε, max_eq_right hle₀]⟩

/-- **Uncongested virtual-link capacity expansion**: if `0 < x₀.δ v₀ < δbar₀ v₀` at a base
competitive equilibrium `(x₀, y₀)`, then for every `0 < ε` and every dual optimal `yε` of
`expandVirtualLinkCap δbar₀ v₀ ε`, the unit profit of `v₀` is unchanged. -/
theorem st_no_effect_of_pos_flow {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t) {ε : ℝ} (hε : 0 < ε)
    {x₀ : STPrimalSol N T S D L V} {y₀ yε : STDualSol N T}
    (hce₀ : IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀)
    (hpos : 0 < x₀.δ v₀) (hlt : x₀.δ v₀ < δbar₀ v₀)
    (hyε : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε) :
    virtualLinkUnitProfit (links v₀) yε.piHat = virtualLinkUnitProfit (links v₀) y₀.piHat := by
  have hpos_part := st_no_effect_pos_part_eq M links δbar₀ v₀ hbpF hε hce₀ hlt hyε
  have hce₀' := (isSTCompetitiveEquilibrium_iff M links δbar₀ x₀ y₀).mp hce₀
  have hgap₀ := (stZeroGap_iff M links δbar₀ hbpF hce₀'.1 hce₀'.2.1).mpr hce₀
  have hx₀ε := isSTPrimalFeasible_expandVirtualLinkCap_of_nonneg M links δbar₀ v₀ hε.le hce₀'.1
  have hyεFeas := ((isSTDualOptimal_iff M links (expandVirtualLinkCap δbar₀ v₀ ε) yε).mp hyε).1
  have hceε := (stZeroGap_iff M links (expandVirtualLinkCap δbar₀ v₀ ε) hbpF hx₀ε hyεFeas).mp
    (hpos_part.1.trans hgap₀)
  have hltε : x₀.δ v₀ < expandVirtualLinkCap δbar₀ v₀ ε v₀ := by
    rw [expandVirtualLinkCap_self]; linarith
  rw [virtualLinkUnitProfit_def, virtualLinkUnitProfit_def,
    st_virtualLink_interior_imp_eq_bidPrice M links (expandVirtualLinkCap δbar₀ v₀ ε) hceε
      hpos hltε,
    st_virtualLink_interior_imp_eq_bidPrice M links δbar₀ hce₀ hpos hlt]

/-- Competitive-equilibrium corollary of `st_no_effect_of_pos_flow` for any expanded competitive
equilibrium `(xε, yε)`. -/
theorem st_no_effect_ce_of_pos_flow {N T S D L V : Type*}
    [Finite N] [Finite T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t) {ε : ℝ} (hε : 0 < ε)
    {x₀ xε : STPrimalSol N T S D L V} {y₀ yε : STDualSol N T}
    (hce₀ : IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀)
    (hpos : 0 < x₀.δ v₀) (hlt : x₀.δ v₀ < δbar₀ v₀)
    (hceε : IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ v₀ ε) xε yε) :
    virtualLinkUnitProfit (links v₀) yε.piHat = virtualLinkUnitProfit (links v₀) y₀.piHat := by
  cases nonempty_fintype N
  cases nonempty_fintype T
  exact st_no_effect_of_pos_flow M links δbar₀ v₀ hbpF hε hce₀ hpos hlt
    (isSTDualOptimal_of_competitive_equilibrium M links (expandVirtualLinkCap δbar₀ v₀ ε)
      hbpF hceε)

/-! ### 4. Congested virtual-link capacity expansion and boundary counterexamples -/

/-- **Antitonicity of positive-part unit profit**: for any `0 < ε`, any base dual optimal `y₀`, and
any expanded dual optimal `yε`, the positive part `max (Δ_{v₀}(y.piHat)) 0` is nonincreasing. -/
theorem st_max_unitProfit_antitone {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) {ε : ℝ} (hε : 0 < ε) {y₀ yε : STDualSol N T}
    (hy₀ : IsSTDualOptimal M links δbar₀ y₀)
    (hyε : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε) :
    max (virtualLinkUnitProfit (links v₀) yε.piHat) 0 ≤
      max (virtualLinkUnitProfit (links v₀) y₀.piHat) 0 := by
  rw [isSTDualOptimal_iff] at hy₀ hyε
  have h1 := hy₀.2 yε hyε.1
  have h2 := hyε.2 y₀ hy₀.1
  have hsub₀ := stDualFun_sub_expandVirtualLinkCap M links δbar₀ v₀ ε y₀
  have hsubε := stDualFun_sub_expandVirtualLinkCap M links δbar₀ v₀ ε yε
  have hmul : max (virtualLinkUnitProfit (links v₀) yε.piHat) 0 * ε ≤
      max (virtualLinkUnitProfit (links v₀) y₀.piHat) 0 * ε := by linarith
  exact le_of_mul_le_mul_right hmul hε

/-- **Congested virtual-link capacity expansion from base**: if `0 < δbar₀ v₀` and `x₀` is
primal optimal for `δbar₀` with `x₀.δ v₀ = δbar₀ v₀`, then for every `0 < ε`, every base dual
optimal `y₀`, and every expanded dual optimal `yε`, unit profit satisfies
`virtualLinkUnitProfit (links v₀) yε.piHat ≤ virtualLinkUnitProfit (links v₀) y₀.piHat`. -/
theorem st_decrease_price_diff_zero {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t) (hcap_pos : 0 < δbar₀ v₀)
    {x₀ : STPrimalSol N T S D L V} (hx₀ : IsSTPrimalOptimal M links δbar₀ x₀)
    (hcong : x₀.δ v₀ = δbar₀ v₀) {ε : ℝ} (hε : 0 < ε) {y₀ yε : STDualSol N T}
    (hy₀ : IsSTDualOptimal M links δbar₀ y₀)
    (hyε : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε) :
    virtualLinkUnitProfit (links v₀) yε.piHat ≤ virtualLinkUnitProfit (links v₀) y₀.piHat := by
  obtain ⟨yStar, hyStar, hEqStar⟩ :=
    exists_isSTDualOptimal_of_isSTPrimalOptimal M links δbar₀ hbpF hx₀
  have hx₀Feas := ((isSTPrimalOptimal_iff M links δbar₀ x₀).mp hx₀).1
  have hy₀' := (isSTDualOptimal_iff M links δbar₀ y₀).mp hy₀
  have hyStar' := (isSTDualOptimal_iff M links δbar₀ yStar).mp hyStar
  have hle1 := hy₀'.2 yStar hyStar'.1
  have hle2 := stWeakDuality M links δbar₀ hbpF hx₀Feas hy₀'.1
  have hce₀ := (stZeroGap_iff M links δbar₀ hbpF hx₀Feas hy₀'.1).mp (by linarith)
  have hnn₀ : 0 ≤ virtualLinkUnitProfit (links v₀) y₀.piHat := by
    rw [virtualLinkUnitProfit_def]
    linarith [st_virtualLink_pos_imp_le M links δbar₀ hce₀ (hcong ▸ hcap_pos)]
  calc
    virtualLinkUnitProfit (links v₀) yε.piHat
      ≤ max (virtualLinkUnitProfit (links v₀) yε.piHat) 0 := le_max_left _ 0
    _ ≤ max (virtualLinkUnitProfit (links v₀) y₀.piHat) 0 :=
        st_max_unitProfit_antitone M links δbar₀ v₀ hε hy₀ hyε
    _ = virtualLinkUnitProfit (links v₀) y₀.piHat := max_eq_left hnn₀

/-- **Congested virtual-link capacity expansion across increments**: under `M.Nonneg`,
`∀ v, 0 ≤ δbar₀ v`, `0 < δbar₀ v₀`, and base congestion `x₀.δ v₀ = δbar₀ v₀`, for any
`0 < ε₁ < ε₂` and any dual optima `y₁` at `ε₁` and `y₂` at `ε₂`, unit profit satisfies
`virtualLinkUnitProfit (links v₀) y₂.piHat ≤ virtualLinkUnitProfit (links v₀) y₁.piHat`. -/
theorem st_decrease_price_diff_step {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hM : M.Nonneg) (hδ₀ : ∀ v, 0 ≤ δbar₀ v) (hcap_pos : 0 < δbar₀ v₀)
    {x₀ : STPrimalSol N T S D L V} (hx₀ : IsSTPrimalOptimal M links δbar₀ x₀)
    (hcong : x₀.δ v₀ = δbar₀ v₀) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ < ε₂)
    {y₁ y₂ : STDualSol N T}
    (hy₁ : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε₁) y₁)
    (hy₂ : IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε₂) y₂) :
    virtualLinkUnitProfit (links v₀) y₂.piHat ≤ virtualLinkUnitProfit (links v₀) y₁.piHat := by
  have hbpF : ∀ l t, 0 ≤ M.bidPriceF l t := ((SpaceTimeMarket.nonneg_iff M).mp hM).2.2.2.2.2.1
  let δbar₁ : V → ℝ := expandVirtualLinkCap δbar₀ v₀ ε₁
  have hδ₁ : ∀ v, 0 ≤ δbar₁ v := fun v ↦ by
    dsimp [δbar₁]
    by_cases hv : v = v₀
    · subst hv; rw [expandVirtualLinkCap_self]; linarith [hδ₀ v]
    · rw [expandVirtualLinkCap_of_ne δbar₀ ε₁ hv]; exact hδ₀ v
  have hexp : expandVirtualLinkCap δbar₁ v₀ (ε₂ - ε₁) = expandVirtualLinkCap δbar₀ v₀ ε₂ := by
    dsimp [δbar₁]; rw [expandVirtualLinkCap_add]; congr 1; ring
  have hy₂' : IsSTDualOptimal M links (expandVirtualLinkCap δbar₁ v₀ (ε₂ - ε₁)) y₂ :=
    hexp.symm ▸ hy₂
  have hstep : 0 < ε₂ - ε₁ := sub_pos.mpr hε₁₂
  obtain ⟨x₁, hx₁Opt, hEq₁⟩ :=
    exists_isSTPrimalOptimal_of_isSTDualOptimal M links δbar₁ hM hδ₁ hy₁
  have hx₁Feas := ((isSTPrimalOptimal_iff M links δbar₁ x₁).mp hx₁Opt).1
  have hy₁Feas := ((isSTDualOptimal_iff M links δbar₁ y₁).mp hy₁).1
  have hce₁ := (stZeroGap_iff M links δbar₁ hbpF hx₁Feas hy₁Feas).mp hEq₁.symm
  have hδx₁ := ((isSTPrimalFeasible_iff M links δbar₁ x₁).mp hx₁Feas).2.2.2.2.2.2.1 v₀
  have hcap₁_pos : 0 < δbar₁ v₀ := by dsimp [δbar₁]; rw [expandVirtualLinkCap_self]; linarith
  rcases lt_or_eq_of_le hδx₁.2 with hlt₁ | heq₁
  · rcases eq_or_lt_of_le hδx₁.1 with hzero₁ | hpos₁
    · have hx₁Feas₀ := isSTPrimalFeasible_of_expandVirtualLinkCap_le M links δbar₀ v₀ ε₁ hx₁Feas
        (hzero₁.symm ▸ hδ₀ v₀)
      have hx₀Opt' := (isSTPrimalOptimal_iff M links δbar₀ x₀).mp hx₀
      have hx₁Opt' := (isSTPrimalOptimal_iff M links δbar₁ x₁).mp hx₁Opt
      have hx₀Feas₁ :=
        isSTPrimalFeasible_expandVirtualLinkCap_of_nonneg M links δbar₀ v₀ hε₁.le hx₀Opt'.1
      have hObjEq : stPrimalObj M links x₀ = stPrimalObj M links x₁ :=
        le_antisymm (hx₀Opt'.2 x₁ hx₁Feas₀) (hx₁Opt'.2 x₀ hx₀Feas₁)
      have hce₀₁ := (stZeroGap_iff M links δbar₁ hbpF hx₀Feas₁ hy₁Feas).mp
        (hEq₁.symm.trans hObjEq.symm)
      have hlt₀₁ : x₀.δ v₀ < δbar₁ v₀ := by
        dsimp [δbar₁]; rw [expandVirtualLinkCap_self]; linarith
      exact (st_no_effect_of_pos_flow M links δbar₁ v₀ hbpF hstep hce₀₁
        (hcong ▸ hcap_pos) hlt₀₁ hy₂').le
    · exact (st_no_effect_of_pos_flow M links δbar₁ v₀ hbpF hstep hce₁ hpos₁ hlt₁ hy₂').le
  · exact st_decrease_price_diff_zero M links δbar₁ v₀ hbpF hcap₁_pos hx₁Opt heq₁ hstep hy₁ hy₂'

/-- **Congested virtual-link capacity expansion**: monotonicity across both base comparison and
incremental comparisons when `0 < δbar₀ v₀` and `x₀.δ v₀ = δbar₀ v₀`. -/
theorem st_decrease_price_diff {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T] [DecidableEq V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₀ : V → ℝ) (v₀ : V) (hM : M.Nonneg) (hδ₀ : ∀ v, 0 ≤ δbar₀ v) (hcap_pos : 0 < δbar₀ v₀)
    {x₀ : STPrimalSol N T S D L V} {y₀ : STDualSol N T}
    (hce₀ : IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀) (hcong : x₀.δ v₀ = δbar₀ v₀) :
    (∀ {ε : ℝ} {yε : STDualSol N T}, 0 < ε →
      IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε) yε →
      virtualLinkUnitProfit (links v₀) yε.piHat ≤ virtualLinkUnitProfit (links v₀) y₀.piHat) ∧
    (∀ {ε₁ ε₂ : ℝ} {y₁ y₂ : STDualSol N T}, 0 < ε₁ → ε₁ < ε₂ →
      IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε₁) y₁ →
      IsSTDualOptimal M links (expandVirtualLinkCap δbar₀ v₀ ε₂) y₂ →
      virtualLinkUnitProfit (links v₀) y₂.piHat ≤ virtualLinkUnitProfit (links v₀) y₁.piHat) := by
  have hbpF : ∀ l t, 0 ≤ M.bidPriceF l t := ((SpaceTimeMarket.nonneg_iff M).mp hM).2.2.2.2.2.1
  have hx₀ := isSTPrimalOptimal_of_competitive_equilibrium M links δbar₀ hbpF hce₀
  have hy₀ := isSTDualOptimal_of_competitive_equilibrium M links δbar₀ hbpF hce₀
  exact ⟨fun hε hyε ↦ st_decrease_price_diff_zero M links δbar₀ v₀ hbpF hcap_pos hx₀ hcong hε
      hy₀ hyε,
    fun hε₁ hε₁₂ hy₁ hy₂ ↦
      st_decrease_price_diff_step M links δbar₀ v₀ hM hδ₀ hcap_pos hx₀ hcong hε₁ hε₁₂ hy₁ hy₂⟩

private def dualDegenerateMarket : SpaceTimeMarket (Fin 2) Unit (Fin 2) (Fin 2) Empty :=
  SpaceTimeMarket.ofSpatial
    id (fun i ↦ if i = 0 then 5 else 10) (fun i ↦ if i = 0 then 20 else 10)
    id (fun j ↦ if j = 0 then 8 else 20) (fun _ ↦ 10)
    Empty.elim Empty.elim Empty.elim Empty.elim Empty.elim (fun _ ↦ 20)

private def dualDegenerateLinks : Unit → VirtualLink (Fin 2) Unit :=
  fun _ ↦ { snd := (0, ()), recv := (1, ()), bidPrice := 1 }

private def dualDegeneratePrimal : STPrimalSol (Fin 2) Unit (Fin 2) (Fin 2) Empty Unit :=
  ⟨fun _ _ ↦ 10, fun _ _ ↦ 10, fun k ↦ Empty.elim k.1, fun _ _ ↦ 0, fun _ ↦ 0⟩

private def dualDegenerateDual (π₁ : ℝ) : STDualSol (Fin 2) Unit :=
  ⟨fun n _ ↦ if n = 0 then 5 else π₁, fun _ _ ↦ 0, fun _ _ ↦ 0⟩

private lemma dualDegenerateMarket_nonneg : dualDegenerateMarket.Nonneg := by
  rw [dualDegenerateMarket, SpaceTimeMarket.nonneg_ofSpatial_iff]
  refine ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun j ↦ by fin_cases j <;> norm_num, fun _ ↦ by norm_num,
    fun l ↦ Empty.elim l, fun l ↦ Empty.elim l, fun l ↦ Empty.elim l, fun _ ↦ by norm_num⟩

private lemma dualDegenerate_ce {c π₁ : ℝ} (hc : 0 ≤ c) (hπ₁_lo : 10 ≤ π₁) (hπ₁_hi : π₁ ≤ 20) :
    IsSTCompetitiveEquilibrium dualDegenerateMarket dualDegenerateLinks (fun _ ↦ c)
      dualDegeneratePrimal (dualDegenerateDual π₁) := by
  rw [isSTCompetitiveEquilibrium_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ _ _ _ _ _ ↦ by simp,
    fun _ _ ↦ by simp [dualDegenerateDual], fun _ _ ↦ by simp [dualDegenerateDual]⟩
  · rw [isSTPrimalFeasible_iff]
    refine ⟨fun n _ ↦ ?_, fun l ↦ Empty.elim l, fun n _ ↦ ?_, fun j _ ↦ ?_,
      fun i _ ↦ ?_, fun l ↦ Empty.elim l, fun _ ↦ ⟨le_rfl, hc⟩, fun k ↦ Empty.elim k.1⟩
    · fin_cases n <;> simp [dualDegenerateMarket, dualDegenerateLinks, dualDegeneratePrimal]
    · fin_cases n <;> (simp only [withdrawnLoad_def, Finset.sum_filter, Fin.sum_univ_two,
        Fintype.sum_unique, dualDegenerateMarket, dualDegenerateLinks, dualDegeneratePrimal,
        SpaceTimeMarket.ofSpatial_consumerNode, SpaceTimeMarket.ofSpatial_compCap, id_eq,
        Prod.mk.injEq, and_true]; norm_num)
    · fin_cases j <;> simp [dualDegenerateMarket, dualDegeneratePrimal]
    · fin_cases i <;>
        norm_num [dualDegenerateMarket, dualDegeneratePrimal, SpaceTimeMarket.ofSpatial_capP]
  · rw [isSTDualFeasible_iff]; simp [dualDegenerateDual]
  · intro i _ p' hp'0 hp'u
    fin_cases i
    · simp [stSupplierProfit_def, dualDegenerateMarket, dualDegeneratePrimal, dualDegenerateDual]
    · simp only [stSupplierProfit_def, dualDegenerateMarket, SpaceTimeMarket.ofSpatial_supplierNode,
        SpaceTimeMarket.ofSpatial_bidPriceP, SpaceTimeMarket.ofSpatial_capP, id_eq,
        dualDegeneratePrimal, dualDegenerateDual] at hp'u ⊢
      norm_num at hp'u ⊢; nlinarith
  · intro j _ d' hd'0 hd'u
    fin_cases j
    · simp only [stConsumerProfit_def, STDualSol.piHat_apply, dualDegenerateMarket,
        SpaceTimeMarket.ofSpatial_consumerNode, SpaceTimeMarket.ofSpatial_bidPriceD,
        SpaceTimeMarket.ofSpatial_capD, id_eq, dualDegeneratePrimal, dualDegenerateDual] at hd'u ⊢
      norm_num at hd'u ⊢; linarith
    · simp only [stConsumerProfit_def, STDualSol.piHat_apply, dualDegenerateMarket,
        SpaceTimeMarket.ofSpatial_consumerNode, SpaceTimeMarket.ofSpatial_bidPriceD,
        SpaceTimeMarket.ofSpatial_capD, id_eq, dualDegeneratePrimal, dualDegenerateDual] at hd'u ⊢
      norm_num at hd'u ⊢; nlinarith
  · intro _ δ' hδ'0 _
    simp only [stVirtualLinkProfit_def, STDualSol.piHat_apply, dualDegenerateLinks,
      dualDegeneratePrimal, dualDegenerateDual]
    norm_num; nlinarith

/-- **Dual-degeneracy counterexample at zero uncongested flow (`x₀.δ v₀ = 0 < δbar₀ v₀`)**: on a
nonnegative market with nonnegative virtual links, when `x₀.δ v₀ = 0 < δbar₀ v₀`, alternate
competitive-equilibrium dual solutions at `0` and `ε > 0` can have distinct negative unit profits
on `v₀`. -/
theorem exists_counterexample_no_effect_dual_degeneracy :
    ∃ (M : SpaceTimeMarket (Fin 2) Unit (Fin 2) (Fin 2) Empty)
      (links : Unit → VirtualLink (Fin 2) Unit) (δbar₀ : Unit → ℝ)
      (x₀ xε : STPrimalSol (Fin 2) Unit (Fin 2) (Fin 2) Empty Unit)
      (y₀ yε : STDualSol (Fin 2) Unit) (ε : ℝ),
      M.Nonneg ∧ AreNonnegVirtualLinks links δbar₀ ∧ 0 < ε ∧ x₀.δ () < δbar₀ () ∧
      IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀ ∧
      IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ () ε) xε yε ∧
      virtualLinkUnitProfit (links ()) yε.piHat ≠ virtualLinkUnitProfit (links ()) y₀.piHat := by
  refine ⟨dualDegenerateMarket, dualDegenerateLinks, fun _ ↦ 1,
    dualDegeneratePrimal, dualDegeneratePrimal, dualDegenerateDual 10, dualDegenerateDual 20, 1,
    dualDegenerateMarket_nonneg, ?_, zero_lt_one, by simp [dualDegeneratePrimal],
    dualDegenerate_ce zero_le_one le_rfl (by norm_num), ?_, ?_⟩
  · rw [areNonnegVirtualLinks_iff]; intro _; simp [dualDegenerateLinks]
  · have hexp : expandVirtualLinkCap (fun _ : Unit ↦ (1 : ℝ)) () 1 = fun _ ↦ 2 := by
      ext u; cases u; norm_num [expandVirtualLinkCap_def]
    rw [hexp]; exact dualDegenerate_ce (by norm_num) (by norm_num) le_rfl
  · simp [virtualLinkUnitProfit_def, dualDegenerateLinks, dualDegenerateDual]

/-- **Zero-base-capacity counterexample (`δbar₀ v₀ = 0`)**: on a nonnegative market with
nonnegative virtual links, when `x₀.δ v₀ = 0 = δbar₀ v₀`, dual degeneracy allows an expanded
equilibrium dual at `ε > 0` to have strictly larger unit profit than a base equilibrium dual. -/
theorem exists_counterexample_decrease_price_diff_zero_cap :
    ∃ (M : SpaceTimeMarket (Fin 2) Unit (Fin 2) (Fin 2) Empty)
      (links : Unit → VirtualLink (Fin 2) Unit) (δbar₀ : Unit → ℝ)
      (x₀ xε : STPrimalSol (Fin 2) Unit (Fin 2) (Fin 2) Empty Unit)
      (y₀ yε : STDualSol (Fin 2) Unit) (ε : ℝ),
      M.Nonneg ∧ AreNonnegVirtualLinks links δbar₀ ∧ 0 < ε ∧ x₀.δ () = δbar₀ () ∧
      IsSTCompetitiveEquilibrium M links δbar₀ x₀ y₀ ∧
      IsSTCompetitiveEquilibrium M links (expandVirtualLinkCap δbar₀ () ε) xε yε ∧
      virtualLinkUnitProfit (links ()) y₀.piHat < virtualLinkUnitProfit (links ()) yε.piHat := by
  refine ⟨dualDegenerateMarket, dualDegenerateLinks, fun _ ↦ 0,
    dualDegeneratePrimal, dualDegeneratePrimal, dualDegenerateDual 20, dualDegenerateDual 10, 1,
    dualDegenerateMarket_nonneg, ?_, zero_lt_one, rfl,
    dualDegenerate_ce le_rfl (by norm_num) le_rfl, ?_, ?_⟩
  · rw [areNonnegVirtualLinks_iff]; intro _; simp [dualDegenerateLinks]
  · have hexp : expandVirtualLinkCap (fun _ : Unit ↦ (0 : ℝ)) () 1 = fun _ ↦ 1 := by
      ext u; cases u; norm_num [expandVirtualLinkCap_def]
    rw [hexp]; exact dualDegenerate_ce zero_le_one le_rfl (by norm_num)
  · simp [virtualLinkUnitProfit_def, dualDegenerateLinks, dualDegenerateDual]; norm_num

end Papers.arxiv_2105_11416
