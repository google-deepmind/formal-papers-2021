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

public import Papers.arxiv_2105_11416.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Space-Time Partial Lagrangian, Closed-Form Dual Function, and Weak Duality

Dual variables, participant profit functions, partial Lagrangian decomposition, closed-form
Lagrangian dual objective, exact infimum representation of the dual function, weak LP duality, and
discrepancy witness for the computing-capacity constant term from Sections 3.1–3.2 of Zhang and
Zavala (`arXiv:2105.11416v3`).

## Main declarations

- `Papers.arxiv_2105_11416.STDualSol`, `Papers.arxiv_2105_11416.STDualSol.omega`,
  `Papers.arxiv_2105_11416.STDualSol.piHat`, `Papers.arxiv_2105_11416.IsSTDualFeasible`:
  dual price and computing-capacity multiplier vectors.
- `Papers.arxiv_2105_11416.stSupplierProfit`, `Papers.arxiv_2105_11416.stConsumerProfit`,
  `Papers.arxiv_2105_11416.virtualLinkUnitProfit`,
  `Papers.arxiv_2105_11416.stVirtualLinkProfit`, `Papers.arxiv_2105_11416.stDirEdgeProfit`:
  participant profit functions.
- `Papers.arxiv_2105_11416.stLagrangian`,
  `Papers.arxiv_2105_11416.stLagrangian_eq_neg_sum_profits`,
  `Papers.arxiv_2105_11416.stDaCe_total_profit_eq`,
  `Papers.arxiv_2105_11416.exists_counterexample_omitted_compCap_lagrangian`,
  `Papers.arxiv_2105_11416.exists_counterexample_omitted_d_daCe_profit`:
  partial Lagrangian, exact profit decomposition, combined data-center profit identity, and
  concrete witnesses showing that dropping `-\sum_{n,t} \omega^u_{n,t} \bar{d}^{\max}_{n,t}` or
  `d_{j,t}` violates the respective identity.
- `Papers.arxiv_2105_11416.stTransProfitSet`, `Papers.arxiv_2105_11416.stTransMaxProfit`,
  `Papers.arxiv_2105_11416.stDualFun`, `Papers.arxiv_2105_11416.IsSTDualOptimal`,
  `Papers.arxiv_2105_11416.stDualFun_eq_sInf_stLagrangian`,
  `Papers.arxiv_2105_11416.stWeakDuality`:
  closed-form dual function, infimum equivalence with `\eqref{opt:dual}`, and weak LP duality.

## Source correspondence

- Partial Lagrangian `\eqref{eq:lagrangian}` and participant profit functions (Section 3.1):
  `STDualSol`, `stLagrangian`, `stLagrangian_eq_neg_sum_profits`, `stDaCe_total_profit_eq`.
- Dual problem `\eqref{opt:dual}`, separable subproblems `\eqref{eq:max_profit}`, and closed-form
  dual function (Sections 3.1–3.2): `stTransMaxProfit`, `stDualFun`, `stDualFun_le_stLagrangian`,
  `le_stDualFun_of_forall_le_stLagrangian`, `stDualFun_eq_sInf_stLagrangian`, `stWeakDuality`.

## Formalization Notes

- In `arXiv:2105.11416v3` Section 3.1, the second equality of `\eqref{eq:lagrangian}` and the
  closed-form dual objective display in Section 3.2 omit the constant term
  `-\sum_{n,t} \omega^u_{n,t} \bar{d}^{\max}_{n,t}` coming from the upper computing-capacity term
  `+\sum_{n,t} \omega^u_{n,t}(\hat{d}_{n,t} - \bar{d}^{\max}_{n,t})`; see
  `exists_counterexample_omitted_compCap_lagrangian` and `stLagrangian_eq_neg_sum_profits`.
- In Section 3.1, display (3.5) writes `\sum_{j,t} \alpha^d_{j,t}` in place of
  `\sum_{j,t} \alpha^d_{j,t} d_{j,t}`; `stDaCe_total_profit_eq` states the exact identity and
  `exists_counterexample_omitted_d_daCe_profit` exhibits a feasible counterexample.
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Dual variables and participant profit functions -/

/-- Dual variable vector `(\pi, \omega^u, \omega^l)` for the space-time market clearing
problem. -/
@[ext]
structure STDualSol (N T : Type*) where
  /-- Locational marginal prices (LMPs) `\pi_{n,t}` for nodal power balance constraints. -/
  π : N → T → ℝ
  /-- Dual variables `\omega^u_{n,t} \ge 0` for computing capacity upper bounds. -/
  ωu : N → T → ℝ
  /-- Dual variables `\omega^l_{n,t} \ge 0` for computing capacity lower bounds. -/
  ωl : N → T → ℝ

/-- Net computing-capacity dual adjustment `\omega_{n,t} := \omega^u_{n,t} - \omega^l_{n,t}`. -/
def STDualSol.omega {N T : Type*} (y : STDualSol N T) (n : N) (t : T) : ℝ :=
  y.ωu n t - y.ωl n t

/-- Adjusted price `\hat{\pi}_{n,t} := \pi_{n,t} + \omega_{n,t}` seen by flexible data
centers. -/
def STDualSol.piHat {N T : Type*} (y : STDualSol N T) (n : N) (t : T) : ℝ :=
  y.π n t + y.omega n t

lemma STDualSol.omega_def {N T : Type*} (y : STDualSol N T) (n : N) (t : T) :
    y.omega n t = y.ωu n t - y.ωl n t := by rfl

lemma STDualSol.piHat_def {N T : Type*} (y : STDualSol N T) (n : N) (t : T) :
    y.piHat n t = y.π n t + y.omega n t := by rfl

@[simp, grind =]
lemma STDualSol.omega_apply {N T : Type*} (y : STDualSol N T) (n : N) (t : T) :
    y.omega n t = y.ωu n t - y.ωl n t := by rfl

@[simp, grind =]
lemma STDualSol.piHat_apply {N T : Type*} (y : STDualSol N T) (n : N) (t : T) :
    y.piHat n t = y.π n t + y.ωu n t - y.ωl n t := by
  rw [STDualSol.piHat_def, STDualSol.omega_def]
  ring

/-- Dual feasibility for `(\pi, \omega^u, \omega^l)`: nonnegativity of the inequality dual
multipliers `\omega^u_{n,t} \ge 0` and `\omega^l_{n,t} \ge 0`. -/
def IsSTDualFeasible {N T : Type*} (y : STDualSol N T) : Prop :=
  (∀ n t, 0 ≤ y.ωu n t) ∧ (∀ n t, 0 ≤ y.ωl n t)

lemma isSTDualFeasible_def {N T : Type*} (y : STDualSol N T) :
    IsSTDualFeasible y = ((∀ n t, 0 ≤ y.ωu n t) ∧ (∀ n t, 0 ≤ y.ωl n t)) := by rfl

@[simp, grind =]
lemma isSTDualFeasible_iff {N T : Type*} (y : STDualSol N T) :
    IsSTDualFeasible y ↔ (∀ n t, 0 ≤ y.ωu n t) ∧ (∀ n t, 0 ≤ y.ωl n t) := by rfl

/-- Supplier profit `\phi^p_{i,t} = (\pi_{n(i),t} - \alpha^p_{i,t}) p_{i,t}`. -/
def stSupplierProfit {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (π : N → T → ℝ) (i : S) (t : T) (p : S → T → ℝ) : ℝ :=
  (π (M.supplierNode i) t - M.bidPriceP i t) * p i t

lemma stSupplierProfit_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (π : N → T → ℝ) (i : S) (t : T) (p : S → T → ℝ) :
    stSupplierProfit M π i t p = (π (M.supplierNode i) t - M.bidPriceP i t) * p i t := by rfl

/-- Consumer profit `\phi^d_{j,t} = (\alpha^d_{j,t} - \hat{\pi}_{n(j),t}) d_{j,t}`. -/
def stConsumerProfit {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (piHat : N → T → ℝ)
    (j : D) (t : T) (d : D → T → ℝ) : ℝ :=
  (M.bidPriceD j t - piHat (M.consumerNode j) t) * d j t

lemma stConsumerProfit_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (piHat : N → T → ℝ) (j : D) (t : T) (d : D → T → ℝ) :
    stConsumerProfit M piHat j t d =
      (M.bidPriceD j t - piHat (M.consumerNode j) t) * d j t := by rfl

/-- Unit profit `\Delta_v(\hat{\pi}) := \hat{\pi}_{\mathrm{snd}(v)} - \hat{\pi}_{\mathrm{rec}(v)}
- \alpha^\delta_v` of virtual link `v` at adjusted prices `piHat`. -/
def virtualLinkUnitProfit {N T : Type*}
    (link : VirtualLink N T) (piHat : N → T → ℝ) : ℝ :=
  piHat link.snd.1 link.snd.2 - piHat link.recv.1 link.recv.2 - link.bidPrice

lemma virtualLinkUnitProfit_def {N T : Type*}
    (link : VirtualLink N T) (piHat : N → T → ℝ) :
    virtualLinkUnitProfit link piHat =
      piHat link.snd.1 link.snd.2 - piHat link.recv.1 link.recv.2 - link.bidPrice := by rfl

/-- Virtual link profit
`\phi^\delta_v = (\hat{\pi}_{\mathrm{snd}(v)} - \hat{\pi}_{\mathrm{rec}(v)} - \alpha^\delta_v)
\delta_v`. -/
def stVirtualLinkProfit {N T V : Type*}
    (links : V → VirtualLink N T) (piHat : N → T → ℝ) (v : V) (δ : V → ℝ) : ℝ :=
  (piHat (links v).snd.1 (links v).snd.2 -
    piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) * δ v

lemma stVirtualLinkProfit_def {N T V : Type*}
    (links : V → VirtualLink N T) (piHat : N → T → ℝ) (v : V) (δ : V → ℝ) :
    stVirtualLinkProfit links piHat v δ =
      (piHat (links v).snd.1 (links v).snd.2 -
        piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) * δ v := by rfl

lemma stVirtualLinkProfit_eq_unitProfit_mul {N T V : Type*}
    (links : V → VirtualLink N T) (piHat : N → T → ℝ) (v : V) (δ : V → ℝ) :
    stVirtualLinkProfit links piHat v δ = virtualLinkUnitProfit (links v) piHat * δ v := by rfl

/-- Directed transmission edge profit
`\phi^f_{k,t} = (\pi_{\mathrm{rec}(k),t} - \pi_{\mathrm{snd}(k),t} - \alpha^f_{k,t}) f_{k,t}`. -/
def stDirEdgeProfit {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (k : STDirEdge L) (f_t : STDirEdge L → ℝ) : ℝ :=
  (π_t (stDirRec M k) - π_t (stDirSnd M k) - stDirBidPrice M k t) * f_t k

lemma stDirEdgeProfit_def {N T S D L : Type*}
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (k : STDirEdge L) (f_t : STDirEdge L → ℝ) :
    stDirEdgeProfit M π_t t k f_t =
      (π_t (stDirRec M k) - π_t (stDirSnd M k) - stDirBidPrice M k t) * f_t k := by rfl

/-! ### 2. Partial Lagrangian and profit decomposition -/

/-- Partial Lagrange function `L(d, p, f, \theta, \delta, \pi, \omega)` dualizing nodal power
balance and computing capacity bounds. -/
def stLagrangian {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (y : STDualSol N T) : ℝ :=
  stPrimalObj M links x
    - ∑ t, ∑ n, y.π n t * (
        (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v) - (∑ k with stDirSnd M k = n, x.f k t) -
        (∑ j with M.consumerNode j = n, x.d j t) - (∑ v with (links v).recv = (n, t), x.δ v))
    + ∑ n, ∑ t, y.ωu n t * (withdrawnLoad M links x n t - M.compCap n t)
    - ∑ n, ∑ t, y.ωl n t * withdrawnLoad M links x n t

lemma stLagrangian_def {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (y : STDualSol N T) :
    stLagrangian M links x y =
      stPrimalObj M links x
        - ∑ t, ∑ n, y.π n t * (
            (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
            (∑ v with (links v).snd = (n, t), x.δ v) - (∑ k with stDirSnd M k = n, x.f k t) -
            (∑ j with M.consumerNode j = n, x.d j t) - (∑ v with (links v).recv = (n, t), x.δ v))
        + ∑ n, ∑ t, y.ωu n t * (withdrawnLoad M links x n t - M.compCap n t)
        - ∑ n, ∑ t, y.ωl n t * withdrawnLoad M links x n t := by rfl

private lemma sum_mul_sum_filter_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (c : β → ℝ) (a : α → ℝ) :
    (∑ b : β, c b * ∑ x with g x = b, a x) = ∑ x : α, c (g x) * a x := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => c (g x) * a x)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

private lemma sum_nt_mul_sum_filter_eq {N T V : Type*}
    [Fintype N] [Fintype T] [Fintype V] [DecidableEq N] [DecidableEq T]
    (g : V → N × T) (c : N → T → ℝ) (a : V → ℝ) :
    (∑ n : N, ∑ t : T, c n t * ∑ v with g v = (n, t), a v) =
      ∑ v : V, c (g v).1 (g v).2 * a v := by
  have hprod := (Fintype.sum_prod_type
    (fun p : N × T => c p.1 p.2 * ∑ v with g v = p, a v)).symm
  dsimp only at hprod
  rw [hprod]
  exact sum_mul_sum_filter_eq g (fun p : N × T => c p.1 p.2) a

private lemma sum_nt_mul_withdrawnLoad {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype D] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (c : N → T → ℝ) (x : STPrimalSol N T S D L V) :
    (∑ n, ∑ t, c n t * withdrawnLoad M links x n t) =
      (∑ t, ∑ j, c (M.consumerNode j) t * x.d j t) +
      (∑ v, c (links v).recv.1 (links v).recv.2 * x.δ v) -
      (∑ v, c (links v).snd.1 (links v).snd.2 * x.δ v) := by
  simp_rw [withdrawnLoad_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ n, ∑ t, c n t * ∑ j with M.consumerNode j = n, x.d j t) =
      ∑ t, ∑ j, c (M.consumerNode j) t * x.d j t := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq M.consumerNode (fun n => c n t) (fun j => x.d j t)
  rw [h1, sum_nt_mul_sum_filter_eq (fun v => (links v).recv) c x.δ,
    sum_nt_mul_sum_filter_eq (fun v => (links v).snd) c x.δ]

/-- Exact profit decomposition of the partial Lagrangian `stLagrangian`: the negative sum of
consumer, virtual-link, transmission, and supplier profits minus the computing capacity upper-bound
multiplier sum. -/
theorem stLagrangian_eq_neg_sum_profits {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (y : STDualSol N T) :
    stLagrangian M links x y =
      - (∑ j, ∑ t, stConsumerProfit M y.piHat j t x.d)
      - (∑ v, stVirtualLinkProfit links y.piHat v x.δ)
      - (∑ k, ∑ t, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))
      - (∑ i, ∑ t, stSupplierProfit M y.π i t x.p)
      - (∑ n, ∑ t, y.ωu n t * M.compCap n t) := by
  rw [stLagrangian_def, stPrimalObj_def]
  have hπ1 : (∑ t, ∑ n, y.π n t * ∑ k with stDirRec M k = n, x.f k t) =
      ∑ t, ∑ k, y.π (stDirRec M k) t * x.f k t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq (stDirRec M) (fun n => y.π n t) (fun k => x.f k t)
  have hπ2 : (∑ t, ∑ n, y.π n t * ∑ i with M.supplierNode i = n, x.p i t) =
      ∑ t, ∑ i, y.π (M.supplierNode i) t * x.p i t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq M.supplierNode (fun n => y.π n t) (fun i => x.p i t)
  have hπ3 : (∑ t, ∑ n, y.π n t * ∑ v with (links v).snd = (n, t), x.δ v) =
      ∑ v, y.π (links v).snd.1 (links v).snd.2 * x.δ v := by
    rw [Finset.sum_comm]
    exact sum_nt_mul_sum_filter_eq (fun v => (links v).snd) y.π x.δ
  have hπ4 : (∑ t, ∑ n, y.π n t * ∑ k with stDirSnd M k = n, x.f k t) =
      ∑ t, ∑ k, y.π (stDirSnd M k) t * x.f k t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq (stDirSnd M) (fun n => y.π n t) (fun k => x.f k t)
  have hπ5 : (∑ t, ∑ n, y.π n t * ∑ j with M.consumerNode j = n, x.d j t) =
      ∑ t, ∑ j, y.π (M.consumerNode j) t * x.d j t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq M.consumerNode (fun n => y.π n t) (fun j => x.d j t)
  have hπ6 : (∑ t, ∑ n, y.π n t * ∑ v with (links v).recv = (n, t), x.δ v) =
      ∑ v, y.π (links v).recv.1 (links v).recv.2 * x.δ v := by
    rw [Finset.sum_comm]
    exact sum_nt_mul_sum_filter_eq (fun v => (links v).recv) y.π x.δ
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hπ1, hπ2, hπ3, hπ4, hπ5, hπ6, sum_nt_mul_withdrawnLoad M links y.ωu x,
    sum_nt_mul_withdrawnLoad M links y.ωl x]
  simp only [stConsumerProfit_def, stVirtualLinkProfit_def, stDirEdgeProfit_def,
    stSupplierProfit_def, STDualSol.piHat_apply]
  rw [Finset.sum_comm (f := fun j t => (M.bidPriceD j t -
      (y.π (M.consumerNode j) t + y.ωu (M.consumerNode j) t -
        y.ωl (M.consumerNode j) t)) * x.d j t),
    Finset.sum_comm (f := fun k t => (y.π (stDirRec M k) t - y.π (stDirSnd M k) t -
      stDirBidPrice M k t) * x.f k t),
    Finset.sum_comm (f := fun i t => (y.π (M.supplierNode i) t - M.bidPriceP i t) * x.p i t)]
  simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Combined data center profit identity across demand clearing and virtual-link load shifting. -/
theorem stDaCe_total_profit_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype D] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (piHat : N → T → ℝ) :
    (∑ t, ∑ j, stConsumerProfit M piHat j t x.d) +
      (∑ v, stVirtualLinkProfit links piHat v x.δ) =
    (∑ j, ∑ t, M.bidPriceD j t * x.d j t) - (∑ v, (links v).bidPrice * x.δ v) -
      (∑ n, ∑ t, piHat n t * withdrawnLoad M links x n t) := by
  rw [sum_nt_mul_withdrawnLoad M links piHat x]
  simp only [stConsumerProfit_def, stVirtualLinkProfit_def]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun t j => M.bidPriceD j t * x.d j t)]
  ring

/-- Concrete genuine-carrier counterexample showing the necessity of the computing-capacity
constant term: on a nonnegative market with positive computing capacity `\bar{d}^{\max} > 0` and
active upper computing-capacity multiplier `\omega^u > 0`, `stLagrangian` differs strictly from the
unadjusted negative sum of participant profits by `-\sum_{n,t} \omega^u_{n,t} \bar{d}^{\max}_{n,t}`.
-/
theorem exists_counterexample_omitted_compCap_lagrangian :
    ∃ (M : SpaceTimeMarket Unit Unit Unit Unit Empty)
      (x : STPrimalSol Unit Unit Unit Unit Empty Empty)
      (y : STDualSol Unit Unit),
      M.Nonneg ∧ IsSTPrimalFeasible M Empty.elim Empty.elim x ∧ IsSTDualFeasible y ∧
      stLagrangian M Empty.elim x y ≠
        - (∑ j, ∑ t, stConsumerProfit M y.piHat j t x.d)
        - (∑ v : Empty, stVirtualLinkProfit Empty.elim y.piHat v x.δ)
        - (∑ k : STDirEdge Empty, ∑ t,
            stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))
        - (∑ i, ∑ t, stSupplierProfit M y.π i t x.p) := by
  let M : SpaceTimeMarket Unit Unit Unit Unit Empty :=
    SpaceTimeMarket.ofTemporal (fun _ _ => 1) (fun _ _ => 10)
      (fun _ => 20) (fun _ => 10) (fun _ => 5)
  let x : STPrimalSol Unit Unit Unit Unit Empty Empty :=
    { d := fun _ _ => 5
      p := fun _ _ => 5
      f := fun k => Empty.elim k.1
      θ := fun _ _ => 0
      δ := Empty.elim }
  let y : STDualSol Unit Unit :=
    { π := fun _ _ => 1, ωu := fun _ _ => 19, ωl := fun _ _ => 0 }
  refine ⟨M, x, y, ?_, ?_, ?_, ?_⟩
  · rw [SpaceTimeMarket.nonneg_ofTemporal_iff]
    norm_num
  · rw [isSTPrimalFeasible_iff]
    simp [M, x, withdrawnLoad_def]
    norm_num
  · rw [isSTDualFeasible_iff]
    simp [y]
  · rw [stLagrangian_eq_neg_sum_profits]
    simp [M, y]

/-- Concrete witness refuting the omission of the `d_{j,t}` factor in the consumer revenue term
`\sum_{j,t} \alpha^d_{j,t} d_{j,t}` of the total data-center profit identity. -/
theorem exists_counterexample_omitted_d_daCe_profit :
    ∃ (M : SpaceTimeMarket Unit Unit Unit Unit Empty)
      (x : STPrimalSol Unit Unit Unit Unit Empty Empty) (piHat : Unit → Unit → ℝ),
      M.Nonneg ∧ IsSTPrimalFeasible M Empty.elim Empty.elim x ∧
      (∑ t, ∑ j, stConsumerProfit M piHat j t x.d) +
        (∑ v : Empty, stVirtualLinkProfit Empty.elim piHat v x.δ) ≠
      (∑ j, ∑ t, M.bidPriceD j t) -
        (∑ v : Empty, (Empty.elim v : VirtualLink Unit Unit).bidPrice * x.δ v) -
        (∑ n, ∑ t, piHat n t * withdrawnLoad M Empty.elim x n t) := by
  let M : SpaceTimeMarket Unit Unit Unit Unit Empty :=
    SpaceTimeMarket.ofTemporal (fun _ _ => 1) (fun _ _ => 10)
      (fun _ => 20) (fun _ => 10) (fun _ => 5)
  let x : STPrimalSol Unit Unit Unit Unit Empty Empty :=
    { d := fun _ _ => 5
      p := fun _ _ => 5
      f := fun k => Empty.elim k.1
      θ := fun _ _ => 0
      δ := Empty.elim }
  refine ⟨M, x, fun _ _ => 1, ?_, ?_, ?_⟩
  · rw [SpaceTimeMarket.nonneg_ofTemporal_iff]; norm_num
  · rw [isSTPrimalFeasible_iff]; simp [M, x, withdrawnLoad_def]; norm_num
  · simp [stConsumerProfit_def, withdrawnLoad_def, M, x]; norm_num

/-! ### 3. Closed-form dual function and weak LP duality -/

/-- Set of achievable period-`t` transmission profits over DC KVL and phase-angle constraints. -/
def stTransProfitSet {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T) : Set ℝ :=
  {val | ∃ (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
    (∀ l, f_t (l, true) - f_t (l, false) =
      M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) ∧
    (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
      θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) ∧
    (∀ k, 0 ≤ f_t k) ∧
    val = ∑ k, stDirEdgeProfit M π_t t k f_t}

lemma stTransProfitSet_def {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T) :
    stTransProfitSet M π_t t =
      {val | ∃ (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
        (∀ l, f_t (l, true) - f_t (l, false) =
          M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) ∧
        (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
          θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) ∧
        (∀ k, 0 ≤ f_t k) ∧
        val = ∑ k, stDirEdgeProfit M π_t t k f_t} := by rfl

/-- Maximum achievable period-`t` transmission network profit `\phi^{f*}_t(\pi)` under DC power
flow and phase-angle constraints. -/
noncomputable def stTransMaxProfit {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T) : ℝ :=
  sSup (stTransProfitSet M π_t t)

lemma stTransMaxProfit_def {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T) :
    stTransMaxProfit M π_t t = sSup (stTransProfitSet M π_t t) := by rfl

private lemma sum_dirEdge_eq {L : Type*} [Fintype L] (g : STDirEdge L → ℝ) :
    (∑ k : STDirEdge L, g k) = ∑ l : L, (g (l, true) + g (l, false)) := by
  rw [Fintype.sum_prod_type]
  simp

/-- The period-`t` transmission profit set is nonempty when `0 \le M.angleLimit l t` for all
`l`. -/
theorem nonempty_stTransProfitSet {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (hang : ∀ l, 0 ≤ M.angleLimit l t) :
    (stTransProfitSet M π_t t).Nonempty :=
  ⟨0, fun _ => 0, fun _ => 0, fun _ => by simp,
    fun l => ⟨by simpa using hang l, by simpa using hang l⟩,
    fun _ => le_rfl, by simp [stDirEdgeProfit_def]⟩

/-- The period-`t` transmission profit set is bounded above when `0 \le M.bidPriceF l t` for
all `l`. -/
theorem bddAbove_stTransProfitSet {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (hbpF : ∀ l, 0 ≤ M.bidPriceF l t) :
    BddAbove (stTransProfitSet M π_t t) := by
  refine ⟨∑ l, |(π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l| * M.angleLimit l t, ?_⟩
  rintro _ ⟨f_t, θ_t, hkvl, hang, hf, rfl⟩
  rw [sum_dirEdge_eq]
  refine Finset.sum_le_sum fun l _ => ?_
  have hline : stDirEdgeProfit M π_t t (l, true) f_t + stDirEdgeProfit M π_t t (l, false) f_t =
      (π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l)) -
      M.bidPriceF l t * (f_t (l, true) + f_t (l, false)) := by
    simp only [stDirEdgeProfit_def, stDirRec_true, stDirSnd_true, stDirRec_false, stDirSnd_false,
      stDirBidPrice_apply]
    have hkl := hkvl l
    calc
      (π_t (M.recv l) - π_t (M.snd l) - M.bidPriceF l t) * f_t (l, true) +
          (π_t (M.snd l) - π_t (M.recv l) - M.bidPriceF l t) * f_t (l, false)
        = (π_t (M.recv l) - π_t (M.snd l)) * (f_t (l, true) - f_t (l, false)) -
            M.bidPriceF l t * (f_t (l, true) + f_t (l, false)) := by ring
      _ = (π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l)) -
            M.bidPriceF l t * (f_t (l, true) + f_t (l, false)) := by rw [hkl]; ring
  have hcost : 0 ≤ M.bidPriceF l t * (f_t (l, true) + f_t (l, false)) :=
    mul_nonneg (hbpF l) (add_nonneg (hf (l, true)) (hf (l, false)))
  have habs : |θ_t (M.snd l) - θ_t (M.recv l)| ≤ M.angleLimit l t :=
    abs_le.mpr ⟨by linarith [(hang l).2], by linarith [(hang l).1]⟩
  have hmul : (π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l *
      (θ_t (M.snd l) - θ_t (M.recv l)) ≤
      |(π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l| * M.angleLimit l t := by
    calc
      (π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))
        ≤ |(π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l *
            (θ_t (M.snd l) - θ_t (M.recv l))| := le_abs_self _
      _ = |(π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l| *
            |θ_t (M.snd l) - θ_t (M.recv l)| := abs_mul _ _
      _ ≤ |(π_t (M.recv l) - π_t (M.snd l)) * M.susceptance l| * M.angleLimit l t :=
            mul_le_mul_of_nonneg_left habs (abs_nonneg _)
  linarith

/-- Any KVL- and angle-feasible period-`t` transmission flow achieves profit at most
`stTransMaxProfit M \pi_t t`. -/
theorem sum_stDirEdgeProfit_le_stTransMaxProfit {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (hbpF : ∀ l, 0 ≤ M.bidPriceF l t)
    {f_t : STDirEdge L → ℝ} {θ_t : N → ℝ}
    (hkvl : ∀ l, f_t (l, true) - f_t (l, false) =
      M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l)))
    (hang : ∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
      θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t)
    (hf : ∀ k, 0 ≤ f_t k) :
    (∑ k, stDirEdgeProfit M π_t t k f_t) ≤ stTransMaxProfit M π_t t := by
  rw [stTransMaxProfit_def]
  exact le_csSup (bddAbove_stTransProfitSet M π_t t hbpF) ⟨f_t, θ_t, hkvl, hang, hf, rfl⟩

/-- Period-`t` maximum transmission profit is nonnegative when `0 \le M.bidPriceF l t` and
`0 \le M.angleLimit l t`. -/
theorem stTransMaxProfit_nonneg {N T S D L : Type*} [Fintype L]
    (M : SpaceTimeMarket N T S D L) (π_t : N → ℝ) (t : T)
    (hbpF : ∀ l, 0 ≤ M.bidPriceF l t) (hang : ∀ l, 0 ≤ M.angleLimit l t) :
    0 ≤ stTransMaxProfit M π_t t := by
  have hle := sum_stDirEdgeProfit_le_stTransMaxProfit M π_t t hbpF
    (f_t := fun _ => 0) (θ_t := fun _ => 0)
    (fun _ => by simp) (fun l => ⟨by simpa using hang l, by simpa using hang l⟩)
    (fun _ => le_rfl)
  simpa [stDirEdgeProfit_def] using hle

/-- Closed-form Lagrangian dual objective function `\mathcal{D}(\pi, \omega)`. -/
noncomputable def stDualFun {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) : ℝ :=
  - (∑ t, (
      (∑ j, max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t)
      + (∑ i, max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t)
      + stTransMaxProfit M (fun n => y.π n t) t))
  - (∑ v, max (y.piHat (links v).snd.1 (links v).snd.2
        - y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v)
  - (∑ n, ∑ t, y.ωu n t * M.compCap n t)

lemma stDualFun_def {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) :
    stDualFun M links δbar y =
      - (∑ t, (
          (∑ j, max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t)
          + (∑ i, max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t)
          + stTransMaxProfit M (fun n => y.π n t) t))
      - (∑ v, max (y.piHat (links v).snd.1 (links v).snd.2
            - y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v)
      - (∑ n, ∑ t, y.ωu n t * M.compCap n t) := by rfl

/-- Dual optimality for the space-time market clearing dual problem. -/
def IsSTDualOptimal {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) : Prop :=
  IsSTDualFeasible y ∧
    ∀ y', IsSTDualFeasible y' → stDualFun M links δbar y' ≤ stDualFun M links δbar y

lemma isSTDualOptimal_def {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) :
    IsSTDualOptimal M links δbar y =
      (IsSTDualFeasible y ∧
        ∀ y', IsSTDualFeasible y' → stDualFun M links δbar y' ≤ stDualFun M links δbar y) := by
  rfl

@[simp, grind =]
lemma isSTDualOptimal_iff {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (y : STDualSol N T) :
    IsSTDualOptimal M links δbar y ↔
      IsSTDualFeasible y ∧
        ∀ y', IsSTDualFeasible y' → stDualFun M links δbar y' ≤ stDualFun M links δbar y := by
  rfl

private lemma mul_le_max_zero_mul {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    a * z ≤ max a 0 * u := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha hz0
  · rw [max_eq_left ha]
    exact mul_le_mul_of_nonneg_left hzu ha

/-- Difference between the partial Lagrangian and the closed-form dual function. -/
lemma stLagrangian_sub_stDualFun_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) (y : STDualSol N T) :
    stLagrangian M links x y - stDualFun M links δbar y =
      (∑ t, ∑ j, (max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
        stConsumerProfit M y.piHat j t x.d)) +
      (∑ t, ∑ i, (max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
        stSupplierProfit M y.π i t x.p)) +
      (∑ t, (stTransMaxProfit M (fun n => y.π n t) t -
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) +
      (∑ v, (max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
        stVirtualLinkProfit links y.piHat v x.δ)) := by
  rw [stLagrangian_eq_neg_sum_profits, stDualFun_def]
  rw [Finset.sum_comm (f := fun j t => stConsumerProfit M y.piHat j t x.d),
    Finset.sum_comm (f := fun k t =>
      stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)),
    Finset.sum_comm (f := fun i t => stSupplierProfit M y.π i t x.p)]
  simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

/-- Difference between the primal objective and the partial Lagrangian at any nodal-balanced
allocation `x`. -/
lemma stPrimalObj_sub_stLagrangian_eq {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    {x : STPrimalSol N T S D L V}
    (hbal : ∀ n t,
      (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v) =
      (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v))
    (y : STDualSol N T) :
    stPrimalObj M links x - stLagrangian M links x y =
      (∑ n, ∑ t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t)) +
      (∑ n, ∑ t, y.ωl n t * withdrawnLoad M links x n t) := by
  rw [stLagrangian_def]
  have hzero : ∀ t n,
      (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v) - (∑ k with stDirSnd M k = n, x.f k t) -
        (∑ j with M.consumerNode j = n, x.d j t) - (∑ v with (links v).recv = (n, t), x.δ v) = 0 :=
    fun t n => by linarith [hbal n t]
  simp_rw [hzero, mul_zero, Finset.sum_const_zero, sub_zero, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The closed-form dual function lower-bounds the partial Lagrangian on all inner-feasible
allocations `(d, p, \theta, \delta) \in \mathcal{C}`, `f \in \mathcal{F}`. -/
theorem stDualFun_le_stLagrangian {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTInnerFeasible M δbar x) (y : STDualSol N T) :
    stDualFun M links δbar y ≤ stLagrangian M links x y := by
  rw [isSTInnerFeasible_iff] at hx
  rcases hx with ⟨hkvl, hd, hp, hang, hδ, hf⟩
  rw [← sub_nonneg, stLagrangian_sub_stDualFun_eq]
  have hD : 0 ≤ ∑ t, ∑ j, (max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
      stConsumerProfit M y.piHat j t x.d) :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ =>
      sub_nonneg.mpr (by rw [stConsumerProfit_def]; exact mul_le_max_zero_mul (hd j t).1 (hd j t).2)
  have hS : 0 ≤ ∑ t, ∑ i, (max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
      stSupplierProfit M y.π i t x.p) :=
    Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ =>
      sub_nonneg.mpr (by rw [stSupplierProfit_def]; exact mul_le_max_zero_mul (hp i t).1 (hp i t).2)
  have hF : 0 ≤ ∑ t, (stTransMaxProfit M (fun n => y.π n t) t -
      ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)) :=
    Finset.sum_nonneg fun t _ => sub_nonneg.mpr
      (sum_stDirEdgeProfit_le_stTransMaxProfit M (fun n => y.π n t) t (fun l => hbpF l t)
        (f_t := fun k' => x.f k' t) (θ_t := fun n => x.θ n t)
        (fun l => hkvl l t) (fun l => hang l t) (fun k => hf k t))
  have hV : 0 ≤ ∑ v, (max (y.piHat (links v).snd.1 (links v).snd.2 -
      y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
      stVirtualLinkProfit links y.piHat v x.δ) :=
    Finset.sum_nonneg fun v _ => sub_nonneg.mpr
      (by rw [stVirtualLinkProfit_def]; exact mul_le_max_zero_mul (hδ v).1 (hδ v).2)
  linarith

/-- Greatest lower bound characterization of `stDualFun`: any uniform lower bound `\gamma` on
`stLagrangian M links x y` over all inner-feasible `x` satisfies `\gamma \le stDualFun`. -/
theorem le_stDualFun_of_forall_le_stLagrangian {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hcapD : ∀ j t, 0 ≤ M.capD j t) (hcapP : ∀ i t, 0 ≤ M.capP i t)
    (hang : ∀ l t, 0 ≤ M.angleLimit l t) (hδ : ∀ v, 0 ≤ δbar v)
    {y : STDualSol N T} {γ : ℝ}
    (hbound : ∀ x : STPrimalSol N T S D L V,
      IsSTInnerFeasible M δbar x → γ ≤ stLagrangian M links x y) :
    γ ≤ stDualFun M links δbar y := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let m : ℝ := (Fintype.card T : ℝ) + 1
  have hm_pos : 0 < m := by positivity
  have hεm : 0 < ε / m := div_pos hε hm_pos
  have hf_ex : ∀ t : T, ∃ (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
      (∀ l, f_t (l, true) - f_t (l, false) =
        M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) ∧
      (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
        θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) ∧
      (∀ k, 0 ≤ f_t k) ∧
      stTransMaxProfit M (fun n => y.π n t) t - ε / m <
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k f_t := fun t => by
    obtain ⟨val, ⟨f_t, θ_t, hkvl_t, hang_t, hf_t, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup (nonempty_stTransProfitSet M (fun n => y.π n t) t fun l => hang l t)
        (sub_lt_self (stTransMaxProfit M (fun n => y.π n t) t) hεm)
    exact ⟨f_t, θ_t, hkvl_t, hang_t, hf_t, hlt⟩
  let x : STPrimalSol N T S D L V :=
    { d := fun j t => if 0 ≤ M.bidPriceD j t - y.piHat (M.consumerNode j) t
        then M.capD j t else 0
      p := fun i t => if 0 ≤ y.π (M.supplierNode i) t - M.bidPriceP i t
        then M.capP i t else 0
      f := fun k t => (hf_ex t).choose k
      θ := fun n t => (hf_ex t).choose_spec.choose n
      δ := fun v => if 0 ≤ y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice
        then δbar v else 0 }
  have hx_inner : IsSTInnerFeasible M δbar x := by
    rw [isSTInnerFeasible_iff]
    exact ⟨fun l t => (hf_ex t).choose_spec.choose_spec.1 l,
      fun j t => by dsimp [x]; split_ifs <;> simp [hcapD j t],
      fun i t => by dsimp [x]; split_ifs <;> simp [hcapP i t],
      fun l t => (hf_ex t).choose_spec.choose_spec.2.1 l,
      fun v => by dsimp [x]; split_ifs <;> simp [hδ v],
      fun k t => (hf_ex t).choose_spec.choose_spec.2.2.1 k⟩
  have hγx := hbound x hx_inner
  have hgap : stLagrangian M links x y - stDualFun M links δbar y ≤ ε := by
    rw [stLagrangian_sub_stDualFun_eq]
    have hD0 : ∀ t j, max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
        stConsumerProfit M y.piHat j t x.d = 0 := fun t j => by
      dsimp [x]
      rw [stConsumerProfit_def]
      split_ifs with h
      · rw [max_eq_left h, sub_self]
      · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero, sub_self]
    have hS0 : ∀ t i, max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
        stSupplierProfit M y.π i t x.p = 0 := fun t i => by
      dsimp [x]
      rw [stSupplierProfit_def]
      split_ifs with h
      · rw [max_eq_left h, sub_self]
      · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero, sub_self]
    have hV0 : ∀ v, max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
        stVirtualLinkProfit links y.piHat v x.δ = 0 := fun v => by
      dsimp [x]
      rw [stVirtualLinkProfit_def]
      split_ifs with h
      · rw [max_eq_left h, sub_self]
      · rw [max_eq_right (le_of_not_ge h), zero_mul, mul_zero, sub_self]
    have hF_le : (∑ t, (stTransMaxProfit M (fun n => y.π n t) t -
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) ≤ ε := by
      have hterm : ∀ t : T, stTransMaxProfit M (fun n => y.π n t) t -
          ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t) ≤ ε / m :=
        fun t => le_of_lt (sub_lt_iff_lt_add'.mpr
          (sub_lt_iff_lt_add.mp (hf_ex t).choose_spec.choose_spec.2.2.2))
      calc
        (∑ t : T, (stTransMaxProfit M (fun n => y.π n t) t -
            ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)))
          ≤ ∑ _t : T, ε / m := Finset.sum_le_sum fun t _ => hterm t
        _ = ε * ((Fintype.card T : ℝ) / m) := by simp; ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one hm_pos).mpr (by simp [m])) hε.le
        _ = ε := mul_one ε
    simp_rw [hD0, hS0, hV0, Finset.sum_const_zero, zero_add, add_zero]
    exact hF_le
  linarith

/-- Equivalence of the closed-form dual function `stDualFun` with the Lagrangian infimum
`\inf_{x \in \mathcal{C}, f \in \mathcal{F}} L(x, y)` over inner-feasible allocations. -/
theorem stDualFun_eq_sInf_stLagrangian {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) (hδ : ∀ v, 0 ≤ δbar v) (y : STDualSol N T) :
    stDualFun M links δbar y =
      sInf ((fun x => stLagrangian M links x y) '' {x | IsSTInnerFeasible M δbar x}) := by
  have hM' := hM
  rw [SpaceTimeMarket.nonneg_iff] at hM'
  rcases hM' with ⟨_, hcapP, _, hcapD, _, hbpF, hang, _⟩
  have hne : ((fun x => stLagrangian M links x y) '' {x | IsSTInnerFeasible M δbar x}).Nonempty :=
    ⟨stLagrangian M links STPrimalSol.zero y, STPrimalSol.zero,
      (zero_isSTPrimalFeasible M links δbar hM hδ).to_isSTInnerFeasible, rfl⟩
  have hbdd : BddBelow
      ((fun x => stLagrangian M links x y) '' {x | IsSTInnerFeasible M δbar x}) := by
    refine ⟨stDualFun M links δbar y, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact stDualFun_le_stLagrangian M links δbar hbpF hx y
  apply le_antisymm
  · apply le_csInf hne
    rintro _ ⟨x, hx, rfl⟩
    exact stDualFun_le_stLagrangian M links δbar hbpF hx y
  · exact le_stDualFun_of_forall_le_stLagrangian M links δbar hcapD hcapP hang hδ
      fun x hx => csInf_le hbdd ⟨x, hx, rfl⟩

/-- **Weak LP duality** for the space-time market clearing problem: for any primal feasible `x`
and dual feasible `y`, `stDualFun M links \delta bar y \le stPrimalObj M links x`. -/
theorem stWeakDuality {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalFeasible M links δbar x)
    {y : STDualSol N T} (hy : IsSTDualFeasible y) :
    stDualFun M links δbar y ≤ stPrimalObj M links x := by
  have h1 := stDualFun_le_stLagrangian M links δbar hbpF hx.to_isSTInnerFeasible y
  rw [isSTPrimalFeasible_iff] at hx
  rw [isSTDualFeasible_iff] at hy
  have h2 : stLagrangian M links x y ≤ stPrimalObj M links x := by
    rw [← sub_nonneg, stPrimalObj_sub_stLagrangian_eq M links hx.1 y]
    refine add_nonneg (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun t _ => ?_)
      (Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun t _ => ?_)
    · exact mul_nonneg (hy.1 n t) (sub_nonneg.mpr (hx.2.2.1 n t).2)
    · exact mul_nonneg (hy.2 n t) (hx.2.2.1 n t).1
  exact h1.trans h2

end Papers.arxiv_2105_11416
