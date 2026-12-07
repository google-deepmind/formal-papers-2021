module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Kuen Cheung, Stefanos Leonardos,
   Georgios Piliouras, "Learning in Markets: Greed Leads to Chaos but Following the Price is
   Right", arXiv:2103.08529 (v2), https://arxiv.org/abs/2103.08529. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.Horseshoe.Basic
public import PaperLib.Optimization.FirstOrder.EntropicMirror
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import PaperLib.Optimization.GameTheory.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Models, Equilibria, and Learning Dynamics in Markets and Contests

Core definitions and foundational API for *Learning in Markets: Greed Leads to Chaos but Following
the Price is Right* (`arXiv:2103.08529v2`) by Yun Kuen Cheung, Stefanos Leonardos, and Georgios
Piliouras, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_08529.budgetSet`, `Papers.arxiv_2103_08529.IsFeasibleSpending`:
  per-firm and joint spending constraints $b_{ij} \ge 0$, $\sum_j b_{ij} \le K_i$.
- `Papers.arxiv_2103_08529.marketShare`, `Papers.arxiv_2103_08529.cournotProfit`,
  `Papers.arxiv_2103_08529.tcUtility`: market shares, multi-good Cournot profits under
  isoelastic demand, and Tullock contest expected utilities, together with their exact algebraic
  correspondence.
- `Papers.arxiv_2103_08529.IsMulApproxNashEquilibrium`: multiplicative $\delta$-Nash equilibrium
  of a Cournot competition or Tullock contest, bridged at $\delta = 0$ to
  `GameTheory.IsNashEquilibriumOn`.
- `Papers.arxiv_2103_08529.fmUtility`, `Papers.arxiv_2103_08529.IsMarketEquilibriumPair`,
  `Papers.arxiv_2103_08529.IsMarketEquilibrium`,
  `Papers.arxiv_2103_08529.IsMarketEquilibriumSpending`,
  `Papers.arxiv_2103_08529.marketEquilibriumSpendings`: quasi-linear Fisher market utilities and
  market equilibrium prices and spendings.
- `Papers.arxiv_2103_08529.dualPriceObj`, `Papers.arxiv_2103_08529.transformedDualObj`,
  `Papers.arxiv_2103_08529.transformedDualLagrangian`,
  `Papers.arxiv_2103_08529.shmyrevMaxObj`, `Papers.arxiv_2103_08529.shmyrevObj`: convex
  programs `(D)`, `(TD)`, and the Shmyrev spending program `(SH)`.
- `Papers.arxiv_2103_08529.vecKLDivergence`, `Papers.arxiv_2103_08529.IsBregmanConvexOn`,
  `Papers.arxiv_2103_08529.prQlinStep`, `Papers.arxiv_2103_08529.prQlinIter`: unnormalized
  Kullback-Leibler divergence, $L$-Bregman convexity, and the `PR-QLIN` proportional response
  learning protocol.
- `Papers.arxiv_2103_08529.gaMultiStep`, `Papers.arxiv_2103_08529.gaSymmStep`,
  `Papers.arxiv_2103_08529.gaTwoStep`, `Papers.arxiv_2103_08529.invInterval`,
  `Papers.arxiv_2103_08529.IsPaperLiYorkeChaoticOn`: gradient ascent dynamics, invariant
  interval bounds, and Li-Yorke chaos on compact invariant sets.
- `Papers.arxiv_2103_08529.brStep`, `Papers.arxiv_2103_08529.brUnitStep`,
  `Papers.arxiv_2103_08529.brEquilibrium`, `Papers.arxiv_2103_08529.brCriticalRatio`,
  `Papers.arxiv_2103_08529.brJacobianMatrix`: two-firm best response dynamics, equilibrium, and
  linearization data.

## Source correspondence

- `model.tex:12-38` — Multi-good Cournot competition, Tullock contest, and $\delta$-Nash
  equilibrium definition.
- `model.tex:40-55` — Quasi-linear Fisher market and market equilibrium definition.
- `results.tex:26-50` (`alg:pr_qlin`) — `PR-QLIN` learning protocol.
- `results.tex:52-72` (`eq:grad_ascent`, `def:liyorke`) — Symmetric gradient ascent dynamics and
  Li-Yorke chaos definition.
- `proportionalresponse.tex:43-66` — Shmyrev objective, unnormalized KL divergence, and
  $L$-Bregman convexity definition.
- `appendix_equilibria.tex:64-96` (`eq:D`, `eq:TD`, `eq:shmyrev-quasilinear`) — Dual, transformed
  dual, Lagrangian, and Shmyrev programs.
- `appendix_liyorke.tex:3-10,104-125` (`lem:invariant`, `eq:br_dynamics`) — Invariant interval
  endpoints and two-firm best response dynamics.

## Formalization notes

None in this foundational definitions module; see `Equilibria.lean`, `LiYorkeChaos.lean`, and
`README.md` (`## Formalization Notes`) for statement discrepancies in downstream results.
-/

public section

namespace Papers.arxiv_2103_08529

open Set Filter Topology BigOperators

/-! ### Multi-Good Cournot Competition and Tullock Contests -/

/-- Feasible spending portfolio set for firm $i$ with capital budget $K_i$:
nonnegative spendings $b_{ij} \ge 0$ across goods $j$ summing to at most $K_i$. -/
def budgetSet {N M : Type*} [Fintype M] (K : N → ℝ) (i : N) : Set (M → ℝ) :=
  {b_i : M → ℝ | (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j ≤ K i}

theorem budgetSet_def {N M : Type*} [Fintype M] (K : N → ℝ) (i : N) :
    budgetSet K i = {b_i : M → ℝ | (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j ≤ K i} := by rfl

@[simp, grind =]
theorem mem_budgetSet_iff {N M : Type*} [Fintype M] {K : N → ℝ} {i : N} {b_i : M → ℝ} :
    b_i ∈ budgetSet K i ↔ (∀ j, 0 ≤ b_i j) ∧ ∑ j, b_i j ≤ K i := by rfl

/-- Joint feasibility of a spending profile $b = (b_i)_{i \in N}$ under budgets $K$. -/
def IsFeasibleSpending {N M : Type*} [Fintype M] (K : N → ℝ) (b : N → M → ℝ) : Prop :=
  ∀ i, b i ∈ budgetSet K i

theorem isFeasibleSpending_def {N M : Type*} [Fintype M] (K : N → ℝ) (b : N → M → ℝ) :
    IsFeasibleSpending K b = ∀ i, b i ∈ budgetSet K i := by rfl

@[grind =]
theorem isFeasibleSpending_iff {N M : Type*} [Fintype M] {K : N → ℝ} {b : N → M → ℝ} :
    IsFeasibleSpending K b ↔ ∀ i, b i ∈ budgetSet K i := by rfl

/-- Aggregate spending $\sum_{i \in N} b_{ij}$ on good $j$. -/
def totalGoodSpending {N M : Type*} [Fintype N] (b : N → M → ℝ) (j : M) : ℝ :=
  ∑ i, b i j

theorem totalGoodSpending_def {N M : Type*} [Fintype N] (b : N → M → ℝ) :
    totalGoodSpending b = fun j ↦ ∑ i, b i j := by rfl

@[simp, grind =]
theorem totalGoodSpending_apply {N M : Type*} [Fintype N] (b : N → M → ℝ) (j : M) :
    totalGoodSpending b j = ∑ i, b i j := by rfl

/-- Aggregate spending $\sum_{k \neq i} b_{kj}$ on good $j$ by all firms other than $i$. -/
def otherGoodSpending {N M : Type*} [Fintype N] [DecidableEq N] (b : N → M → ℝ) (i : N)
    (j : M) : ℝ :=
  ∑ k ∈ Finset.univ.erase i, b k j

theorem otherGoodSpending_def {N M : Type*} [Fintype N] [DecidableEq N] (b : N → M → ℝ) (i : N) :
    otherGoodSpending b i = fun j ↦ ∑ k ∈ Finset.univ.erase i, b k j := by rfl

@[simp, grind =]
theorem otherGoodSpending_apply {N M : Type*} [Fintype N] [DecidableEq N] (b : N → M → ℝ) (i : N)
    (j : M) :
    otherGoodSpending b i j = ∑ k ∈ Finset.univ.erase i, b k j := by rfl

/-- Market share (or Tullock contest winning probability) $y_{ij} = b_{ij} / \sum_k b_{kj}$ of
firm $i$ on good $j$. -/
noncomputable def marketShare {N M : Type*} [Fintype N] (b : N → M → ℝ) (i : N) (j : M) : ℝ :=
  b i j / totalGoodSpending b j

theorem marketShare_def {N M : Type*} [Fintype N] (b : N → M → ℝ) :
    marketShare b = fun i j ↦ b i j / totalGoodSpending b j := by rfl

@[simp, grind =]
theorem marketShare_apply {N M : Type*} [Fintype N] (b : N → M → ℝ) (i : N) (j : M) :
    marketShare b i j = b i j / totalGoodSpending b j := by rfl

/-- Quantity $b_{ij} / \alpha_j$ of good $j$ produced by firm $i$ under marginal cost $\alpha_j$. -/
noncomputable def cournotQuantity {N M : Type*} (α : M → ℝ) (b : N → M → ℝ) (i : N) (j : M) : ℝ :=
  b i j / α j

theorem cournotQuantity_def {N M : Type*} (α : M → ℝ) (b : N → M → ℝ) :
    cournotQuantity α b = fun i j ↦ b i j / α j := by rfl

@[simp, grind =]
theorem cournotQuantity_apply {N M : Type*} (α : M → ℝ) (b : N → M → ℝ) (i : N) (j : M) :
    cournotQuantity α b i j = b i j / α j := by rfl

/-- Isoelastic Cournot price $P_j(b) = v_j / \sum_i (b_{ij} / \alpha_j)$ for good $j$. -/
noncomputable def cournotPrice {N M : Type*} [Fintype N] (v α : M → ℝ) (b : N → M → ℝ) (j : M) :
    ℝ :=
  v j / ∑ i, cournotQuantity α b i j

theorem cournotPrice_def {N M : Type*} [Fintype N] (v α : M → ℝ) (b : N → M → ℝ) :
    cournotPrice v α b = fun j ↦ v j / ∑ i, cournotQuantity α b i j := by rfl

@[simp, grind =]
theorem cournotPrice_apply {N M : Type*} [Fintype N] (v α : M → ℝ) (b : N → M → ℝ) (j : M) :
    cournotPrice v α b j = v j / ∑ i, cournotQuantity α b i j := by rfl

/-- Profit $\sum_j P_j(b) (b_{ij} / \alpha_j) - \sum_j b_{ij}$ of firm $i$ in multi-good Cournot
competition with isoelastic demand revenues $v_j$ and marginal costs $\alpha_j$. -/
noncomputable def cournotProfit {N M : Type*} [Fintype N] [Fintype M] (v α : M → ℝ)
    (b : N → M → ℝ) (i : N) : ℝ :=
  ∑ j, cournotPrice v α b j * cournotQuantity α b i j - ∑ j, b i j

theorem cournotProfit_def {N M : Type*} [Fintype N] [Fintype M] (v α : M → ℝ) (b : N → M → ℝ)
    (i : N) :
    cournotProfit v α b i =
      ∑ j, cournotPrice v α b j * cournotQuantity α b i j - ∑ j, b i j := by rfl

/-- Expected profit $u_i(b) = \sum_j v_{ij} y_{ij} - \sum_j b_{ij}$ of firm $i$ in simultaneous
Tullock contests with firm-specific valuations $v_{ij}$. -/
noncomputable def tcUtility {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ) (i : N)
    (b : N → M → ℝ) : ℝ :=
  ∑ j, v i j * marketShare b i j - ∑ j, b i j

theorem tcUtility_def {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ) :
    tcUtility v = fun i b ↦ ∑ j, v i j * marketShare b i j - ∑ j, b i j := by rfl

@[simp, grind =]
theorem tcUtility_apply {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ) (i : N)
    (b : N → M → ℝ) :
    tcUtility v i b = ∑ j, v i j * marketShare b i j - ∑ j, b i j := by rfl

/-- Exact mathematical correspondence between multi-good Cournot profit under positive marginal
costs $\alpha_j > 0$ and Tullock contest expected utility with common valuations $v_{ij} = v_j$. -/
theorem cournotProfit_eq_tcUtility {N M : Type*} [Fintype N] [Fintype M] {v α : M → ℝ}
    (hα : ∀ j, 0 < α j) (b : N → M → ℝ) (i : N) :
    cournotProfit v α b i = tcUtility (fun _ j ↦ v j) i b := by
  rw [cournotProfit_def, tcUtility_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hαj : α j ≠ 0 := (hα j).ne'
  simp only [cournotPrice_apply, cournotQuantity_apply, marketShare_apply, totalGoodSpending_apply]
  rw [← Finset.sum_div]
  by_cases hsum : (∑ k, b k j) = 0
  · simp [hsum]
  · field_simp [hαj, hsum]

/-- Multiplicative $\delta$-Nash equilibrium ($\delta$-NE) of a Cournot competition or Tullock
contest: $b^*$ is feasible and no firm $i$ can unilaterally obtain utility strictly exceeding
$(1 + \delta) u_i(b^*)$ within its budget set. -/
def IsMulApproxNashEquilibrium {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (K : N → ℝ) (v : N → M → ℝ) (δ : ℝ) (b : N → M → ℝ) : Prop :=
  IsFeasibleSpending K b ∧
    ∀ i, ∀ b_i ∈ budgetSet K i,
      tcUtility v i (Function.update b i b_i) ≤ (1 + δ) * tcUtility v i b

theorem isMulApproxNashEquilibrium_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (K : N → ℝ) (v : N → M → ℝ) (δ : ℝ) (b : N → M → ℝ) :
    IsMulApproxNashEquilibrium K v δ b =
      (IsFeasibleSpending K b ∧
        ∀ i, ∀ b_i ∈ budgetSet K i,
          tcUtility v i (Function.update b i b_i) ≤ (1 + δ) * tcUtility v i b) := by rfl

@[grind =]
theorem isMulApproxNashEquilibrium_iff {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {δ : ℝ} {b : N → M → ℝ} :
    IsMulApproxNashEquilibrium K v δ b ↔
      IsFeasibleSpending K b ∧
        ∀ i, ∀ b_i ∈ budgetSet K i,
          tcUtility v i (Function.update b i b_i) ≤ (1 + δ) * tcUtility v i b := by rfl

/-- At $\delta = 0$, a multiplicative $\delta$-Nash equilibrium coincides with the canonical
constrained pure Nash equilibrium `GameTheory.IsNashEquilibriumOn`. -/
@[simp]
theorem isMulApproxNashEquilibrium_zero_iff {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {b : N → M → ℝ} :
    IsMulApproxNashEquilibrium K v 0 b ↔
      GameTheory.IsNashEquilibriumOn (budgetSet K) (tcUtility v) b := by
  simp [isMulApproxNashEquilibrium_iff, GameTheory.isNashEquilibriumOn_iff, isFeasibleSpending_iff]

/-! ### Quasi-Linear Fisher Markets and Market Equilibria -/

/-- Quasi-linear Fisher market utility $u_i(b_i \mid p) = \sum_j v_{ij} (b_{ij} / p_j) -
\sum_j b_{ij}$ of firm $i$ at price vector $p$. -/
noncomputable def fmUtility {N M : Type*} [Fintype M] (v : N → M → ℝ) (p : M → ℝ) (i : N)
    (b_i : M → ℝ) : ℝ :=
  ∑ j, v i j * (b_i j / p j) - ∑ j, b_i j

theorem fmUtility_def {N M : Type*} [Fintype M] (v : N → M → ℝ) (p : M → ℝ) :
    fmUtility v p = fun i b_i ↦ ∑ j, v i j * (b_i j / p j) - ∑ j, b_i j := by rfl

@[simp, grind =]
theorem fmUtility_apply {N M : Type*} [Fintype M] (v : N → M → ℝ) (p : M → ℝ) (i : N)
    (b_i : M → ℝ) :
    fmUtility v p i b_i = ∑ j, v i j * (b_i j / p j) - ∑ j, b_i j := by rfl

/-- Optimal budget allocation predicate for firm $i$ at price vector $p$: $b_i$ is feasible under
budget $K_i$ and maximizes `fmUtility v p i` over `budgetSet K i`. -/
def IsOptimalBudgetAllocation {N M : Type*} [Fintype M] (K : N → ℝ) (v : N → M → ℝ) (p : M → ℝ)
    (i : N) (b_i : M → ℝ) : Prop :=
  b_i ∈ budgetSet K i ∧ ∀ b' ∈ budgetSet K i, fmUtility v p i b' ≤ fmUtility v p i b_i

theorem isOptimalBudgetAllocation_def {N M : Type*} [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (p : M → ℝ) (i : N) (b_i : M → ℝ) :
    IsOptimalBudgetAllocation K v p i b_i =
      (b_i ∈ budgetSet K i ∧
        ∀ b' ∈ budgetSet K i, fmUtility v p i b' ≤ fmUtility v p i b_i) := by rfl

@[grind =]
theorem isOptimalBudgetAllocation_iff {N M : Type*} [Fintype M] {K : N → ℝ} {v : N → M → ℝ}
    {p : M → ℝ} {i : N} {b_i : M → ℝ} :
    IsOptimalBudgetAllocation K v p i b_i ↔
      b_i ∈ budgetSet K i ∧
        ∀ b' ∈ budgetSet K i, fmUtility v p i b' ≤ fmUtility v p i b_i := by rfl

/-- Production bundle $x_{ij} = b_{ij} / p_j$ allocated to firm $i$ at price vector $p$. -/
noncomputable def productionBundle {M : Type*} (p : M → ℝ) (b_i : M → ℝ) (j : M) : ℝ :=
  b_i j / p j

theorem productionBundle_def {M : Type*} (p : M → ℝ) (b_i : M → ℝ) :
    productionBundle p b_i = fun j ↦ b_i j / p j := by rfl

@[simp, grind =]
theorem productionBundle_apply {M : Type*} (p : M → ℝ) (b_i : M → ℝ) (j : M) :
    productionBundle p b_i j = b_i j / p j := by rfl

/-- Joint market equilibrium pair $(p^\#, b^\#)$ of a quasi-linear Fisher market: prices $p^\#_j$
are positive, each $b^\#_i$ is an optimal budget allocation at $p^\#$, and market clearing
$\sum_i b^\#_{ij} = p^\#_j$ holds for every good $j$. -/
def IsMarketEquilibriumPair {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (p : M → ℝ) (b : N → M → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ (∀ i, IsOptimalBudgetAllocation K v p i (b i)) ∧
    ∀ j, totalGoodSpending b j = p j

theorem isMarketEquilibriumPair_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) (p : M → ℝ) (b : N → M → ℝ) :
    IsMarketEquilibriumPair K v p b =
      ((∀ j, 0 < p j) ∧ (∀ i, IsOptimalBudgetAllocation K v p i (b i)) ∧
        ∀ j, totalGoodSpending b j = p j) := by rfl

@[grind =]
theorem isMarketEquilibriumPair_iff {N M : Type*} [Fintype N] [Fintype M] {K : N → ℝ}
    {v : N → M → ℝ} {p : M → ℝ} {b : N → M → ℝ} :
    IsMarketEquilibriumPair K v p b ↔
      (∀ j, 0 < p j) ∧ (∀ i, IsOptimalBudgetAllocation K v p i (b i)) ∧
        ∀ j, totalGoodSpending b j = p j := by rfl

/-- A price vector $p^\#$ is a market equilibrium (ME) of the quasi-linear Fisher market if there
exists an optimal spending profile $b^\#$ clearing every good. -/
def IsMarketEquilibrium {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (p : M → ℝ) : Prop :=
  ∃ b, IsMarketEquilibriumPair K v p b

theorem isMarketEquilibrium_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (p : M → ℝ) :
    IsMarketEquilibrium K v p = ∃ b, IsMarketEquilibriumPair K v p b := by rfl

@[grind =]
theorem isMarketEquilibrium_iff {N M : Type*} [Fintype N] [Fintype M] {K : N → ℝ} {v : N → M → ℝ}
    {p : M → ℝ} :
    IsMarketEquilibrium K v p ↔ ∃ b, IsMarketEquilibriumPair K v p b := by rfl

/-- A spending profile $b^\#$ is a market equilibrium spending if it forms a market equilibrium
pair with its induced price vector. -/
def IsMarketEquilibriumSpending {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) : Prop :=
  ∃ p, IsMarketEquilibriumPair K v p b

theorem isMarketEquilibriumSpending_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) (b : N → M → ℝ) :
    IsMarketEquilibriumSpending K v b = ∃ p, IsMarketEquilibriumPair K v p b := by rfl

@[grind =]
theorem isMarketEquilibriumSpending_iff {N M : Type*} [Fintype N] [Fintype M] {K : N → ℝ}
    {v : N → M → ℝ} {b : N → M → ℝ} :
    IsMarketEquilibriumSpending K v b ↔ ∃ p, IsMarketEquilibriumPair K v p b := by rfl

/-- Set of all market equilibrium spending vectors of the quasi-linear Fisher market. -/
def marketEquilibriumSpendings {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) : Set (N → M → ℝ) :=
  {b | IsMarketEquilibriumSpending K v b}

theorem marketEquilibriumSpendings_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) :
    marketEquilibriumSpendings K v = {b | IsMarketEquilibriumSpending K v b} := by rfl

@[simp, grind =]
theorem mem_marketEquilibriumSpendings_iff {N M : Type*} [Fintype N] [Fintype M] {K : N → ℝ}
    {v : N → M → ℝ} {b : N → M → ℝ} :
    b ∈ marketEquilibriumSpendings K v ↔ IsMarketEquilibriumSpending K v b := by rfl

/-- Under positive prices $p_j > 0$, spending market clearing $\sum_i b_{ij} = p_j$ is equivalent
to unit-supply bundle clearing $\sum_i b_{ij} / p_j = 1$. -/
theorem totalGoodSpending_eq_iff_sum_productionBundle_eq_one {N M : Type*} [Fintype N]
    {p : M → ℝ} {b : N → M → ℝ} {j : M} (hp : 0 < p j) :
    totalGoodSpending b j = p j ↔ ∑ i, productionBundle p (b i) j = 1 := by
  simp only [totalGoodSpending_apply, productionBundle_apply, ← Finset.sum_div]
  exact ⟨fun h ↦ by rw [h, div_self hp.ne'], fun h ↦ (div_eq_one_iff_eq hp.ne').mp h⟩

/-- At any market equilibrium pair $(p, b)$, every firm's production bundle $b_{ij} / p_j$ equals
its Tullock contest winning probability $y_{ij}$, and its Fisher market utility equals its Tullock
contest utility. -/
theorem tcUtility_eq_fmUtility_of_isMarketEquilibriumPair {N M : Type*} [Fintype N] [Fintype M]
    {K : N → ℝ} {v : N → M → ℝ} {p : M → ℝ} {b : N → M → ℝ}
    (hme : IsMarketEquilibriumPair K v p b) (i : N) :
    tcUtility v i b = fmUtility v p i (b i) := by
  rw [isMarketEquilibriumPair_iff] at hme
  simp only [tcUtility_apply, fmUtility_apply, marketShare_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hme.2.2 j]

/-- Bang-per-buck ratio $\beta_i(p) = \max_{j \in M} (v_{ij} / p_j)$ for firm $i$ at price vector
$p$ on a nonempty set of goods. -/
noncomputable def bangPerBuck {N M : Type*} [Fintype M] [Nonempty M] (v : N → M → ℝ) (p : M → ℝ)
    (i : N) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v i j / p j)

theorem bangPerBuck_def {N M : Type*} [Fintype M] [Nonempty M] (v : N → M → ℝ) (p : M → ℝ)
    (i : N) :
    bangPerBuck v p i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ v i j / p j) := by rfl

/-! ### Convex Programs `(D)`, `(TD)`, and `(SH)` -/

/-- Objective $\sum_j p_j - \sum_i K_i \ln \beta_i$ of the price-based Fisher market program `(D)`.
-/
noncomputable def dualPriceObj {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (p : M → ℝ)
    (β : N → ℝ) : ℝ :=
  (∑ j, p j) - ∑ i, K i * Real.log (β i)

theorem dualPriceObj_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (p : M → ℝ)
    (β : N → ℝ) :
    dualPriceObj K p β = (∑ j, p j) - ∑ i, K i * Real.log (β i) := by rfl

/-- Feasibility predicate for the price-based Fisher market program `(D)`: $p_j > 0$, $\beta_i > 0$,
$v_{ij} \beta_i \le p_j$, and $\beta_i \le 1$. -/
def IsDualPriceFeasible {N M : Type*} (v : N → M → ℝ) (p : M → ℝ) (β : N → ℝ) : Prop :=
  (∀ j, 0 < p j) ∧ (∀ i, 0 < β i) ∧ (∀ i j, v i j * β i ≤ p j) ∧ ∀ i, β i ≤ 1

theorem isDualPriceFeasible_def {N M : Type*} (v : N → M → ℝ) (p : M → ℝ) (β : N → ℝ) :
    IsDualPriceFeasible v p β =
      ((∀ j, 0 < p j) ∧ (∀ i, 0 < β i) ∧ (∀ i j, v i j * β i ≤ p j) ∧ ∀ i, β i ≤ 1) := by rfl

/-- Objective $\sum_j \exp(q_j) + \sum_i K_i \gamma_i$ of the log-transformed dual program `(TD)`.
-/
noncomputable def transformedDualObj {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (q : M → ℝ) (γ : N → ℝ) : ℝ :=
  (∑ j, Real.exp (q j)) + ∑ i, K i * γ i

theorem transformedDualObj_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (q : M → ℝ)
    (γ : N → ℝ) :
    transformedDualObj K q γ = (∑ j, Real.exp (q j)) + ∑ i, K i * γ i := by rfl

/-- Feasibility predicate for the log-transformed dual program `(TD)`:
$q_j + \gamma_i \ge \ln v_{ij}$ for all $i, j$ and $\gamma_i \ge 0$ for all $i$. -/
def IsTransformedDualFeasible {N M : Type*} (v : N → M → ℝ) (q : M → ℝ) (γ : N → ℝ) : Prop :=
  (∀ i j, Real.log (v i j) ≤ q j + γ i) ∧ ∀ i, 0 ≤ γ i

theorem isTransformedDualFeasible_def {N M : Type*} (v : N → M → ℝ) (q : M → ℝ) (γ : N → ℝ) :
    IsTransformedDualFeasible v q γ =
      ((∀ i j, Real.log (v i j) ≤ q j + γ i) ∧ ∀ i, 0 ≤ γ i) := by rfl

/-- Lagrangian $\mathcal{L}((q, \gamma), (b, w))$ of the transformed dual program `(TD)` with dual
variables $b_{ij} \ge 0$ and $w_i \ge 0$. -/
noncomputable def transformedDualLagrangian {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) (q : M → ℝ) (γ : N → ℝ) (b : N → M → ℝ) (w : N → ℝ) : ℝ :=
  (∑ j, Real.exp (q j)) + (∑ i, K i * γ i) +
    (∑ i, ∑ j, b i j * (Real.log (v i j) - γ i - q j)) + ∑ i, w i * (-γ i)

theorem transformedDualLagrangian_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) (q : M → ℝ) (γ : N → ℝ) (b : N → M → ℝ) (w : N → ℝ) :
    transformedDualLagrangian K v q γ b w =
      (∑ j, Real.exp (q j)) + (∑ i, K i * γ i) +
        (∑ i, ∑ j, b i j * (Real.log (v i j) - γ i - q j)) + ∑ i, w i * (-γ i) := by rfl

/-- Unspent budget $w_i(b) = K_i - \sum_j b_{ij}$ of firm $i$ in the Shmyrev program `(SH)`. -/
def shmyrevUnspent {N M : Type*} [Fintype M] (K : N → ℝ) (b : N → M → ℝ) (i : N) : ℝ :=
  K i - ∑ j, b i j

theorem shmyrevUnspent_def {N M : Type*} [Fintype M] (K : N → ℝ) (b : N → M → ℝ) :
    shmyrevUnspent K b = fun i ↦ K i - ∑ j, b i j := by rfl

@[simp, grind =]
theorem shmyrevUnspent_apply {N M : Type*} [Fintype M] (K : N → ℝ) (b : N → M → ℝ) (i : N) :
    shmyrevUnspent K b i = K i - ∑ j, b i j := by rfl

/-- Maximization objective $\phi(b, w) = \sum_{i,j} b_{ij} \ln v_{ij} - \sum_j p_j \ln p_j -
\sum_i w_i$ of the Shmyrev dual program `(SH)` with $p_j = \sum_i b_{ij}$. -/
noncomputable def shmyrevMaxObj {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ)
    (b : N → M → ℝ) (w : N → ℝ) : ℝ :=
  (∑ i, ∑ j, b i j * Real.log (v i j)) -
    (∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j)) - ∑ i, w i

theorem shmyrevMaxObj_def {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ)
    (b : N → M → ℝ) (w : N → ℝ) :
    shmyrevMaxObj v b w =
      (∑ i, ∑ j, b i j * Real.log (v i j)) -
        (∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j)) - ∑ i, w i := by rfl

/-- Reduced minimization objective $F(b) = -\sum_{i,j} b_{ij} \ln v_{ij} + \sum_i (K_i -
\sum_j b_{ij}) + \sum_j p_j(b) \ln p_j(b)$ of the Shmyrev convex program `(SH)` in spending
variables $b$ alone. -/
noncomputable def shmyrevObj {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) : ℝ :=
  -(∑ i, ∑ j, b i j * Real.log (v i j)) + (∑ i, shmyrevUnspent K b i) +
    ∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j)

theorem shmyrevObj_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) :
    shmyrevObj K v b =
      -(∑ i, ∑ j, b i j * Real.log (v i j)) + (∑ i, shmyrevUnspent K b i) +
        ∑ j, totalGoodSpending b j * Real.log (totalGoodSpending b j) := by rfl

@[simp]
theorem shmyrevObj_eq_neg_shmyrevMaxObj {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ)
    (v : N → M → ℝ) (b : N → M → ℝ) :
    shmyrevObj K v b = -shmyrevMaxObj v b (shmyrevUnspent K b) := by
  rw [shmyrevObj_def, shmyrevMaxObj_def]
  ring

/-! ### KL Divergence, Bregman Convexity, and the `PR-QLIN` Protocol -/

/-- Unnormalized Kullback-Leibler divergence
$\mathrm{KL}(z' \| z) = \sum_{j \in \iota} (z'_j \ln(z'_j / z_j) + z_j - z'_j)$ on finite
coordinate vectors, expressed via `Optimization.klDivergenceScalar`. -/
noncomputable def vecKLDivergence {ι : Type*} [Fintype ι] (z' z : ι → ℝ) : ℝ :=
  ∑ j, Optimization.klDivergenceScalar (z' j) (z j)

theorem vecKLDivergence_def {ι : Type*} [Fintype ι] (z' z : ι → ℝ) :
    vecKLDivergence z' z = ∑ j, Optimization.klDivergenceScalar (z' j) (z j) := by rfl

/-- $L$-Bregman convexity of $F : E \to \mathbb{R}$ on $(C, U)$ with respect to a regularizer
$h : E \to \mathbb{R}$: for all $z' \in C$ and $z \in U$,
$F(z) + Df(z)(z' - z) \le F(z') \le F(z) + Df(z)(z' - z) + L \cdot d_h(z', z)$. -/
def IsBregmanConvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C U : Set E) (L : ℝ) (h F : E → ℝ) : Prop :=
  ∀ z' ∈ C, ∀ z ∈ U,
    F z + fderiv ℝ F z (z' - z) ≤ F z' ∧
      F z' ≤ F z + fderiv ℝ F z (z' - z) + L * bregmanDivergence h z' z

theorem isBregmanConvexOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C U : Set E) (L : ℝ) (h F : E → ℝ) :
    IsBregmanConvexOn C U L h F =
      (∀ z' ∈ C, ∀ z ∈ U,
        F z + fderiv ℝ F z (z' - z) ≤ F z' ∧
          F z' ≤ F z + fderiv ℝ F z (z' - z) + L * bregmanDivergence h z' z) := by rfl

/-- Attained gross utility $S_i(b) = \sum_j v_{ij} y_{ij}$ of firm $i$ before subtracting
investment cost. -/
noncomputable def prGrossUtility {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ)
    (b : N → M → ℝ) (i : N) : ℝ :=
  ∑ j, v i j * marketShare b i j

theorem prGrossUtility_def {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ)
    (b : N → M → ℝ) :
    prGrossUtility v b = fun i ↦ ∑ j, v i j * marketShare b i j := by rfl

@[simp, grind =]
theorem prGrossUtility_apply {N M : Type*} [Fintype N] [Fintype M] (v : N → M → ℝ)
    (b : N → M → ℝ) (i : N) :
    prGrossUtility v b i = ∑ j, v i j * marketShare b i j := by rfl

/-- Single-round update of the `PR-QLIN` proportional response learning protocol: if
$S_i(b) > K_i$, firm $i$ invests $(v_{ij} y_{ij} / S_i(b)) K_i$ on good $j$; otherwise it invests
$v_{ij} y_{ij}$. -/
noncomputable def prQlinStep {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) : N → M → ℝ :=
  fun i j ↦
    if K i < prGrossUtility v b i then
      (v i j * marketShare b i j / prGrossUtility v b i) * K i
    else
      v i j * marketShare b i j

theorem prQlinStep_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) :
    prQlinStep K v b = fun i j ↦
      if K i < prGrossUtility v b i then
        (v i j * marketShare b i j / prGrossUtility v b i) * K i
      else
        v i j * marketShare b i j := by rfl

@[simp, grind =]
theorem prQlinStep_apply {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b : N → M → ℝ) (i : N) (j : M) :
    prQlinStep K v b i j =
      if K i < prGrossUtility v b i then
        (v i j * marketShare b i j / prGrossUtility v b i) * K i
      else
        v i j * marketShare b i j := by rfl

/-- Trajectory $b^t = (\mathrm{prQlinStep}\; K\; v)^t(b^\circ)$ of the `PR-QLIN` protocol from
starting spending profile $b^\circ$. -/
noncomputable def prQlinIter {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b₀ : N → M → ℝ) (t : ℕ) : N → M → ℝ :=
  (prQlinStep K v)^[t] b₀

theorem prQlinIter_def {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b₀ : N → M → ℝ) (t : ℕ) :
    prQlinIter K v b₀ t = (prQlinStep K v)^[t] b₀ := by rfl

@[simp]
theorem prQlinIter_zero {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b₀ : N → M → ℝ) :
    prQlinIter K v b₀ 0 = b₀ := by rfl

@[simp]
theorem prQlinIter_succ {N M : Type*} [Fintype N] [Fintype M] (K : N → ℝ) (v : N → M → ℝ)
    (b₀ : N → M → ℝ) (t : ℕ) :
    prQlinIter K v b₀ (t + 1) = prQlinStep K v (prQlinIter K v b₀ t) :=
  Function.iterate_succ_apply' (prQlinStep K v) t b₀

/-! ### Gradient Ascent, Li-Yorke Chaos, and Best Response Dynamics -/

/-- Utility $u_i(x) = x_i / \sum_k x_k - \alpha x_i$ of firm $i$ in $n$-firm single-good Cournot
competition with unit revenue $v_1 = 1$ and common marginal cost $\alpha$. -/
noncomputable def oneGoodUtility {n : ℕ} (α : ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  x i / (∑ k, x k) - α * x i

theorem oneGoodUtility_def {n : ℕ} (α : ℝ) :
    oneGoodUtility (n := n) α = fun i x ↦ x i / (∑ k, x k) - α * x i := by rfl

@[simp, grind =]
theorem oneGoodUtility_apply {n : ℕ} (α : ℝ) (i : Fin n) (x : Fin n → ℝ) :
    oneGoodUtility α i x = x i / (∑ k, x k) - α * x i := by rfl

/-- Multi-firm constant-step-size gradient ascent update
$x_i^{t+1} = x_i^t + \eta \cdot \partial_{x_i} u_i(x^t)$ for $n$-firm single-good Cournot
competition. -/
noncomputable def gaMultiStep {n : ℕ} (α η : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x i + η * deriv (fun z ↦ oneGoodUtility α i (Function.update x i z)) (x i)

theorem gaMultiStep_def {n : ℕ} (α η : ℝ) (x : Fin n → ℝ) :
    gaMultiStep α η x =
      fun i ↦ x i + η * deriv (fun z ↦ oneGoodUtility α i (Function.update x i z)) (x i) := by
  rfl

@[simp, grind =]
theorem gaMultiStep_apply {n : ℕ} (α η : ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gaMultiStep α η x i =
      x i + η * deriv (fun z ↦ oneGoodUtility α i (Function.update x i z)) (x i) := by rfl

/-- One-dimensional symmetric gradient ascent update
$f_{n,\alpha,\eta}(x) = x + \eta \left(\frac{n - 1}{n^2 x} - \alpha\right)$ for $n$-firm Cournot
competition. -/
noncomputable def gaSymmStep (n : ℕ) (α η x : ℝ) : ℝ :=
  x + η * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * x) - α)

theorem gaSymmStep_def (n : ℕ) (α η : ℝ) :
    gaSymmStep n α η = fun x ↦ x + η * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * x) - α) := by rfl

@[simp, grind =]
theorem gaSymmStep_apply (n : ℕ) (α η x : ℝ) :
    gaSymmStep n α η x = x + η * (((n : ℝ) - 1) / ((n : ℝ) ^ 2 * x) - α) := by rfl

/-- Two-firm symmetric gradient ascent map $f(x) = x + \eta \left(\frac{1}{4x} - \alpha\right)$. -/
noncomputable def gaTwoStep (α η x : ℝ) : ℝ :=
  x + η * (1 / (4 * x) - α)

theorem gaTwoStep_def (α η : ℝ) :
    gaTwoStep α η = fun x ↦ x + η * (1 / (4 * x) - α) := by rfl

@[simp, grind =]
theorem gaTwoStep_apply (α η x : ℝ) :
    gaTwoStep α η x = x + η * (1 / (4 * x) - α) := by rfl

/-- At $n = 2$ firms, `gaSymmStep 2` coincides pointwise with `gaTwoStep`. -/
theorem gaSymmStep_two (α η x : ℝ) :
    gaSymmStep 2 α η x = gaTwoStep α η x := by
  simp [gaSymmStep_apply, gaTwoStep_apply]
  norm_num

/-- At $n = 2$ firms, `gaSymmStep 2 α η` equals `gaTwoStep α η` as a map
$\mathbb{R} \to \mathbb{R}$. -/
theorem gaSymmStep_two_eq (α η : ℝ) :
    gaSymmStep 2 α η = gaTwoStep α η :=
  funext (gaSymmStep_two α η)

/-- Lower endpoint $L(\eta) = \sqrt{\eta}(1 - \alpha \sqrt{\eta})$ of the invariant interval of
`gaTwoStep α η`. -/
noncomputable def invIntervalLower (α η : ℝ) : ℝ :=
  Real.sqrt η * (1 - α * Real.sqrt η)

theorem invIntervalLower_def (α η : ℝ) :
    invIntervalLower α η = Real.sqrt η * (1 - α * Real.sqrt η) := by rfl

/-- Upper endpoint $U(\eta) = \frac{\sqrt{\eta}}{4(1 - \alpha\sqrt{\eta})}(5 - 12\alpha\sqrt{\eta}
+ 8\alpha^2 \eta)$ of the invariant interval of `gaTwoStep α η`. -/
noncomputable def invIntervalUpper (α η : ℝ) : ℝ :=
  (Real.sqrt η / (4 * (1 - α * Real.sqrt η))) *
    (5 - 12 * α * Real.sqrt η + 8 * α ^ 2 * η)

theorem invIntervalUpper_def (α η : ℝ) :
    invIntervalUpper α η =
      (Real.sqrt η / (4 * (1 - α * Real.sqrt η))) *
        (5 - 12 * α * Real.sqrt η + 8 * α ^ 2 * η) := by rfl

/-- Compact candidate invariant interval $I(\eta) = [L(\eta), U(\eta)]$ for `gaTwoStep α η`. -/
noncomputable def invInterval (α η : ℝ) : Set ℝ :=
  Icc (invIntervalLower α η) (invIntervalUpper α η)

theorem invInterval_def (α η : ℝ) :
    invInterval α η = Icc (invIntervalLower α η) (invIntervalUpper α η) := by rfl

/-- Li-Yorke chaos of a discrete-time dynamical system $f : \mathbb{R} \to \mathbb{R}$ on a
nonempty compact invariant set $X \subseteq \mathbb{R}$: $f$ is continuous on $X$, maps $X$ into
$X$, admits a periodic point of minimal period $k$ in $X$ for every integer $k \ge 1$, and admits
an uncountable scrambled subset $S \subseteq X$ on which every distinct pair $x \neq x'$ satisfies
$\liminf_{t \to \infty} |f^t(x) - f^t(x')| = 0 < \limsup_{t \to \infty} |f^t(x) - f^t(x')|$. -/
def IsPaperLiYorkeChaoticOn (f : ℝ → ℝ) (X : Set ℝ) : Prop :=
  X.Nonempty ∧ IsCompact X ∧ MapsTo f X X ∧ ContinuousOn f X ∧
    (∀ k : ℕ, 1 ≤ k → ∃ x ∈ X, Function.minimalPeriod f x = k) ∧
    ∃ S ⊆ X, ¬ S.Countable ∧
      S.Pairwise fun x x' ↦
        liminf (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop = 0 ∧
          0 < limsup (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop

theorem isPaperLiYorkeChaoticOn_def (f : ℝ → ℝ) (X : Set ℝ) :
    IsPaperLiYorkeChaoticOn f X =
      (X.Nonempty ∧ IsCompact X ∧ MapsTo f X X ∧ ContinuousOn f X ∧
        (∀ k : ℕ, 1 ≤ k → ∃ x ∈ X, Function.minimalPeriod f x = k) ∧
        ∃ S ⊆ X, ¬ S.Countable ∧
          S.Pairwise fun x x' ↦
            liminf (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop = 0 ∧
              0 < limsup (fun t : ℕ ↦ |f^[t] x - f^[t] x'|) atTop) := by rfl

/-- Two-firm Tullock contest best response update
$(x, y) \mapsto (\sqrt{v y / \alpha} - y,\; \sqrt{v x / \beta} - x)$ with prize valuation $v$ and
marginal costs $\alpha, \beta$. -/
noncomputable def brStep (v α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.sqrt (v * p.2 / α) - p.2, Real.sqrt (v * p.1 / β) - p.1)

theorem brStep_def (v α β : ℝ) (p : ℝ × ℝ) :
    brStep v α β p = (Real.sqrt (v * p.2 / α) - p.2, Real.sqrt (v * p.1 / β) - p.1) := by rfl

@[simp, grind =]
theorem brStep_fst (v α β : ℝ) (p : ℝ × ℝ) :
    (brStep v α β p).1 = Real.sqrt (v * p.2 / α) - p.2 := by rfl

@[simp, grind =]
theorem brStep_snd (v α β : ℝ) (p : ℝ × ℝ) :
    (brStep v α β p).2 = Real.sqrt (v * p.1 / β) - p.1 := by rfl

/-- Normalized unit-valuation ($v = 1$) two-firm best response update
$(x, y) \mapsto (\sqrt{y / \alpha} - y,\; \sqrt{x / \beta} - x)$. -/
noncomputable def brUnitStep (α β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  brStep 1 α β p

theorem brUnitStep_def (α β : ℝ) (p : ℝ × ℝ) :
    brUnitStep α β p = brStep 1 α β p := by rfl

@[simp]
theorem brUnitStep_fst (α β : ℝ) (p : ℝ × ℝ) :
    (brUnitStep α β p).1 = Real.sqrt (p.2 / α) - p.2 := by
  simp [brUnitStep_def]

@[simp]
theorem brUnitStep_snd (α β : ℝ) (p : ℝ × ℝ) :
    (brUnitStep α β p).2 = Real.sqrt (p.1 / β) - p.1 := by
  simp [brUnitStep_def]

/-- Unique positive equilibrium $(x^*, y^*) = (v \beta / (\alpha + \beta)^2,\;
v \alpha / (\alpha + \beta)^2)$ of the two-firm best response dynamics. -/
noncomputable def brEquilibrium (v α β : ℝ) : ℝ × ℝ :=
  (v * β / (α + β) ^ 2, v * α / (α + β) ^ 2)

theorem brEquilibrium_def (v α β : ℝ) :
    brEquilibrium v α β = (v * β / (α + β) ^ 2, v * α / (α + β) ^ 2) := by rfl

@[simp, grind =]
theorem brEquilibrium_fst (v α β : ℝ) :
    (brEquilibrium v α β).1 = v * β / (α + β) ^ 2 := by rfl

@[simp, grind =]
theorem brEquilibrium_snd (v α β : ℝ) :
    (brEquilibrium v α β).2 = v * α / (α + β) ^ 2 := by rfl

/-- Critical cost-asymmetry threshold $r_0 = 3 + 2\sqrt{2}$ governing local stability of two-firm
best response dynamics. -/
noncomputable def brCriticalRatio : ℝ :=
  3 + 2 * Real.sqrt 2

theorem brCriticalRatio_def : brCriticalRatio = 3 + 2 * Real.sqrt 2 := by rfl

/-- Jacobian matrix $J(r) = \begin{pmatrix} 0 & -(r - 1)/(2r) \\ (r - 1)/2 & 0 \end{pmatrix}$ of
the two-firm best response map at `brEquilibrium v α β` in terms of the cost ratio
$r = \alpha / \beta$. -/
noncomputable def brJacobianMatrix (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => -((r - 1) / (2 * r))
    | 1, 0 => (r - 1) / 2
    | 1, 1 => 0

theorem brJacobianMatrix_def (r : ℝ) :
    brJacobianMatrix r =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => -((r - 1) / (2 * r))
        | 1, 0 => (r - 1) / 2
        | 1, 1 => 0 := by rfl

@[simp]
theorem brJacobianMatrix_zero_zero (r : ℝ) : brJacobianMatrix r 0 0 = 0 := by rfl

@[simp]
theorem brJacobianMatrix_zero_one (r : ℝ) :
    brJacobianMatrix r 0 1 = -((r - 1) / (2 * r)) := by rfl

@[simp]
theorem brJacobianMatrix_one_zero (r : ℝ) :
    brJacobianMatrix r 1 0 = (r - 1) / 2 := by rfl

@[simp]
theorem brJacobianMatrix_one_one (r : ℝ) : brJacobianMatrix r 1 1 = 0 := by rfl

end Papers.arxiv_2103_08529
