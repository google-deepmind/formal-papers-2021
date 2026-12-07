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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Papers.arxiv_2105_11416.MarketProperties

/-!
# Static Electricity Market Clearing Formulations and Economic Properties

Formalization of the static electricity market clearing formulations with inflexible consumers,
effective phase-angle capacity limits, directed-edge linear programming reformulation, partial
Lagrangian duality, unconditional existence of competitive equilibrium prices, revenue adequacy,
cost recovery, cleared price bounds, a 3-node Kirchhoff voltage law loop-flow counterexample to
individual line cost recovery, and transmission capacity expansion sensitivity without DC power
flow constraints from Sections 2.1–2.2 of Zhang and Zavala (`arXiv:2105.11416v3`).

## Main declarations

- `StaticGrid`, `StaticGrid.Nonneg`, `effectiveAngleLimit`, `abs_sub_le_effectiveAngleLimit_iff`,
  `DirEdge`, `dirSnd`, `dirRec`, `dirBidPrice`: static grid data and directed-edge decomposition.
- `StaticNonsmoothSol`, `IsFeasibleStaticNonsmooth`, `staticNonsmoothObj`,
  `staticNonsmoothSurplus`, `IsOptimalStaticNonsmooth`, `StaticLPSol`, `IsFeasibleStaticLP`,
  `staticLPObj`, `staticLPSurplus`, `IsOptimalStaticLP`, `toStaticLP`, `toStaticNonsmooth`,
  `staticNonsmooth_equiv_staticLP`: nonsmooth DC clearing `\eqref{opt:p1}` vs LP `\eqref{opt:lp}`.
- `supplierProfit`, `consumerProfit`, `lineProfit`, `dirEdgeProfit`, `staticLagrangian`,
  `staticLagrangian_eq_neg_sum_profits`, `staticDualFun`, `IsStaticDualOptimal`,
  `staticDualFun_eq_sInf`, `exists_isStaticDualOptimal_of_isOptimalStaticLP`,
  `static_revenue_adequacy`, `IsStaticCompetitiveEquilibrium`,
  `exists_staticCompetitiveEquilibrium_of_isOptimalStaticLP`,
  `exists_staticCompetitiveEquilibrium_of_nonneg`, `static_cost_recovery`,
  `static_cleared_price_bounds`, `exists_counterexample_static_lineProfit_neg`:
  partial Lagrangian, closed-form dual, strong LP duality, economic properties, and loop-flow
  counterexample.
- `IsFeasibleStaticNoDC`, `staticDualNoDC`, `staticDualNoDC_eq_sInf`, `IsDualMaximizerNoDC`,
  `static_trans_expansion_pos_part_le`, `static_trans_expansion_price_diff_le`,
  `static_trans_expansion_dual_persists`,
  `exists_counterexample_static_trans_expansion_neg_profit`:
  transmission sensitivity without DC constraints and dual-degeneracy counterexample.

## Source correspondence

- Effective phase-angle limit `\eqref{eq:angle_diff_cap}` (Section 2.1):
  `effectiveAngleLimit`, `abs_sub_le_effectiveAngleLimit_iff`.
- Nonsmooth DC clearing `\eqref{opt:p1}` and directed-edge LP `\eqref{opt:lp}` (Section 2.2):
  `StaticNonsmoothSol`, `StaticLPSol`, `toStaticLP`, `toStaticNonsmooth`,
  `staticLPObj_toStaticLP_eq`, `staticNonsmoothObj_toStaticNonsmooth_le`,
  `staticNonsmooth_equiv_staticLP`.
- Partial Lagrangian `\eqref{eq:lagrange_lp}`, dual problem `\eqref{eq:h}`–`\eqref{opt:max_h}`, and
  market clearing properties (Section 2.2): `staticLagrangian`,
  `staticLagrangian_eq_neg_sum_profits`, `staticDualFun`, `staticDualFun_eq_sInf`,
  `IsStaticDualOptimal`, `exists_isStaticDualOptimal_of_isOptimalStaticLP`,
  `IsStaticCompetitiveEquilibrium`, `exists_staticCompetitiveEquilibrium_of_isOptimalStaticLP`,
  `static_revenue_adequacy`, `static_cost_recovery`, `static_cleared_price_bounds`.
- Transmission sensitivity without DC constraints `\eqref{opt:lp_nodc}`–`\eqref{eq:h_nodc}`
  (Section 2.2): `IsFeasibleStaticNoDC`, `staticDualNoDC`, `staticDualNoDC_eq_sInf`,
  `static_trans_expansion_pos_part_le`, `static_trans_expansion_price_diff_le`,
  `static_trans_expansion_dual_persists`,
  `exists_counterexample_static_trans_expansion_neg_profit`.

## Formalization Notes

- In Section 2.2, the informal cost-recovery paragraph writes individual transmission-line profit
  nonnegativity `\phi^f_l \ge 0`; under DC Kirchhoff voltage law coupling on meshed networks, cost
  recovery holds for the aggregated transmission network profit `\sum_k \phi^f_k \ge 0`, whereas
  an individual line in a cycle can carry loop flow with strictly negative profit
  (`exists_counterexample_static_lineProfit_neg`).
- In Section 2.2, display (2.17) claims `\pi'^*_{\mathrm{rec}(k)} - \pi'^*_{\mathrm{snd}(k)} \le
  \pi^*_{\mathrm{rec}(k)} - \pi^*_{\mathrm{snd}(k)}` for arbitrary optimal dual prices when
  `\bar{f}_k < \bar{f}'_k`; when `\Delta_k(\pi^*) < 0` under dual degeneracy, alternate dual
  maximizers can reverse the raw spread (`exists_counterexample_static_trans_expansion_neg_profit`),
  whereas positive-part unit profit is unconditionally nonincreasing
  (`static_trans_expansion_pos_part_le`) and raw spread decreases whenever `\Delta_k(\pi^*) \ge 0`
  (`static_trans_expansion_price_diff_le`).
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Static Grid, Effective Angle Limit, and Directed-Edge Decomposition -/

/-- A static electricity market network with nodes `N`, suppliers `S`, inflexible consumers `D`,
and transmission lines `L`. -/
@[ext]
structure StaticGrid (N S D L : Type*) where
  /-- Grid node to which each supplier is connected. -/
  supplierNode : S → N
  /-- Marginal bid price `\alpha^p_i` offered by each supplier. -/
  bidPriceP : S → ℝ
  /-- Available active power generation capacity `\bar{p}_i` of each supplier. -/
  capP : S → ℝ
  /-- Grid node to which each inflexible consumer is connected. -/
  consumerNode : D → N
  /-- Marginal bid price `\alpha^d_j` offered by each consumer. -/
  bidPriceD : D → ℝ
  /-- Maximum active power demand `\bar{d}_j` requested by each consumer. -/
  capD : D → ℝ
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

/-- Standing nonnegativity conditions on bid prices, capacities, susceptances, and angle limits. -/
def StaticGrid.Nonneg {N S D L : Type*} (G : StaticGrid N S D L) : Prop :=
  (∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
  (∀ j, 0 ≤ G.bidPriceD j) ∧ (∀ j, 0 ≤ G.capD j) ∧
  (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l)

lemma StaticGrid.nonneg_def {N S D L : Type*} (G : StaticGrid N S D L) :
    G.Nonneg = ((∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
      (∀ j, 0 ≤ G.bidPriceD j) ∧ (∀ j, 0 ≤ G.capD j) ∧
      (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l)) := by rfl

@[simp, grind =]
lemma StaticGrid.nonneg_iff {N S D L : Type*} (G : StaticGrid N S D L) :
    G.Nonneg ↔ (∀ i, 0 ≤ G.bidPriceP i) ∧ (∀ i, 0 ≤ G.capP i) ∧
      (∀ j, 0 ≤ G.bidPriceD j) ∧ (∀ j, 0 ≤ G.capD j) ∧
      (∀ l, 0 ≤ G.susceptance l) ∧ (∀ l, 0 ≤ G.bidPriceF l) ∧ (∀ l, 0 ≤ G.angleLimit l) := by rfl

/-- Effective phase-angle difference cap `\Delta\bar{\theta}_l = \min(\Delta\bar{\theta}'_l,
\bar{f}_l / B_l)` combining small-angle and thermal flow limits. -/
noncomputable def effectiveAngleLimit (Δθ_raw fbar B : ℝ) : ℝ := min Δθ_raw (fbar / B)

lemma effectiveAngleLimit_def (Δθ_raw fbar B : ℝ) :
    effectiveAngleLimit Δθ_raw fbar B = min Δθ_raw (fbar / B) := by rfl

/-- For positive susceptance `0 < B`, bounding `|\theta_{\mathrm{rec}} - \theta_{\mathrm{snd}}|` by
`effectiveAngleLimit Δθ_raw fbar B` is equivalent to simultaneously satisfying the raw phase-angle
bound `|\theta_{\mathrm{rec}} - \theta_{\mathrm{snd}}| \le \Delta\theta_{\mathrm{raw}}` and the DC
thermal flow bound `|B (\theta_{\mathrm{snd}} - \theta_{\mathrm{rec}})| \le \bar{f}`. -/
theorem abs_sub_le_effectiveAngleLimit_iff {Δθ_raw fbar B θ_snd θ_rec : ℝ} (hB : 0 < B) :
    |θ_rec - θ_snd| ≤ effectiveAngleLimit Δθ_raw fbar B ↔
      |θ_rec - θ_snd| ≤ Δθ_raw ∧ |B * (θ_snd - θ_rec)| ≤ fbar := by
  rw [effectiveAngleLimit_def, le_min_iff, abs_mul, abs_of_pos hB, abs_sub_comm θ_snd θ_rec,
    le_div_iff₀ hB, mul_comm]

/-- Directed edges obtained by splitting each line `l : L` into `(l, true)` and `(l, false)`. -/
abbrev DirEdge (L : Type*) := L × Bool

section DirEdgeAPI
variable {N S D L : Type*} (G : StaticGrid N S D L)

/-- Sending node of a directed edge `k : DirEdge L`. -/
def dirSnd (k : DirEdge L) : N := if k.2 then G.snd k.1 else G.recNode k.1

/-- Receiving node of a directed edge `k : DirEdge L`. -/
def dirRec (k : DirEdge L) : N := if k.2 then G.recNode k.1 else G.snd k.1

/-- Transmission bid price inherited by a directed edge `k : DirEdge L`. -/
def dirBidPrice (k : DirEdge L) : ℝ := G.bidPriceF k.1

lemma dirSnd_def (k : DirEdge L) : dirSnd G k = if k.2 then G.snd k.1 else G.recNode k.1 := by rfl
lemma dirRec_def (k : DirEdge L) : dirRec G k = if k.2 then G.recNode k.1 else G.snd k.1 := by rfl
lemma dirBidPrice_def (k : DirEdge L) : dirBidPrice G k = G.bidPriceF k.1 := by rfl

@[simp, grind =] lemma dirSnd_true (l : L) : dirSnd G (l, true) = G.snd l := by rfl
@[simp, grind =] lemma dirSnd_false (l : L) : dirSnd G (l, false) = G.recNode l := by rfl
@[simp, grind =] lemma dirRec_true (l : L) : dirRec G (l, true) = G.recNode l := by rfl
@[simp, grind =] lemma dirRec_false (l : L) : dirRec G (l, false) = G.snd l := by rfl
@[simp, grind =] lemma dirBidPrice_apply (k : DirEdge L) : dirBidPrice G k = G.bidPriceF k.1 := by
  rfl

end DirEdgeAPI

/-! ### 2. Nonsmooth DC Clearing vs Directed-Edge LP -/

/-- Primal decision variables for the nonsmooth DC market clearing formulation. -/
@[ext]
structure StaticNonsmoothSol (N S D L : Type*) where
  /-- Cleared demand at each consumer. -/
  d : D → ℝ
  /-- Cleared generation at each supplier. -/
  p : S → ℝ
  /-- Signed active power flow on each transmission line. -/
  f : L → ℝ
  /-- Voltage phase angle at each node. -/
  θ : N → ℝ

/-- Feasibility predicate for the nonsmooth DC market clearing formulation. -/
@[ext]
structure IsFeasibleStaticNonsmooth {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) : Prop where
  /-- Nodal power balance at every node. -/
  balance : ∀ n : N, (∑ l with G.recNode l = n, x.f l) + (∑ i with G.supplierNode i = n, x.p i) =
    (∑ l with G.snd l = n, x.f l) + (∑ j with G.consumerNode j = n, x.d j)
  /-- DC power flow equation on every line. -/
  kvl : ∀ l : L, x.f l = G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))
  /-- Nonnegativity of cleared demand. -/
  d_nonneg : ∀ j : D, 0 ≤ x.d j
  /-- Upper capacity bound on cleared demand. -/
  d_le : ∀ j : D, x.d j ≤ G.capD j
  /-- Nonnegativity of cleared supply. -/
  p_nonneg : ∀ i : S, 0 ≤ x.p i
  /-- Upper capacity bound on cleared supply. -/
  p_le : ∀ i : S, x.p i ≤ G.capP i
  /-- Lower phase-angle difference bound on every line. -/
  angle_lower : ∀ l : L, -G.angleLimit l ≤ x.θ (G.recNode l) - x.θ (G.snd l)
  /-- Upper phase-angle difference bound on every line. -/
  angle_upper : ∀ l : L, x.θ (G.recNode l) - x.θ (G.snd l) ≤ G.angleLimit l

/-- Primal decision variables for the directed-edge LP clearing formulation. -/
@[ext]
structure StaticLPSol (N S D L : Type*) where
  /-- Cleared demand at each consumer. -/
  d : D → ℝ
  /-- Cleared generation at each supplier. -/
  p : S → ℝ
  /-- Nonnegative directed power flow on each directed edge. -/
  f : DirEdge L → ℝ
  /-- Voltage phase angle at each node. -/
  θ : N → ℝ

/-- Feasibility predicate for the directed-edge LP clearing formulation. -/
@[ext]
structure IsFeasibleStaticLP {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) : Prop where
  /-- Nodal power balance at every node in directed-edge form. -/
  balance : ∀ n : N, (∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
    (∑ k with dirSnd G k = n, x.f k) + (∑ j with G.consumerNode j = n, x.d j)
  /-- DC power flow equation relating forward and reverse edge flows to angle differences. -/
  kvl : ∀ l : L, x.f (l, true) - x.f (l, false) =
    G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))
  /-- Nonnegativity of cleared demand. -/
  d_nonneg : ∀ j : D, 0 ≤ x.d j
  /-- Upper capacity bound on cleared demand. -/
  d_le : ∀ j : D, x.d j ≤ G.capD j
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

private lemma sum_dirEdge_filter {L : Type*} [Fintype L] (p : L × Bool → Prop) [DecidablePred p]
    [DecidablePred fun l => p (l, true)] [DecidablePred fun l => p (l, false)]
    (g : L × Bool → ℝ) :
    (∑ k with p k, g k) =
      (∑ l with p (l, true), g (l, true)) + (∑ l with p (l, false), g (l, false)) := by
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rw [Finset.sum_add_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun l _ => ?_ <;> split_ifs <;> rfl

private lemma sum_dirRec_sub_sum_dirSnd {N S D L : Type*} [Fintype L] [DecidableEq N]
    (G : StaticGrid N S D L) (g : DirEdge L → ℝ) (n : N) :
    (∑ k with dirRec G k = n, g k) - (∑ k with dirSnd G k = n, g k) =
      (∑ l with G.recNode l = n, (g (l, true) - g (l, false))) -
        (∑ l with G.snd l = n, (g (l, true) - g (l, false))) := by
  have h1 : (∑ k with dirRec G k = n, g k) =
      (∑ l with G.recNode l = n, g (l, true)) + (∑ l with G.snd l = n, g (l, false)) := by
    rw [sum_dirEdge_filter]; congr 1
  have h2 : (∑ k with dirSnd G k = n, g k) =
      (∑ l with G.snd l = n, g (l, true)) + (∑ l with G.recNode l = n, g (l, false)) := by
    rw [sum_dirEdge_filter]; congr 1
  rw [h1, h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib]; ring

section PrimalFormulations
variable {N S D L : Type*}

/-- Map from nonsmooth clearing variables to directed-edge LP variables via `f_{l^+} = max(f_l, 0)`
and `f_{l^-} = max(-f_l, 0)`. -/
def toStaticLP (x : StaticNonsmoothSol N S D L) : StaticLPSol N S D L :=
  ⟨x.d, x.p, fun k => if k.2 then max (x.f k.1) 0 else max (-x.f k.1) 0, x.θ⟩

/-- Map from directed-edge LP variables to nonsmooth variables via `f_l = f_{l^+} - f_{l^-}`. -/
def toStaticNonsmooth (x : StaticLPSol N S D L) : StaticNonsmoothSol N S D L :=
  ⟨x.d, x.p, fun l => x.f (l, true) - x.f (l, false), x.θ⟩

@[simp, grind =] lemma toStaticLP_d (x : StaticNonsmoothSol N S D L) : (toStaticLP x).d = x.d := by
  rfl
@[simp, grind =] lemma toStaticLP_p (x : StaticNonsmoothSol N S D L) : (toStaticLP x).p = x.p := by
  rfl
@[simp, grind =] lemma toStaticLP_θ (x : StaticNonsmoothSol N S D L) : (toStaticLP x).θ = x.θ := by
  rfl
@[simp, grind =] lemma toStaticLP_f_true (x : StaticNonsmoothSol N S D L) (l : L) :
    (toStaticLP x).f (l, true) = max (x.f l) 0 := by rfl
@[simp, grind =] lemma toStaticLP_f_false (x : StaticNonsmoothSol N S D L) (l : L) :
    (toStaticLP x).f (l, false) = max (-x.f l) 0 := by rfl
@[simp, grind =] lemma toStaticNonsmooth_d (x : StaticLPSol N S D L) :
    (toStaticNonsmooth x).d = x.d := by rfl
@[simp, grind =] lemma toStaticNonsmooth_p (x : StaticLPSol N S D L) :
    (toStaticNonsmooth x).p = x.p := by rfl
@[simp, grind =] lemma toStaticNonsmooth_θ (x : StaticLPSol N S D L) :
    (toStaticNonsmooth x).θ = x.θ := by rfl
@[simp, grind =] lemma toStaticNonsmooth_f (x : StaticLPSol N S D L) (l : L) :
    (toStaticNonsmooth x).f l = x.f (l, true) - x.f (l, false) := by rfl

/-- Left inverse identity `toStaticNonsmooth (toStaticLP x) = x`. -/
@[simp, grind =]
theorem toStaticNonsmooth_toStaticLP (x : StaticNonsmoothSol N S D L) :
    toStaticNonsmooth (toStaticLP x) = x := by
  ext <;> simp [max_zero_sub_max_neg_zero_eq_self]

variable [Fintype S] [Fintype D] [Fintype L]

/-- Negative social surplus (minimization objective) for the nonsmooth DC clearing problem. -/
def staticNonsmoothObj (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) : ℝ :=
  (∑ i, G.bidPriceP i * x.p i) + (∑ l, G.bidPriceF l * |x.f l|) - (∑ j, G.bidPriceD j * x.d j)

lemma staticNonsmoothObj_def (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) :
    staticNonsmoothObj G x = (∑ i, G.bidPriceP i * x.p i) +
      (∑ l, G.bidPriceF l * |x.f l|) - (∑ j, G.bidPriceD j * x.d j) := by rfl

/-- Social surplus (maximization objective) for the nonsmooth DC clearing problem. -/
def staticNonsmoothSurplus (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) : ℝ :=
  -staticNonsmoothObj G x

lemma staticNonsmoothSurplus_def (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) :
    staticNonsmoothSurplus G x = -staticNonsmoothObj G x := by rfl

/-- Negative social surplus for the directed-edge LP clearing problem. -/
def staticLPObj (G : StaticGrid N S D L) (x : StaticLPSol N S D L) : ℝ :=
  (∑ i, G.bidPriceP i * x.p i) + (∑ k, dirBidPrice G k * x.f k) - (∑ j, G.bidPriceD j * x.d j)

lemma staticLPObj_def (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    staticLPObj G x = (∑ i, G.bidPriceP i * x.p i) +
      (∑ k, dirBidPrice G k * x.f k) - (∑ j, G.bidPriceD j * x.d j) := by rfl

/-- Social surplus (maximization objective) for the directed-edge LP clearing problem. -/
def staticLPSurplus (G : StaticGrid N S D L) (x : StaticLPSol N S D L) : ℝ := -staticLPObj G x

lemma staticLPSurplus_def (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    staticLPSurplus G x = -staticLPObj G x := by rfl

/-- Exact objective preservation under `toStaticLP`. -/
theorem staticLPObj_toStaticLP_eq (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) :
    staticLPObj G (toStaticLP x) = staticNonsmoothObj G x := by
  rw [staticLPObj_def, staticNonsmoothObj_def]
  have hsum : (∑ k, dirBidPrice G k * (toStaticLP x).f k) = ∑ l, G.bidPriceF l * |x.f l| := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    simp only [dirBidPrice_apply, toStaticLP_f_true, toStaticLP_f_false, ← mul_add]
    rcases le_total (x.f l) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add]
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero]
  rw [hsum, toStaticLP_p, toStaticLP_d]

/-- Objective comparison under `toStaticNonsmooth` when line bid prices are nonnegative. -/
theorem staticNonsmoothObj_toStaticNonsmooth_le (G : StaticGrid N S D L)
    (hF : ∀ l, 0 ≤ G.bidPriceF l) (x : StaticLPSol N S D L) (hx_nonneg : ∀ k, 0 ≤ x.f k) :
    staticNonsmoothObj G (toStaticNonsmooth x) ≤ staticLPObj G x := by
  rw [staticNonsmoothObj_def, staticLPObj_def]
  have hsum : (∑ l, G.bidPriceF l * |x.f (l, true) - x.f (l, false)|) ≤
      ∑ k, dirBidPrice G k * x.f k := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Fintype.sum_bool]
    simp only [dirBidPrice_apply, ← mul_add]
    refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (hF l)
    constructor <;> linarith [hx_nonneg (l, true), hx_nonneg (l, false)]
  simp only [toStaticNonsmooth_p, toStaticNonsmooth_f, toStaticNonsmooth_d]
  linarith

variable [DecidableEq N]

/-- Global optimality predicate for the nonsmooth DC clearing formulation. -/
def IsOptimalStaticNonsmooth (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) : Prop :=
  IsFeasibleStaticNonsmooth G x ∧
    ∀ y, IsFeasibleStaticNonsmooth G y → staticNonsmoothObj G x ≤ staticNonsmoothObj G y

@[simp, grind =]
lemma isOptimalStaticNonsmooth_iff (G : StaticGrid N S D L) (x : StaticNonsmoothSol N S D L) :
    IsOptimalStaticNonsmooth G x ↔ IsFeasibleStaticNonsmooth G x ∧
      ∀ y, IsFeasibleStaticNonsmooth G y → staticNonsmoothObj G x ≤ staticNonsmoothObj G y := by rfl

/-- Global optimality predicate for the directed-edge LP clearing problem. -/
def IsOptimalStaticLP (G : StaticGrid N S D L) (x : StaticLPSol N S D L) : Prop :=
  IsFeasibleStaticLP G x ∧ ∀ y, IsFeasibleStaticLP G y → staticLPObj G x ≤ staticLPObj G y

@[simp, grind =]
lemma isOptimalStaticLP_iff (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    IsOptimalStaticLP G x ↔
      IsFeasibleStaticLP G x ∧ ∀ y, IsFeasibleStaticLP G y → staticLPObj G x ≤ staticLPObj G y := by
  rfl

/-- Feasibility preservation from the nonsmooth DC clearing problem to the directed-edge LP. -/
theorem isFeasibleStaticLP_toStaticLP {G : StaticGrid N S D L} {x : StaticNonsmoothSol N S D L}
    (hx : IsFeasibleStaticNonsmooth G x) : IsFeasibleStaticLP G (toStaticLP x) := by
  refine ⟨fun n => ?_, fun l => ?_, hx.d_nonneg, hx.d_le, hx.p_nonneg, hx.p_le,
    hx.angle_lower, hx.angle_upper, fun ⟨l, b⟩ => by cases b <;> exact le_max_right _ _⟩
  · have hnet := sum_dirRec_sub_sum_dirSnd G (toStaticLP x).f n
    have hdiff : ∀ l : L, (toStaticLP x).f (l, true) - (toStaticLP x).f (l, false) = x.f l :=
      fun l => by simp [max_zero_sub_max_neg_zero_eq_self]
    simp only [hdiff] at hnet
    simp only [toStaticLP_p, toStaticLP_d]
    linarith [hx.balance n]
  · simpa [max_zero_sub_max_neg_zero_eq_self] using hx.kvl l

/-- Feasibility preservation from the directed-edge LP to the nonsmooth DC clearing problem. -/
theorem isFeasibleStaticNonsmooth_toStaticNonsmooth {G : StaticGrid N S D L}
    {x : StaticLPSol N S D L} (hx : IsFeasibleStaticLP G x) :
    IsFeasibleStaticNonsmooth G (toStaticNonsmooth x) := by
  refine ⟨fun n => ?_, hx.kvl, hx.d_nonneg, hx.d_le, hx.p_nonneg, hx.p_le,
    hx.angle_lower, hx.angle_upper⟩
  have hnet := sum_dirRec_sub_sum_dirSnd G x.f n
  simp only [toStaticNonsmooth_f, toStaticNonsmooth_p, toStaticNonsmooth_d]
  linarith [hx.balance n]

/-- Exact optimality equivalence between `IsOptimalStaticNonsmooth` and `IsOptimalStaticLP`, with
`f⁺ * f⁻ = 0` on every line with strictly positive transmission bid price. -/
theorem staticNonsmooth_equiv_staticLP (G : StaticGrid N S D L) (hF : ∀ l, 0 ≤ G.bidPriceF l) :
    (∀ x : StaticNonsmoothSol N S D L,
      IsOptimalStaticNonsmooth G x ↔ IsOptimalStaticLP G (toStaticLP x)) ∧
    (∀ y : StaticLPSol N S D L, IsOptimalStaticLP G y →
      IsOptimalStaticNonsmooth G (toStaticNonsmooth y) ∧
        staticNonsmoothObj G (toStaticNonsmooth y) = staticLPObj G y ∧
        (∀ l : L, 0 < G.bidPriceF l → y.f (l, true) * y.f (l, false) = 0)) := by
  refine ⟨fun x => ⟨?_, ?_⟩, fun y ⟨hy_feas, hy_opt⟩ => ?_⟩
  · rintro ⟨hx_feas, hx_opt⟩
    refine ⟨isFeasibleStaticLP_toStaticLP hx_feas, fun y hy_feas => ?_⟩
    rw [staticLPObj_toStaticLP_eq]
    exact (hx_opt _ (isFeasibleStaticNonsmooth_toStaticNonsmooth hy_feas)).trans
      (staticNonsmoothObj_toStaticNonsmooth_le G hF y hy_feas.f_nonneg)
  · rintro ⟨hlp_feas, hlp_opt⟩
    refine ⟨by simpa using isFeasibleStaticNonsmooth_toStaticNonsmooth hlp_feas, fun z hz => ?_⟩
    rw [← staticLPObj_toStaticLP_eq G x, ← staticLPObj_toStaticLP_eq G z]
    exact hlp_opt _ (isFeasibleStaticLP_toStaticLP hz)
  · have hns_feas := isFeasibleStaticNonsmooth_toStaticNonsmooth hy_feas
    have hle := staticNonsmoothObj_toStaticNonsmooth_le G hF y hy_feas.f_nonneg
    have hge : staticLPObj G y ≤ staticNonsmoothObj G (toStaticNonsmooth y) := by
      rw [← staticLPObj_toStaticLP_eq G (toStaticNonsmooth y)]
      exact hy_opt _ (isFeasibleStaticLP_toStaticLP hns_feas)
    have heq := le_antisymm hle hge
    refine ⟨⟨hns_feas, fun z hz => ?_⟩, heq, fun l hl_pos => ?_⟩
    · rw [heq, ← staticLPObj_toStaticLP_eq G z]
      exact hy_opt _ (isFeasibleStaticLP_toStaticLP hz)
    · have hsum_eq : (∑ l', G.bidPriceF l' * |y.f (l', true) - y.f (l', false)|) =
          ∑ l', G.bidPriceF l' * (y.f (l', true) + y.f (l', false)) := by
        have heq' := heq
        rw [staticNonsmoothObj_def, staticLPObj_def, Fintype.sum_prod_type] at heq'
        simp only [Fintype.sum_bool, dirBidPrice_apply, ← mul_add,
          toStaticNonsmooth_p, toStaticNonsmooth_f, toStaticNonsmooth_d] at heq'
        linarith
      have hterm_le : ∀ l' ∈ (Finset.univ : Finset L),
          G.bidPriceF l' * |y.f (l', true) - y.f (l', false)| ≤
            G.bidPriceF l' * (y.f (l', true) + y.f (l', false)) := by
        intro l' _
        refine mul_le_mul_of_nonneg_left (abs_le.mpr ?_) (hF l')
        constructor <;> linarith [hy_feas.f_nonneg (l', true), hy_feas.f_nonneg (l', false)]
      have habs_eq := mul_left_cancel₀ (ne_of_gt hl_pos)
        ((Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_eq l (Finset.mem_univ l))
      rcases le_total (y.f (l, true) - y.f (l, false)) 0 with h | h
      · rw [abs_of_nonpos h] at habs_eq
        rw [show y.f (l, true) = 0 by linarith [hy_feas.f_nonneg (l, true)], zero_mul]
      · rw [abs_of_nonneg h] at habs_eq
        rw [show y.f (l, false) = 0 by linarith [hy_feas.f_nonneg (l, false)], mul_zero]

end PrimalFormulations

/-! ### 3. Partial Lagrangian, Strong LP Duality, and Economic Properties -/

section ProfitsAndLagrangian
variable {N S D L : Type*} (G : StaticGrid N S D L) (π : N → ℝ)

/-- Profit `\phi^p_i` of supplier `i` under nodal prices `\pi` and cleared generation `p i`. -/
def supplierProfit (p : S → ℝ) (i : S) : ℝ := (π (G.supplierNode i) - G.bidPriceP i) * p i

/-- Profit `\phi^d_j` of consumer `j` under nodal prices `\pi` and cleared demand `d j`. -/
def consumerProfit (d : D → ℝ) (j : D) : ℝ := (G.bidPriceD j - π (G.consumerNode j)) * d j

/-- Profit `\phi^f_l` of undirected transmission line `l` under signed flow `f l`. -/
def lineProfit (f : L → ℝ) (l : L) : ℝ := (|π (G.recNode l) - π (G.snd l)| - G.bidPriceF l) * |f l|

/-- Profit `\phi^f_k` of directed transmission edge `k` under directed flow `f k`. -/
def dirEdgeProfit (f : DirEdge L → ℝ) (k : DirEdge L) : ℝ :=
  (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) * f k

lemma supplierProfit_def (p : S → ℝ) (i : S) :
    supplierProfit G π p i = (π (G.supplierNode i) - G.bidPriceP i) * p i := by rfl

lemma consumerProfit_def (d : D → ℝ) (j : D) :
    consumerProfit G π d j = (G.bidPriceD j - π (G.consumerNode j)) * d j := by rfl

lemma lineProfit_def (f : L → ℝ) (l : L) :
    lineProfit G π f l = (|π (G.recNode l) - π (G.snd l)| - G.bidPriceF l) * |f l| := by rfl

lemma dirEdgeProfit_def (f : DirEdge L → ℝ) (k : DirEdge L) :
    dirEdgeProfit G π f k = (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) * f k := by rfl

end ProfitsAndLagrangian

/-- Partial Lagrangian dualizing nodal power balance with multipliers `\pi`. -/
def staticLagrangian {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ) : ℝ :=
  staticLPObj G x - ∑ n : N, π n *
    ((∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
      (∑ k with dirSnd G k = n, x.f k) - (∑ j with G.consumerNode j = n, x.d j))

lemma staticLagrangian_def {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ) :
    staticLagrangian G x π = staticLPObj G x - ∑ n : N, π n *
      ((∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
        (∑ k with dirSnd G k = n, x.f k) - (∑ j with G.consumerNode j = n, x.d j)) := by rfl

private lemma sum_node_mul_filter {α N : Type*} [Fintype α] [Fintype N] [DecidableEq N]
    (loc : α → N) (π : N → ℝ) (g : α → ℝ) :
    (∑ n : N, π n * ∑ a with loc a = n, g a) = ∑ a : α, π (loc a) * g a := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset α))
    (t := (Finset.univ : Finset N)) (fun _ _ => Finset.mem_univ _) (fun a => π (loc a) * g a)]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ ha => by rw [(Finset.mem_filter.mp ha).2]

/-- Exact profit decomposition of the static partial Lagrangian. -/
theorem staticLagrangian_eq_neg_sum_profits {N S D L : Type*} [Fintype N] [Fintype S]
    [Fintype D] [Fintype L] [DecidableEq N] (G : StaticGrid N S D L)
    (x : StaticLPSol N S D L) (π : N → ℝ) :
    staticLagrangian G x π =
      -(∑ j, consumerProfit G π x.d j) - (∑ i, supplierProfit G π x.p i) -
        (∑ k, dirEdgeProfit G π x.f k) := by
  rw [staticLagrangian_def, staticLPObj_def]
  simp only [consumerProfit_def, supplierProfit_def, dirEdgeProfit_def, dirBidPrice_apply,
    sub_mul, Finset.sum_sub_distrib]
  simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [sum_node_mul_filter (dirRec G) π x.f, sum_node_mul_filter G.supplierNode π x.p,
    sum_node_mul_filter (dirSnd G) π x.f, sum_node_mul_filter G.consumerNode π x.d]
  ring

private lemma staticLagrangian_eq_obj_of_balance {N S D L : Type*} [Fintype N] [Fintype S]
    [Fintype D] [Fintype L] [DecidableEq N] (G : StaticGrid N S D L)
    (x : StaticLPSol N S D L) (π : N → ℝ)
    (hbal : ∀ n : N, (∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
      (∑ k with dirSnd G k = n, x.f k) + (∑ j with G.consumerNode j = n, x.d j)) :
    staticLagrangian G x π = staticLPObj G x := by
  rw [staticLagrangian_def, Finset.sum_eq_zero (fun n _ => ?_), sub_zero]
  rw [show (∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) -
    (∑ k with dirSnd G k = n, x.f k) - (∑ j with G.consumerNode j = n, x.d j) = 0 by
    linarith [hbal n], mul_zero]

/-- Static revenue adequacy: for any nodal-balanced allocation and nodal prices `\pi`, total
consumer payments equal total supplier and transmission revenues. -/
theorem static_revenue_adequacy {N S D L : Type*} [Finite N] [Fintype S] [Fintype D]
    [Fintype L] [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ)
    (hbal : ∀ n : N, (∑ k with dirRec G k = n, x.f k) + (∑ i with G.supplierNode i = n, x.p i) =
      (∑ k with dirSnd G k = n, x.f k) + (∑ j with G.consumerNode j = n, x.d j)) :
    (∑ j, π (G.consumerNode j) * x.d j) = (∑ i, π (G.supplierNode i) * x.p i) +
      (∑ k, (π (dirRec G k) - π (dirSnd G k)) * x.f k) := by
  cases nonempty_fintype N
  have h1 := staticLagrangian_eq_obj_of_balance G x π hbal
  have h2 := staticLagrangian_eq_neg_sum_profits G x π
  rw [staticLPObj_def] at h1
  simp only [consumerProfit_def, supplierProfit_def, dirEdgeProfit_def, sub_mul,
    Finset.sum_sub_distrib] at h2 ⊢
  linarith

/-- Competitive equilibrium for the static market clearing problem: primal feasibility of `x`
together with profit maximization for consumers, suppliers, and the DC transmission network. -/
def IsStaticCompetitiveEquilibrium {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ) : Prop :=
  IsFeasibleStaticLP G x ∧
  (∀ j d_val, 0 ≤ d_val → d_val ≤ G.capD j →
    (G.bidPriceD j - π (G.consumerNode j)) * d_val ≤ consumerProfit G π x.d j) ∧
  (∀ i p_val, 0 ≤ p_val → p_val ≤ G.capP i →
    (π (G.supplierNode i) - G.bidPriceP i) * p_val ≤ supplierProfit G π x.p i) ∧
  (∀ (f' : DirEdge L → ℝ) (θ' : N → ℝ),
    (∀ l, f' (l, true) - f' (l, false) = G.susceptance l * (θ' (G.snd l) - θ' (G.recNode l))) →
    (∀ l, -G.angleLimit l ≤ θ' (G.recNode l) - θ' (G.snd l) ∧
      θ' (G.recNode l) - θ' (G.snd l) ≤ G.angleLimit l) →
    (∀ k, 0 ≤ f' k) → (∑ k, dirEdgeProfit G π f' k) ≤ ∑ k, dirEdgeProfit G π x.f k)

@[simp, grind =]
lemma isStaticCompetitiveEquilibrium_iff {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ) :
    IsStaticCompetitiveEquilibrium G x π ↔ IsFeasibleStaticLP G x ∧
      (∀ j d_val, 0 ≤ d_val → d_val ≤ G.capD j →
        (G.bidPriceD j - π (G.consumerNode j)) * d_val ≤ consumerProfit G π x.d j) ∧
      (∀ i p_val, 0 ≤ p_val → p_val ≤ G.capP i →
        (π (G.supplierNode i) - G.bidPriceP i) * p_val ≤ supplierProfit G π x.p i) ∧
      (∀ (f' : DirEdge L → ℝ) (θ' : N → ℝ),
        (∀ l, f' (l, true) - f' (l, false) =
          G.susceptance l * (θ' (G.snd l) - θ' (G.recNode l))) →
        (∀ l, -G.angleLimit l ≤ θ' (G.recNode l) - θ' (G.snd l) ∧
          θ' (G.recNode l) - θ' (G.snd l) ≤ G.angleLimit l) →
        (∀ k, 0 ≤ f' k) → (∑ k, dirEdgeProfit G π f' k) ≤ ∑ k, dirEdgeProfit G π x.f k) := by rfl

/-- Every static competitive equilibrium allocation solves the directed-edge primal LP. -/
theorem isOptimalStaticLP_of_competitiveEquilibrium {N S D L : Type*} [Finite N] [Fintype S]
    [Fintype D] [Fintype L] [DecidableEq N] {G : StaticGrid N S D L}
    {x : StaticLPSol N S D L} {π : N → ℝ} (hce : IsStaticCompetitiveEquilibrium G x π) :
    IsOptimalStaticLP G x := by
  cases nonempty_fintype N
  rcases hce with ⟨hx, hd, hp, hf⟩
  refine ⟨hx, fun y hy => ?_⟩
  rw [← staticLagrangian_eq_obj_of_balance G x π hx.balance,
    ← staticLagrangian_eq_obj_of_balance G y π hy.balance,
    staticLagrangian_eq_neg_sum_profits, staticLagrangian_eq_neg_sum_profits]
  have hd_le : (∑ j, consumerProfit G π y.d j) ≤ ∑ j, consumerProfit G π x.d j :=
    Finset.sum_le_sum fun j _ => by
      rw [consumerProfit_def]; exact hd j (y.d j) (hy.d_nonneg j) (hy.d_le j)
  have hp_le : (∑ i, supplierProfit G π y.p i) ≤ ∑ i, supplierProfit G π x.p i :=
    Finset.sum_le_sum fun i _ => by
      rw [supplierProfit_def]; exact hp i (y.p i) (hy.p_nonneg i) (hy.p_le i)
  have hf_le := hf y.f y.θ hy.kvl (fun l => ⟨hy.angle_lower l, hy.angle_upper l⟩) hy.f_nonneg
  linarith

/-- Inner-feasible box and DC power flow domain `d \in \mathcal{C}_d, p \in \mathcal{C}_p,
f \in \mathcal{F}` for the static DC dual problem. -/
def IsStaticInnerFeasible {N S D L : Type*} (G : StaticGrid N S D L)
    (x : StaticLPSol N S D L) : Prop :=
  (∀ l, x.f (l, true) - x.f (l, false) = G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))) ∧
  (∀ j, 0 ≤ x.d j ∧ x.d j ≤ G.capD j) ∧
  (∀ i, 0 ≤ x.p i ∧ x.p i ≤ G.capP i) ∧
  (∀ l, -G.angleLimit l ≤ x.θ (G.recNode l) - x.θ (G.snd l) ∧
    x.θ (G.recNode l) - x.θ (G.snd l) ≤ G.angleLimit l) ∧
  (∀ k, 0 ≤ x.f k)

@[simp, grind =]
lemma isStaticInnerFeasible_iff {N S D L : Type*} (G : StaticGrid N S D L)
    (x : StaticLPSol N S D L) :
    IsStaticInnerFeasible G x ↔
      (∀ l, x.f (l, true) - x.f (l, false) =
        G.susceptance l * (x.θ (G.snd l) - x.θ (G.recNode l))) ∧
      (∀ j, 0 ≤ x.d j ∧ x.d j ≤ G.capD j) ∧
      (∀ i, 0 ≤ x.p i ∧ x.p i ≤ G.capP i) ∧
      (∀ l, -G.angleLimit l ≤ x.θ (G.recNode l) - x.θ (G.snd l) ∧
        x.θ (G.recNode l) - x.θ (G.snd l) ≤ G.angleLimit l) ∧
      (∀ k, 0 ≤ x.f k) := by rfl

section SpatialEmbedding

private def toSpatialMarket {N S D L : Type*} [Fintype D]
    (G : StaticGrid N S D L) : SpaceTimeMarket N Unit S D L :=
  SpaceTimeMarket.ofSpatial G.supplierNode G.bidPriceP G.capP G.consumerNode G.bidPriceD G.capD
    G.snd G.recNode G.susceptance G.bidPriceF G.angleLimit (fun _ => (∑ j, max (G.capD j) 0) + 1)

private def toSTSol {N S D L : Type*} (x : StaticLPSol N S D L) :
    STPrimalSol N Unit S D L Empty :=
  ⟨fun j _ => x.d j, fun i _ => x.p i, fun k _ => x.f k, fun n _ => x.θ n, Empty.elim⟩

private def ofSTSol {N S D L : Type*} (z : STPrimalSol N Unit S D L Empty) :
    StaticLPSol N S D L :=
  ⟨fun j => z.d j (), fun i => z.p i (), fun k => z.f k (), fun n => z.θ n ()⟩

private lemma toSTSol_ofSTSol {N S D L : Type*} (z : STPrimalSol N Unit S D L Empty) :
    toSTSol (ofSTSol z) = z := by
  ext j t
  · cases t; rfl
  · cases t; rfl
  · cases t; rfl
  · cases t; rfl
  · exact Empty.elim ‹Empty›

private lemma stDirRec_toSpatialMarket {N S D L : Type*} [Fintype D]
    (G : StaticGrid N S D L) (k : DirEdge L) :
    stDirRec (toSpatialMarket G) k = dirRec G k := by
  rcases k with ⟨l, b⟩
  cases b <;> simp [toSpatialMarket]

private lemma stDirSnd_toSpatialMarket {N S D L : Type*} [Fintype D]
    (G : StaticGrid N S D L) (k : DirEdge L) :
    stDirSnd (toSpatialMarket G) k = dirSnd G k := by
  rcases k with ⟨l, b⟩
  cases b <;> simp [toSpatialMarket]

private lemma withdrawn_lt_compCap {N S D L : Type*} [Fintype D] [DecidableEq N]
    (G : StaticGrid N S D L) {z : STPrimalSol N Unit S D L Empty}
    (hd0 : ∀ j, 0 ≤ z.d j ()) (hdle : ∀ j, z.d j () ≤ G.capD j) (n : N) :
    withdrawnLoad (toSpatialMarket G) Empty.elim z n () < (toSpatialMarket G).compCap n () := by
  rw [withdrawnLoad_def]
  simp only [toSpatialMarket, SpaceTimeMarket.ofSpatial_consumerNode,
    SpaceTimeMarket.ofSpatial_compCap, Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty,
    add_zero, sub_zero]
  have h1 : (∑ j with G.consumerNode j = n, z.d j ()) ≤ ∑ j, z.d j () :=
    Finset.sum_le_univ_sum_of_nonneg hd0
  have h2 : (∑ j, z.d j ()) ≤ ∑ j, max (G.capD j) 0 :=
    Finset.sum_le_sum fun j _ => (hdle j).trans (le_max_left _ _)
  linarith

private lemma isStaticInnerFeasible_iff_st {N S D L : Type*} [Fintype D]
    (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    IsSTInnerFeasible (toSpatialMarket G) Empty.elim (toSTSol x) ↔ IsStaticInnerFeasible G x := by
  rw [isSTInnerFeasible_iff, isStaticInnerFeasible_iff]
  constructor
  · rintro ⟨hkvl, hd, hp, ha, _, hf⟩
    exact ⟨fun l => by simpa [toSpatialMarket, toSTSol] using hkvl l (),
      fun j => by simpa [toSpatialMarket, toSTSol] using hd j (),
      fun i => by simpa [toSpatialMarket, toSTSol] using hp i (),
      fun l => by simpa [toSpatialMarket, toSTSol] using ha l (),
      fun k => by simpa [toSTSol] using hf k ()⟩
  · rintro ⟨hkvl, hd, hp, ha, hf⟩
    refine ⟨fun l t => ?_, fun j t => ?_, fun i t => ?_, fun l t => ?_,
      fun v => Empty.elim v, fun k t => ?_⟩ <;> cases t
    · simpa [toSpatialMarket, toSTSol] using hkvl l
    · simpa [toSpatialMarket, toSTSol] using hd j
    · simpa [toSpatialMarket, toSTSol] using hp i
    · simpa [toSpatialMarket, toSTSol] using ha l
    · simpa [toSTSol] using hf k

private lemma isFeasibleStaticLP_iff_st {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    IsSTPrimalFeasible (toSpatialMarket G) Empty.elim Empty.elim (toSTSol x) ↔
      IsFeasibleStaticLP G x := by
  rw [isSTPrimalFeasible_iff]
  constructor
  · rintro ⟨hbal, hkvl, _, hd, hp, ha, _, hf⟩
    refine ⟨fun n => ?_, fun l => by simpa [toSpatialMarket, toSTSol] using hkvl l (),
      fun j => (by simpa [toSpatialMarket, toSTSol] using hd j () : _ ∧ _).1,
      fun j => (by simpa [toSpatialMarket, toSTSol] using hd j () : _ ∧ _).2,
      fun i => (by simpa [toSpatialMarket, toSTSol] using hp i () : _ ∧ _).1,
      fun i => (by simpa [toSpatialMarket, toSTSol] using hp i () : _ ∧ _).2,
      fun l => (by simpa [toSpatialMarket, toSTSol] using ha l () : _ ∧ _).1,
      fun l => (by simpa [toSpatialMarket, toSTSol] using ha l () : _ ∧ _).2,
      fun k => by simpa [toSTSol] using hf k ()⟩
    have hb := hbal n ()
    simp only [stDirRec_toSpatialMarket, stDirSnd_toSpatialMarket] at hb
    simp only [toSpatialMarket, toSTSol, SpaceTimeMarket.ofSpatial_supplierNode,
      SpaceTimeMarket.ofSpatial_consumerNode, Finset.univ_eq_empty, Finset.filter_empty,
      Finset.sum_empty, add_zero] at hb
    exact hb
  · intro hx
    refine ⟨fun n t => ?_, fun l t => ?_, fun n t => ?_, fun j t => ?_, fun i t => ?_,
      fun l t => ?_, fun v => Empty.elim v, fun k t => ?_⟩ <;> cases t
    · simp only [stDirRec_toSpatialMarket, stDirSnd_toSpatialMarket]
      simp only [toSpatialMarket, toSTSol, SpaceTimeMarket.ofSpatial_supplierNode,
        SpaceTimeMarket.ofSpatial_consumerNode, Finset.univ_eq_empty, Finset.filter_empty,
        Finset.sum_empty, add_zero]
      exact hx.balance n
    · simpa [toSpatialMarket, toSTSol] using hx.kvl l
    · refine ⟨?_, (withdrawn_lt_compCap G (z := toSTSol x) hx.d_nonneg hx.d_le n).le⟩
      rw [withdrawnLoad_def]
      simpa [toSpatialMarket, toSTSol] using Finset.sum_nonneg fun j _ => hx.d_nonneg j
    · simpa [toSpatialMarket, toSTSol] using And.intro (hx.d_nonneg j) (hx.d_le j)
    · simpa [toSpatialMarket, toSTSol] using And.intro (hx.p_nonneg i) (hx.p_le i)
    · simpa [toSpatialMarket, toSTSol] using And.intro (hx.angle_lower l) (hx.angle_upper l)
    · simpa [toSTSol] using hx.f_nonneg k

private lemma stPrimalObj_toSTSol {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    (G : StaticGrid N S D L) (x : StaticLPSol N S D L) :
    stPrimalObj (toSpatialMarket G) Empty.elim (toSTSol x) = staticLPObj G x := by
  rw [stPrimalObj_def, staticLPObj_def]
  simp [toSpatialMarket, toSTSol, stDirBidPrice_apply, dirBidPrice_apply]

private lemma stLagrangian_toSTSol {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D]
    [Fintype L] [DecidableEq N] (G : StaticGrid N S D L) (x : StaticLPSol N S D L) (π : N → ℝ) :
    stLagrangian (toSpatialMarket G) Empty.elim (toSTSol x)
      ⟨fun n _ => π n, 0, 0⟩ = staticLagrangian G x π := by
  rw [stLagrangian_def, staticLagrangian_def, stPrimalObj_toSTSol]
  simp only [stDirRec_toSpatialMarket, stDirSnd_toSpatialMarket]
  simp only [Fintype.sum_unique, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, sub_zero,
    toSpatialMarket, toSTSol, SpaceTimeMarket.ofSpatial_supplierNode,
    SpaceTimeMarket.ofSpatial_consumerNode, Finset.univ_eq_empty, Finset.filter_empty,
    Finset.sum_empty]

private lemma staticCE_of_stCE {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] (G : StaticGrid N S D L) {x : StaticLPSol N S D L}
    {y : STDualSol N Unit}
    (hce : IsSTCompetitiveEquilibrium (toSpatialMarket G) Empty.elim Empty.elim (toSTSol x) y) :
    IsStaticCompetitiveEquilibrium G x (fun n => y.π n ()) := by
  have hx : IsFeasibleStaticLP G x := (isFeasibleStaticLP_iff_st G x).mp
    ((isSTCompetitiveEquilibrium_iff _ _ _ _ _).mp hce).1
  rw [isSTCompetitiveEquilibrium_iff, isSTDualFeasible_iff] at hce
  rcases hce with ⟨_, ⟨_, hωl0⟩, hp, hd, _, hf, hωu_cs, hωl_cs⟩
  have hωu_eq : ∀ n, y.ωu n () = 0 := fun n => by
    have hlt := withdrawn_lt_compCap G (z := toSTSol x) hx.d_nonneg hx.d_le n
    exact (mul_eq_zero.mp (hωu_cs n ())).resolve_right (sub_ne_zero.mpr hlt.ne')
  refine ⟨hx, fun j d_val hd0 hdcap => ?_, fun i p_val hp0 hpcap => ?_,
    fun f' θ' hkvl hang hf0 => ?_⟩
  · set n := G.consumerNode j
    have hpi : y.piHat n () = y.π n () - y.ωl n () := by
      rw [STDualSol.piHat_apply, hωu_eq n, add_zero]
    have hcs := hωl_cs n ()
    rw [withdrawnLoad_def] at hcs
    simp only [toSpatialMarket, toSTSol, SpaceTimeMarket.ofSpatial_consumerNode,
      Finset.univ_eq_empty, Finset.filter_empty, Finset.sum_empty, add_zero, sub_zero] at hcs
    have hxd_le : x.d j ≤ ∑ j' with G.consumerNode j' = n, x.d j' :=
      Finset.single_le_sum (fun j' _ => hx.d_nonneg j')
        (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
    have hωl_xd : y.ωl n () * x.d j = 0 := le_antisymm
      ((mul_le_mul_of_nonneg_left hxd_le (hωl0 n ())).trans_eq hcs)
      (mul_nonneg (hωl0 n ()) (hx.d_nonneg j))
    have hd_j := hd j () d_val hd0 (by simpa [toSpatialMarket] using hdcap)
    rw [stConsumerProfit_def] at hd_j
    rw [consumerProfit_def]
    simp only [toSpatialMarket, toSTSol, SpaceTimeMarket.ofSpatial_bidPriceD,
      SpaceTimeMarket.ofSpatial_consumerNode] at hd_j
    have hωl_dval : 0 ≤ y.ωl n () * d_val := mul_nonneg (hωl0 n ()) hd0
    rw [show y.piHat (G.consumerNode j) () = y.π n () - y.ωl n () from hpi] at hd_j
    linarith
  · have hp_i := hp i () p_val hp0 (by simpa [toSpatialMarket] using hpcap)
    simpa [stSupplierProfit_def, supplierProfit_def, toSpatialMarket, toSTSol] using hp_i
  · have hf_t := hf () f' θ' (by simpa [toSpatialMarket] using hkvl)
      (by simpa [toSpatialMarket] using hang) hf0
    simp_rw [stDirEdgeProfit_def, stDirRec_toSpatialMarket, stDirSnd_toSpatialMarket,
      stDirBidPrice_apply] at hf_t
    simpa [dirEdgeProfit_def, dirBidPrice_apply, toSpatialMarket, toSTSol] using hf_t

end SpatialEmbedding

/-- Closed-form Lagrange dual function `\mathcal{D}(\pi)` for the static DC directed-edge LP
market clearing problem. -/
noncomputable def staticDualFun {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D] [Fintype L]
    (G : StaticGrid N S D L) (π : N → ℝ) : ℝ :=
  stDualFun (toSpatialMarket G) Empty.elim Empty.elim ⟨fun n _ => π n, 0, 0⟩

/-- Dual optimality predicate (maximizing `staticDualFun` over nodal prices). -/
def IsStaticDualOptimal {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D] [Fintype L]
    (G : StaticGrid N S D L) (πstar : N → ℝ) : Prop :=
  ∀ π : N → ℝ, staticDualFun G π ≤ staticDualFun G πstar

/-- Equivalence of `staticDualFun G π` with the Lagrangian infimum over
`IsStaticInnerFeasible G x`. -/
theorem staticDualFun_eq_sInf {N S D L : Type*} [Fintype N] [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] {G : StaticGrid N S D L} (hG : G.Nonneg) (π : N → ℝ) :
    staticDualFun G π =
      sInf ((fun x => staticLagrangian G x π) '' {x | IsStaticInnerFeasible G x}) := by
  rcases (StaticGrid.nonneg_iff G).mp hG with ⟨hbpP, hcapP, hbpD, hcapD, hB, hbpF, hang⟩
  have hM : (toSpatialMarket G).Nonneg := by
    rw [toSpatialMarket, SpaceTimeMarket.nonneg_ofSpatial_iff]
    refine ⟨hbpP, hcapP, hbpD, hcapD, hB, hbpF, hang, fun _ => ?_⟩
    have hsum : 0 ≤ ∑ j, max (G.capD j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  rw [staticDualFun, stDualFun_eq_sInf_stLagrangian (toSpatialMarket G) Empty.elim Empty.elim hM
    (fun v => Empty.elim v)]
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [← toSTSol_ofSTSol z] at hz ⊢
    rw [stLagrangian_toSTSol]
    exact ⟨ofSTSol z, (isStaticInnerFeasible_iff_st G (ofSTSol z)).mp hz, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨toSTSol x, (isStaticInnerFeasible_iff_st G x).mpr hx, stLagrangian_toSTSol G x π⟩

/-- **Unconditional existence of competitive equilibrium prices from LP optimality**: for any
optimal allocation `x` of `IsOptimalStaticLP G` with nonnegative transmission bid prices, there
exist nodal prices `\pi` forming a competitive equilibrium `(x, \pi)`. -/
theorem exists_staticCompetitiveEquilibrium_of_isOptimalStaticLP {N S D L : Type*}
    [Finite N] [Fintype S] [Fintype D] [Fintype L] [DecidableEq N]
    {G : StaticGrid N S D L} (hbpF : ∀ l, 0 ≤ G.bidPriceF l)
    {x : StaticLPSol N S D L} (hx : IsOptimalStaticLP G x) :
    ∃ π : N → ℝ, IsStaticCompetitiveEquilibrium G x π := by
  have hxST : IsSTPrimalOptimal (toSpatialMarket G) Empty.elim Empty.elim (toSTSol x) := by
    rw [isSTPrimalOptimal_iff]
    refine ⟨(isFeasibleStaticLP_iff_st G x).mpr hx.1, fun z hz => ?_⟩
    rw [← toSTSol_ofSTSol z] at hz ⊢
    rw [stPrimalObj_toSTSol, stPrimalObj_toSTSol]
    exact hx.2 (ofSTSol z) ((isFeasibleStaticLP_iff_st G (ofSTSol z)).mp hz)
  obtain ⟨y, hce⟩ := exists_stCompetitiveEquilibrium_of_isSTPrimalOptimal
    (toSpatialMarket G) Empty.elim Empty.elim
    (fun l _ => by simpa [toSpatialMarket] using hbpF l) hxST
  exact ⟨fun n => y.π n (), staticCE_of_stCE G hce⟩

/-- **Strong LP duality for static DC market clearing**: for any optimal allocation `x` of
`IsOptimalStaticLP G` on a nonnegative grid, there exists a dual maximizer `\pi` of
`staticDualFun` forming a competitive equilibrium `(x, \pi)` with
`staticDualFun G π = staticLPObj G x`. -/
theorem exists_isStaticDualOptimal_of_isOptimalStaticLP {N S D L : Type*}
    [Fintype N] [Fintype S] [Fintype D] [Fintype L] [DecidableEq N]
    {G : StaticGrid N S D L} (hG : G.Nonneg)
    {x : StaticLPSol N S D L} (hx : IsOptimalStaticLP G x) :
    ∃ π : N → ℝ, IsStaticDualOptimal G π ∧ IsStaticCompetitiveEquilibrium G x π ∧
      staticDualFun G π = staticLPObj G x := by
  rcases (StaticGrid.nonneg_iff G).mp hG with ⟨_, _, _, _, _, hbpF, _⟩
  obtain ⟨π, hce⟩ := exists_staticCompetitiveEquilibrium_of_isOptimalStaticLP hbpF hx
  have hle_all : ∀ π' : N → ℝ, staticDualFun G π' ≤ staticLPObj G x := fun π' => by
    rw [staticDualFun_eq_sInf hG π', ← staticLagrangian_eq_obj_of_balance G x π' hx.1.balance]
    have hbdd :
        BddBelow ((fun z => staticLagrangian G z π') '' {z | IsStaticInnerFeasible G z}) := by
      refine ⟨staticDualFun G π', ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      dsimp only
      rw [staticDualFun, ← stLagrangian_toSTSol]
      exact stDualFun_le_stLagrangian (toSpatialMarket G) Empty.elim Empty.elim
        (fun l _ => by simpa [toSpatialMarket] using hbpF l)
        ((isStaticInnerFeasible_iff_st G z).mpr hz) _
    exact csInf_le hbdd ⟨x, ⟨hx.1.kvl, fun j => ⟨hx.1.d_nonneg j, hx.1.d_le j⟩,
      fun i => ⟨hx.1.p_nonneg i, hx.1.p_le i⟩,
      fun l => ⟨hx.1.angle_lower l, hx.1.angle_upper l⟩, hx.1.f_nonneg⟩, rfl⟩
  have hge : staticLPObj G x ≤ staticDualFun G π := by
    rw [staticDualFun_eq_sInf hG π]
    let h0 : StaticLPSol N S D L := ⟨0, 0, 0, 0⟩
    rcases (StaticGrid.nonneg_iff G).mp hG with ⟨_, hcapP, _, hcapD, _, _, hang⟩
    have hne : ((fun z => staticLagrangian G z π) '' {z | IsStaticInnerFeasible G z}).Nonempty :=
      ⟨staticLagrangian G h0 π, h0, ⟨fun _ => by simp [h0], fun j => ⟨le_rfl, hcapD j⟩,
        fun i => ⟨le_rfl, hcapP i⟩,
        fun l => ⟨by simpa [h0] using neg_nonpos.mpr (hang l), by simpa [h0] using hang l⟩,
        fun _ => le_rfl⟩, rfl⟩
    refine le_csInf hne ?_
    rintro _ ⟨z, hz, rfl⟩
    dsimp only
    rw [← staticLagrangian_eq_obj_of_balance G x π hx.1.balance,
      staticLagrangian_eq_neg_sum_profits, staticLagrangian_eq_neg_sum_profits]
    rcases hce with ⟨_, hd, hp, hf⟩
    rcases (isStaticInnerFeasible_iff G z).mp hz with ⟨hkvl, hzd, hzp, hza, hzf⟩
    have hd_le : (∑ j, consumerProfit G π z.d j) ≤ ∑ j, consumerProfit G π x.d j :=
      Finset.sum_le_sum fun j _ => by
        rw [consumerProfit_def]; exact hd j (z.d j) (hzd j).1 (hzd j).2
    have hp_le : (∑ i, supplierProfit G π z.p i) ≤ ∑ i, supplierProfit G π x.p i :=
      Finset.sum_le_sum fun i _ => by
        rw [supplierProfit_def]; exact hp i (z.p i) (hzp i).1 (hzp i).2
    have hf_le := hf z.f z.θ hkvl hza hzf
    linarith
  have heq : staticDualFun G π = staticLPObj G x := le_antisymm (hle_all π) hge
  exact ⟨π, fun π' => (hle_all π').trans_eq heq.symm, hce, heq⟩

/-- **Unconditional existence of primal optimal allocation and competitive equilibrium** for any
nonnegative static grid `G.Nonneg`. -/
theorem exists_staticCompetitiveEquilibrium_of_nonneg {N S D L : Type*}
    [Finite N] [Fintype S] [Fintype D] [Fintype L] [DecidableEq N]
    {G : StaticGrid N S D L} (hG : G.Nonneg) :
    ∃ (x : StaticLPSol N S D L) (π : N → ℝ),
      IsOptimalStaticLP G x ∧ IsStaticCompetitiveEquilibrium G x π := by
  rcases (StaticGrid.nonneg_iff G).mp hG with ⟨hbpP, hcapP, hbpD, hcapD, hB, hbpF, hang⟩
  have hM : (toSpatialMarket G).Nonneg := by
    rw [toSpatialMarket, SpaceTimeMarket.nonneg_ofSpatial_iff]
    refine ⟨hbpP, hcapP, hbpD, hcapD, hB, hbpF, hang, fun _ => ?_⟩
    have hsum : 0 ≤ ∑ j, max (G.capD j) 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
    linarith
  obtain ⟨z, y, hce⟩ := exists_stCompetitiveEquilibrium_of_nonneg
    (toSpatialMarket G) Empty.elim Empty.elim hM (fun v => Empty.elim v)
  rw [← toSTSol_ofSTSol z] at hce
  have hceStatic := staticCE_of_stCE G hce
  exact ⟨ofSTSol z, fun n => y.π n (), isOptimalStaticLP_of_competitiveEquilibrium hceStatic,
    hceStatic⟩

/-- Static cost recovery: at any competitive equilibrium `(x, \pi)` of a nonnegative grid, every
consumer, every supplier, and the aggregated transmission network earn nonnegative profit. -/
theorem static_cost_recovery {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] {G : StaticGrid N S D L} (hG : G.Nonneg)
    {x : StaticLPSol N S D L} {π : N → ℝ} (hce : IsStaticCompetitiveEquilibrium G x π) :
    (∀ j, 0 ≤ consumerProfit G π x.d j) ∧ (∀ i, 0 ≤ supplierProfit G π x.p i) ∧
    (0 ≤ ∑ k, dirEdgeProfit G π x.f k) := by
  rcases (StaticGrid.nonneg_iff G).mp hG with ⟨_, hcapP, _, hcapD, _, _, hang⟩
  rcases hce with ⟨_, hd, hp, hf⟩
  refine ⟨fun j => by simpa using hd j 0 le_rfl (hcapD j),
    fun i => by simpa using hp i 0 le_rfl (hcapP i), ?_⟩
  simpa [dirEdgeProfit_def] using hf 0 0 (fun _ => by simp)
    (fun l => ⟨by simpa using neg_nonpos.mpr (hang l), by simpa using hang l⟩) (fun _ => le_rfl)

/-- Static cleared price bounds: at any competitive equilibrium `(x, \pi)` of a nonnegative grid,
cleared suppliers satisfy `\alpha^p_i \le \pi_{n(i)}` and cleared consumers satisfy
`\pi_{n(j)} \le \alpha^d_j`. -/
theorem static_cleared_price_bounds {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]
    [DecidableEq N] {G : StaticGrid N S D L} (hG : G.Nonneg)
    {x : StaticLPSol N S D L} {π : N → ℝ} (hce : IsStaticCompetitiveEquilibrium G x π) :
    (∀ i, 0 < x.p i → G.bidPriceP i ≤ π (G.supplierNode i)) ∧
    (∀ j, 0 < x.d j → π (G.consumerNode j) ≤ G.bidPriceD j) := by
  rcases static_cost_recovery hG hce with ⟨hd, hp, _⟩
  exact ⟨fun i hip => by have h := hp i; rw [supplierProfit_def] at h; nlinarith,
    fun j hjd => by have h := hd j; rw [consumerProfit_def] at h; nlinarith⟩

/-- **3-node KVL loop-flow counterexample to individual line cost recovery**: there exist a
nonnegative 3-node triangle `StaticGrid (Fin 3) (Fin 1) (Fin 1) (Fin 3)` and competitive
equilibrium `(x, \pi)` such that line `2` carries forced loop flow with strictly negative
`lineProfit` and `dirEdgeProfit`. -/
theorem exists_counterexample_static_lineProfit_neg :
    ∃ (G : StaticGrid (Fin 3) (Fin 1) (Fin 1) (Fin 3))
      (x : StaticLPSol (Fin 3) (Fin 1) (Fin 1) (Fin 3)) (π : Fin 3 → ℝ),
      G.Nonneg ∧ IsOptimalStaticLP G x ∧ IsStaticCompetitiveEquilibrium G x π ∧
      ∃ l : Fin 3, lineProfit G π (toStaticNonsmooth x).f l < 0 ∧
        dirEdgeProfit G π x.f (l, true) < 0 := by
  let G : StaticGrid (Fin 3) (Fin 1) (Fin 1) (Fin 3) :=
    ⟨fun _ => 0, fun _ => 0, fun _ => 10, fun _ => 2, fun _ => 12, fun _ => 3,
     ![0, 0, 1], ![1, 2, 2], ![1, 1, 1], ![0, 0, 3], ![1, 2, 2]⟩
  let x : StaticLPSol (Fin 3) (Fin 1) (Fin 1) (Fin 3) :=
    ⟨fun _ => 3, fun _ => 3, fun k => if k.2 then (![1, 2, 1] : Fin 3 → ℝ) k.1 else 0,
     ![0, -1, -2]⟩
  let π : Fin 3 → ℝ := ![0, 10, 8]
  have hG : G.Nonneg := by
    rw [StaticGrid.nonneg_iff]
    refine ⟨fun i => by fin_cases i; norm_num [G], fun i => by fin_cases i; norm_num [G],
      fun j => by fin_cases j; norm_num [G], fun j => by fin_cases j; norm_num [G],
      fun l => by fin_cases l <;> norm_num [G], fun l => by fin_cases l <;> norm_num [G],
      fun l => by fin_cases l <;> norm_num [G]⟩
  have hx : IsFeasibleStaticLP G x := by
    refine ⟨?_, fun l => by fin_cases l <;> norm_num [G, x],
      fun j => by fin_cases j; norm_num [x], fun j => by fin_cases j; norm_num [G, x],
      fun i => by fin_cases i; norm_num [x], fun i => by fin_cases i; norm_num [G, x],
      fun l => by fin_cases l <;> norm_num [G, x], fun l => by fin_cases l <;> norm_num [G, x],
      fun ⟨l, b⟩ => by fin_cases l <;> cases b <;> norm_num [x]⟩
    intro n; simp_rw [Finset.sum_filter, Fintype.sum_prod_type]
    fin_cases n <;>
      simp [Fin.sum_univ_three, G, x, dirRec, dirSnd] <;>
      norm_num
  have hce : IsStaticCompetitiveEquilibrium G x π := by
    refine ⟨hx, fun j d_val _ hdcap => ?_, fun i p_val _ _ => ?_, fun f' θ' hkvl hang hf0 => ?_⟩
    · fin_cases j; simp only [consumerProfit_def, G, x, π] at hdcap ⊢
      norm_num at hdcap ⊢; linarith
    · fin_cases i; simp only [supplierProfit_def, G, x, π]; norm_num
    · have hk0 := hkvl 0; have hk1 := hkvl 1; have hk2 := hkvl 2
      have ha0 := (hang 0).1; have ha1 := (hang 1).1; have hf2f := hf0 (2, false)
      dsimp only [G] at hk0 hk1 hk2 ha0 ha1
      norm_num at hk0 hk1 hk2 ha0 ha1
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_three, Fintype.sum_bool, dirEdgeProfit_def, dirRec, dirSnd,
        dirBidPrice, G, x, π]
      norm_num; linarith
  refine ⟨G, x, π, hG, isOptimalStaticLP_of_competitiveEquilibrium hce, hce, 2, ?_, ?_⟩
  · simp [lineProfit_def, G, x, π]; norm_num
  · simp [dirEdgeProfit_def, dirRec, dirSnd, dirBidPrice, G, x, π]; norm_num

/-! ### 4. Transmission Capacity Sensitivity without DC Constraints -/

/-- Box-constrained inner feasibility `d \in \mathcal{C}_d, p \in \mathcal{C}_p,
f \in \mathcal{C}_f` for the DC-free clearing model. -/
def IsFeasibleStaticNoDC {N S D L : Type*} (G : StaticGrid N S D L)
    (fbar : DirEdge L → ℝ) (x : StaticLPSol N S D L) : Prop :=
  (∀ j, 0 ≤ x.d j ∧ x.d j ≤ G.capD j) ∧
  (∀ i, 0 ≤ x.p i ∧ x.p i ≤ G.capP i) ∧
  (∀ k, 0 ≤ x.f k ∧ x.f k ≤ fbar k)

section NoDCSensitivity
variable {N S D L : Type*} [Fintype S] [Fintype D] [Fintype L]

/-- Closed-form Lagrangian dual function without DC power flow constraints. -/
def staticDualNoDC (G : StaticGrid N S D L) (fbar : DirEdge L → ℝ) (π : N → ℝ) : ℝ :=
  -(∑ j, max (G.bidPriceD j - π (G.consumerNode j)) 0 * G.capD j) -
    (∑ i, max (π (G.supplierNode i) - G.bidPriceP i) 0 * G.capP i) -
    (∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar k)

lemma staticDualNoDC_def (G : StaticGrid N S D L) (fbar : DirEdge L → ℝ) (π : N → ℝ) :
    staticDualNoDC G fbar π =
      -(∑ j, max (G.bidPriceD j - π (G.consumerNode j)) 0 * G.capD j) -
        (∑ i, max (π (G.supplierNode i) - G.bidPriceP i) 0 * G.capP i) -
        (∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar k) := by rfl

private lemma mul_le_max_zero_mul_nodc {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    a * z ≤ max a 0 * u := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]; exact mul_nonpos_of_nonpos_of_nonneg ha hz0
  · rw [max_eq_left ha]; exact mul_le_mul_of_nonneg_left hzu ha

/-- Equivalence of `staticDualNoDC` with the separable inner minimization of `staticLagrangian`
over `d \in \mathcal{C}_d, p \in \mathcal{C}_p, f \in \mathcal{C}_f`. -/
theorem staticDualNoDC_eq_sInf [Fintype N] [DecidableEq N] (G : StaticGrid N S D L)
    (fbar : DirEdge L → ℝ) (hd0 : ∀ j, 0 ≤ G.capD j) (hp0 : ∀ i, 0 ≤ G.capP i)
    (hf0 : ∀ k, 0 ≤ fbar k) (π : N → ℝ) :
    staticDualNoDC G fbar π =
      sInf ((fun x => staticLagrangian G x π) '' {x | IsFeasibleStaticNoDC G fbar x}) := by
  classical
  let xStar : StaticLPSol N S D L :=
    ⟨fun j => if 0 ≤ G.bidPriceD j - π (G.consumerNode j) then G.capD j else 0,
     fun i => if 0 ≤ π (G.supplierNode i) - G.bidPriceP i then G.capP i else 0,
     fun k => if 0 ≤ π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k then fbar k else 0,
     0⟩
  have hxStar : IsFeasibleStaticNoDC G fbar xStar :=
    ⟨fun j => by dsimp [xStar]; split_ifs <;> simp [hd0 j],
     fun i => by dsimp [xStar]; split_ifs <;> simp [hp0 i],
     fun k => by dsimp [xStar]; split_ifs <;> simp [hf0 k]⟩
  have hle_all : ∀ x, IsFeasibleStaticNoDC G fbar x →
      staticDualNoDC G fbar π ≤ staticLagrangian G x π := fun x ⟨hxd, hxp, hxf⟩ => by
    rw [staticDualNoDC_def, staticLagrangian_eq_neg_sum_profits]
    have hd_le : (∑ j, consumerProfit G π x.d j) ≤
        ∑ j, max (G.bidPriceD j - π (G.consumerNode j)) 0 * G.capD j :=
      Finset.sum_le_sum fun j _ => by
        rw [consumerProfit_def]; exact mul_le_max_zero_mul_nodc (hxd j).1 (hxd j).2
    have hp_le : (∑ i, supplierProfit G π x.p i) ≤
        ∑ i, max (π (G.supplierNode i) - G.bidPriceP i) 0 * G.capP i :=
      Finset.sum_le_sum fun i _ => by
        rw [supplierProfit_def]; exact mul_le_max_zero_mul_nodc (hxp i).1 (hxp i).2
    have hf_le : (∑ k, dirEdgeProfit G π x.f k) ≤
        ∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar k :=
      Finset.sum_le_sum fun k _ => by
        rw [dirEdgeProfit_def]; exact mul_le_max_zero_mul_nodc (hxf k).1 (hxf k).2
    linarith
  have hattain : staticLagrangian G xStar π = staticDualNoDC G fbar π := by
    rw [staticLagrangian_eq_neg_sum_profits, staticDualNoDC_def]
    have hd_eq : (∑ j, consumerProfit G π xStar.d j) =
        ∑ j, max (G.bidPriceD j - π (G.consumerNode j)) 0 * G.capD j :=
      Finset.sum_congr rfl fun j _ => by
        dsimp [xStar]; rw [consumerProfit_def]; split_ifs with h
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), mul_zero, zero_mul]
    have hp_eq : (∑ i, supplierProfit G π xStar.p i) =
        ∑ i, max (π (G.supplierNode i) - G.bidPriceP i) 0 * G.capP i :=
      Finset.sum_congr rfl fun i _ => by
        dsimp [xStar]; rw [supplierProfit_def]; split_ifs with h
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), mul_zero, zero_mul]
    have hf_eq : (∑ k, dirEdgeProfit G π xStar.f k) =
        ∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar k :=
      Finset.sum_congr rfl fun k _ => by
        dsimp [xStar]; rw [dirEdgeProfit_def]; split_ifs with h
        · rw [max_eq_left h]
        · rw [max_eq_right (le_of_not_ge h), mul_zero, zero_mul]
    rw [hd_eq, hp_eq, hf_eq]
  apply le_antisymm
  · refine le_csInf ⟨_, xStar, hxStar, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hle_all x hx
  · rw [← hattain]
    exact csInf_le ⟨staticDualNoDC G fbar π, by rintro _ ⟨x, hx, rfl⟩; exact hle_all x hx⟩
      ⟨xStar, hxStar, rfl⟩

/-- Dual optimality predicate for `staticDualNoDC G fbar`. -/
def IsDualMaximizerNoDC (G : StaticGrid N S D L) (fbar : DirEdge L → ℝ) (πstar : N → ℝ) : Prop :=
  ∀ π, staticDualNoDC G fbar π ≤ staticDualNoDC G fbar πstar

@[simp, grind =]
lemma isDualMaximizerNoDC_iff (G : StaticGrid N S D L) (fbar : DirEdge L → ℝ) (πstar : N → ℝ) :
    IsDualMaximizerNoDC G fbar πstar ↔
      ∀ π, staticDualNoDC G fbar π ≤ staticDualNoDC G fbar πstar := by rfl

private lemma staticDualNoDC_sub_eq (G : StaticGrid N S D L) (fbar fbar' : DirEdge L → ℝ)
    (k₀ : DirEdge L) (hother : ∀ k, k ≠ k₀ → fbar k = fbar' k) (π : N → ℝ) :
    staticDualNoDC G fbar π - staticDualNoDC G fbar' π =
      max (π (dirRec G k₀) - π (dirSnd G k₀) - dirBidPrice G k₀) 0 * (fbar' k₀ - fbar k₀) := by
  classical
  rw [staticDualNoDC_def, staticDualNoDC_def]
  have hdiff : (∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar' k) -
      (∑ k, max (π (dirRec G k) - π (dirSnd G k) - dirBidPrice G k) 0 * fbar k) =
      max (π (dirRec G k₀) - π (dirSnd G k₀) - dirBidPrice G k₀) 0 * (fbar' k₀ - fbar k₀) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k₀, mul_sub]
    · intro k _ hk; rw [hother k hk, sub_self]
    · intro hk0; exact absurd (Finset.mem_univ k₀) hk0
  linarith

/-- **Unconditional positive-part transmission sensitivity**: when expanding capacity of `k₀` from
`fbar k₀` to `fbar' k₀`, positive-part unit profit `max(\Delta_{k₀}(\pi), 0)` is nonincreasing
across arbitrary dual maximizers `\pi^*, \pi'^*`. -/
theorem static_trans_expansion_pos_part_le (G : StaticGrid N S D L)
    (fbar fbar' : DirEdge L → ℝ) (k₀ : DirEdge L) (hlt : fbar k₀ < fbar' k₀)
    (hother : ∀ k, k ≠ k₀ → fbar k = fbar' k) {πstar πstar' : N → ℝ}
    (hmax : IsDualMaximizerNoDC G fbar πstar) (hmax' : IsDualMaximizerNoDC G fbar' πstar') :
    max (πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) - dirBidPrice G k₀) 0 ≤
      max (πstar (dirRec G k₀) - πstar (dirSnd G k₀) - dirBidPrice G k₀) 0 := by
  have hmul : max (πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) - dirBidPrice G k₀) 0 *
      (fbar' k₀ - fbar k₀) ≤
      max (πstar (dirRec G k₀) - πstar (dirSnd G k₀) - dirBidPrice G k₀) 0 *
      (fbar' k₀ - fbar k₀) := by
    linarith [hmax' πstar, hmax πstar', staticDualNoDC_sub_eq G fbar fbar' k₀ hother πstar,
      staticDualNoDC_sub_eq G fbar fbar' k₀ hother πstar']
  exact le_of_mul_le_mul_right hmul (sub_pos.mpr hlt)

/-- Transmission capacity expansion sensitivity (congested case): when expanding capacity of `k₀`
from `fbar k₀` to `fbar' k₀` and `\pi^*` has nonnegative unit profit on `k₀`, every dual maximizer
`\pi'^*` under `fbar'` has weakly smaller price spread across `k₀`. -/
theorem static_trans_expansion_price_diff_le (G : StaticGrid N S D L)
    (fbar fbar' : DirEdge L → ℝ) (k₀ : DirEdge L) (hlt : fbar k₀ < fbar' k₀)
    (hother : ∀ k, k ≠ k₀ → fbar k = fbar' k) {πstar πstar' : N → ℝ}
    (hmax : IsDualMaximizerNoDC G fbar πstar) (hmax' : IsDualMaximizerNoDC G fbar' πstar')
    (hpos : 0 ≤ πstar (dirRec G k₀) - πstar (dirSnd G k₀) - dirBidPrice G k₀) :
    πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) ≤ πstar (dirRec G k₀) - πstar (dirSnd G k₀) := by
  have hm := static_trans_expansion_pos_part_le G fbar fbar' k₀ hlt hother hmax hmax'
  rw [max_eq_left hpos] at hm
  linarith [le_max_left (πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) - dirBidPrice G k₀) 0]

/-- Transmission capacity expansion sensitivity (uncongested case): when `\pi^*` has nonpositive
unit profit on `k₀`, `\pi^*` remains a dual maximizer under `fbar'` and every dual maximizer
`\pi'^*` under `fbar'` has nonpositive unit profit on `k₀`. -/
theorem static_trans_expansion_dual_persists (G : StaticGrid N S D L)
    (fbar fbar' : DirEdge L → ℝ) (k₀ : DirEdge L) (hlt : fbar k₀ < fbar' k₀)
    (hother : ∀ k, k ≠ k₀ → fbar k = fbar' k) {πstar : N → ℝ}
    (hmax : IsDualMaximizerNoDC G fbar πstar)
    (hnonpos : πstar (dirRec G k₀) - πstar (dirSnd G k₀) - dirBidPrice G k₀ ≤ 0) :
    IsDualMaximizerNoDC G fbar' πstar ∧
      ∀ πstar', IsDualMaximizerNoDC G fbar' πstar' →
        πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) ≤ dirBidPrice G k₀ := by
  refine ⟨fun π => ?_, fun πstar' hπstar' => ?_⟩
  · have hd_star := staticDualNoDC_sub_eq G fbar fbar' k₀ hother πstar
    rw [max_eq_right hnonpos, zero_mul] at hd_star
    have hd_pi := staticDualNoDC_sub_eq G fbar fbar' k₀ hother π
    have hnonneg : 0 ≤
        max (π (dirRec G k₀) - π (dirSnd G k₀) - dirBidPrice G k₀) 0 * (fbar' k₀ - fbar k₀) :=
      mul_nonneg (le_max_right _ _) (sub_nonneg.mpr (le_of_lt hlt))
    linarith [hmax π]
  · have hm := static_trans_expansion_pos_part_le G fbar fbar' k₀ hlt hother hmax hπstar'
    rw [max_eq_right hnonpos] at hm
    linarith [le_max_left (πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) - dirBidPrice G k₀) 0]

end NoDCSensitivity

/-- **Dual-degeneracy counterexample to unconditioned raw price-spread monotonicity**: on a
nonnegative 2-bus network without DC constraints satisfying `\bar{f}_k = B_k \bar{\theta}_k`, when
directed edge `k₀ = (0, false)` (`1 \to 0`) is uncongested with strictly negative unit profit
(`\Delta_{k₀}(\pi^*) < 0`) and bus `1` has degenerate optimal prices `\pi_1 \in [10, 20]`,
expanding `fbar k₀` from `1` to `2` admits optimal dual prices `\pi^* = ![5, 20]` and
`\pi'^* = ![5, 10]` with `\pi'^*_{\mathrm{rec}(k₀)} - \pi'^*_{\mathrm{snd}(k₀)} = -5 > -15 =
\pi^*_{\mathrm{rec}(k₀)} - \pi^*_{\mathrm{snd}(k₀)}`. -/
theorem exists_counterexample_static_trans_expansion_neg_profit :
    ∃ (G : StaticGrid (Fin 2) (Fin 2) (Fin 2) (Fin 1))
      (fbar fbar' : DirEdge (Fin 1) → ℝ) (k₀ : DirEdge (Fin 1)) (πstar πstar' : Fin 2 → ℝ),
      G.Nonneg ∧ (∀ k, fbar k = G.susceptance k.1 * G.angleLimit k.1) ∧
      (∀ k, 0 ≤ fbar k) ∧ (∀ k, 0 ≤ fbar' k) ∧
      fbar k₀ < fbar' k₀ ∧ (∀ k, k ≠ k₀ → fbar k = fbar' k) ∧
      IsDualMaximizerNoDC G fbar πstar ∧ IsDualMaximizerNoDC G fbar' πstar' ∧
      πstar (dirRec G k₀) - πstar (dirSnd G k₀) <
        πstar' (dirRec G k₀) - πstar' (dirSnd G k₀) := by
  let G : StaticGrid (Fin 2) (Fin 2) (Fin 2) (Fin 1) :=
    ⟨id, ![5, 10], ![20, 10], id, ![8, 20], ![10, 11],
     fun _ => 0, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩
  let fbar : DirEdge (Fin 1) → ℝ := fun _ => 1
  let fbar' : DirEdge (Fin 1) → ℝ := fun k => if k.2 then 1 else 2
  have hmax_of_interval : ∀ (fb : DirEdge (Fin 1) → ℝ) (c : ℝ), 0 ≤ c →
      (∀ k, fb k = if k.2 then 1 else c) →
      ∀ p₁ : ℝ, 10 ≤ p₁ → p₁ ≤ 20 → IsDualMaximizerNoDC G fb ![5, p₁] := by
    intro fb c hc hfb p₁ hp₁_lo hp₁_hi π
    rw [staticDualNoDC_def, staticDualNoDC_def, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fintype.sum_bool, hfb, dirRec, dirSnd,
      dirBidPrice, G, id_eq, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true]
    have hstar1 : max (20 - p₁) 0 = 20 - p₁ := max_eq_left (by linarith)
    have hstar2 : max (p₁ - 10) 0 = p₁ - 10 := max_eq_left (by linarith)
    have hstar3 : max (5 - p₁ - 1) 0 = 0 := max_eq_right (by linarith)
    have hstar4 : max (p₁ - 5 - 1) 0 = p₁ - 5 - 1 := max_eq_left (by linarith)
    rw [hstar1, hstar2, hstar3, hstar4]
    norm_num
    have h0a : 8 - π 0 ≤ max (8 - π 0) 0 := le_max_left _ 0
    have h0b : π 0 - 5 ≤ max (π 0 - 5) 0 := le_max_left _ 0
    have h0b0 : 0 ≤ max (π 0 - 5) 0 := le_max_right _ 0
    have h1a : 20 - π 1 ≤ max (20 - π 1) 0 := le_max_left _ 0
    have h1b : π 1 - 10 ≤ max (π 1 - 10) 0 := le_max_left _ 0
    have hfwd : π 1 - π 0 - 1 ≤ max (π 1 - π 0 - 1) 0 := le_max_left _ 0
    have hedge : 0 ≤ max (π 0 - π 1 - 1) 0 * c := mul_nonneg (le_max_right _ 0) hc
    linarith
  refine ⟨G, fbar, fbar', (0, false), ![5, 20], ![5, 10], ?_, ?_, ?_, ?_, ?_, ?_,
    hmax_of_interval fbar 1 zero_le_one (fun k => by cases k.2 <;> rfl) 20 (by norm_num) le_rfl,
    hmax_of_interval fbar' 2 zero_le_two (fun _ => rfl) 10 le_rfl (by norm_num), ?_⟩
  · rw [StaticGrid.nonneg_iff]
    refine ⟨fun i => by fin_cases i <;> norm_num [G], fun i => by fin_cases i <;> norm_num [G],
      fun j => by fin_cases j <;> norm_num [G], fun j => by fin_cases j <;> norm_num [G],
      fun _ => by norm_num [G], fun _ => by norm_num [G], fun _ => by norm_num [G]⟩
  · intro _; norm_num [fbar, G]
  · intro _; norm_num [fbar]
  · rintro ⟨l, b⟩; fin_cases l; cases b <;> norm_num [fbar']
  · norm_num [fbar, fbar']
  · rintro ⟨l, b⟩ hk; fin_cases l; cases b
    · exact absurd rfl hk
    · rfl
  · simp [dirRec, dirSnd, G]; norm_num

end Papers.arxiv_2105_11416
