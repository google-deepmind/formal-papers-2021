module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Adrián Esteban-Pérez and Juan M. Morales, "Distributionally Robust Optimal Power Flow with
Contextual Information", arXiv:2109.07896v3 (2021), https://arxiv.org/abs/2109.07896.
Original paper copyright (c) 2021 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# DC Optimal Power Flow Network Model, Cost Structure, and Real-Time Re-Dispatch

Formalization of the DC optimal power flow (DC-OPF) network equations, affine reserve control
policy, piecewise-linear convex generation cost functions, contextual forecast-error support sets,
and Appendix B real-time re-dispatch program from Adrián Esteban-Pérez and Juan M. Morales,
*Distributionally Robust Optimal Power Flow with Contextual Information* (`arXiv:2109.07896v3`).

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2109_07896.DCOPF`:

- **Power grid and decisions**: `PowerGrid`, `IsPhysicalGrid`, `DispatchDecision`,
  `RealTimeDecision`.
- **Affine reserve policy and uncertainty aggregation**: `aggWindError`, `deployedReserve`,
  `actualGen`.
- **Operational and deterministic constraints**: `ReserveWithinLimits`, `LineFlowsWithinLimits`,
  `RandomPowerBalance`, `IsDeterministicFeasible`, `feasibleSet`,
  `actualGen_mem_Icc_of_reserveWithinLimits`, `randomPowerBalance_of_balance_of_sum_beta`,
  `randomPowerBalance_of_isDeterministicFeasible`, `randomPowerBalance_iff_deterministic`.
- **Convex piecewise-linear cost functions**: `genBlockCost`, `totalGenCost`, `dispatchOpCost`,
  `convexOn_genBlockCost`, `continuous_genBlockCost`, `convexOn_totalGenCost_affine`,
  `continuous_totalGenCost_affine`, `convexOn_dispatchOpCost_affine`, `continuous_dispatchOpCost`.
- **Contextual support sets**: `condWindSupport`, `contextEvent`, `aggErrorInterval`,
  `contextAggEvent`, `isCompact_condWindSupport`, `convex_condWindSupport`,
  `nonempty_condWindSupport`, `isCompact_contextEvent`, `convex_contextEvent`,
  `nonempty_contextEvent`, `aggWindError_mem_aggErrorInterval`,
  `image_aggWindError_condWindSupport`, `isCompact_aggErrorInterval`, `convex_aggErrorInterval`,
  `nonempty_aggErrorInterval`, `isCompact_contextAggEvent`, `convex_contextAggEvent`,
  `nonempty_contextAggEvent`.
- **Appendix B real-time re-dispatch**: `IsRealTimeFeasible`, `realTimeCost`,
  `realTimeCost_affine_eq_dispatchOpCost`, `isRealTimeFeasible_zero_curtailment_of_affine`,
  `isRealTimeFeasible_zero_curtailment_of_mem_condWindSupport`.
- **Three-bus and sharpness witnesses**: `sampleThreeBusGrid`, `sampleForecast`, `sampleDispatch`,
  `sampleWindError`, `isPhysicalGrid_sampleThreeBusGrid`, `isDeterministicFeasible_sampleDispatch`,
  `reserveWithinLimits_sampleWindError`, `lineFlowsWithinLimits_sampleWindError`,
  `isRealTimeFeasible_sampleWindError`, `dispatchOpCost_sampleWindError`,
  `not_reserveWithinLimits_sampleOverflow`, `randomPowerBalance_empty_wind_not_sum_beta_witness`.

## Source correspondence

Corresponds to `arxiv_new.tex`:

- Section 2.1: `PowerGrid`, `IsPhysicalGrid`,
  `DispatchDecision`, `aggWindError`, `deployedReserve`, `actualGen`, `ReserveWithinLimits`,
  `LineFlowsWithinLimits`, `RandomPowerBalance`, `IsDeterministicFeasible`, `feasibleSet`,
  `randomPowerBalance_iff_deterministic`.
- Section 2.2: `genBlockCost`,
  `totalGenCost`, `dispatchOpCost`, `condWindSupport`, `contextEvent`, and their convexity,
  compactness, and nonemptiness properties.
- Section 4:
  `convexOn_totalGenCost_affine`, `aggErrorInterval`, `contextAggEvent`,
  `aggWindError_mem_aggErrorInterval`, `image_aggWindError_condWindSupport`.
- Appendix B (Eqs. (23)–(28), `arxiv_new.tex:1010-1020`):
  `RealTimeDecision`, `IsRealTimeFeasible`, `realTimeCost`,
  `isRealTimeFeasible_zero_curtailment_of_affine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2109_07896.DCOPF

open scoped Matrix

/-! ### Power grid, decision records, and physical feasibility -/

section CoreTypes

/-- Parameters of a DC power transmission network with buses `B`, lines `L`, conventional
generators `G`, and wind power plants `W`, including piecewise-linear generation cost blocks and
real-time load-shedding penalties. -/
structure PowerGrid (B L G W : Type*) where
  /-- Deterministic nodal active power loads `L_b` [MW]. -/
  load : B → ℝ
  /-- Minimum generation limits `g_j^{\min}` for conventional units [MW]. -/
  gMin : G → ℝ
  /-- Maximum generation limits `g_j^{\max}` for conventional units [MW]. -/
  gMax : G → ℝ
  /-- Transmission thermal line capacities `\mathrm{Cap}_\ell` [MW]. -/
  lineCap : L → ℝ
  /-- DC power transfer distribution factor matrix `M^{\mathcal{G}}` for generators. -/
  ptdfGen : Matrix L G ℝ
  /-- DC power transfer distribution factor matrix `M^{\mathcal{W}}` for wind plants. -/
  ptdfWind : Matrix L W ℝ
  /-- DC power transfer distribution factor matrix `M^{\mathcal{B}}` for nodal loads. -/
  ptdfBus : Matrix L B ℝ
  /-- Installed capacities `\overline{C}_m` of wind power plants [MW]. -/
  windCap : W → ℝ
  /-- Downward reserve capacity procurement costs `c_j^D` [$/MW]. -/
  costDown : G → ℝ
  /-- Upward reserve capacity procurement costs `c_j^U` [$/MW]. -/
  costUp : G → ℝ
  /-- Number of convex piecewise-linear cost blocks `S_j` for generator `j`. -/
  numBlocks : G → ℕ
  /-- Cost block slopes `m_{js}` for generator `j` and block `s`. -/
  blockSlope : ∀ j, Fin (numBlocks j) → ℝ
  /-- Cost block intercepts `n_{js}` for generator `j` and block `s`. -/
  blockIntercept : ∀ j, Fin (numBlocks j) → ℝ
  /-- Nodal involuntary load-shedding penalty costs `c_b^{\mathrm{shed}}` [$/MWh]. -/
  shedCost : B → ℝ

/-- Physical nonnegativity and ordering conditions on a `PowerGrid`: nonnegative wind capacities,
at least one cost block per generator, ordered generator bounds `gMin ≤ gMax`, nonnegative line
capacities, nonnegative loads, and nonnegative reserve procurement costs. -/
@[expose] def IsPhysicalGrid {B L G W : Type*} (grid : PowerGrid B L G W) : Prop :=
  (∀ m, 0 ≤ grid.windCap m) ∧
    (∀ j, 0 < grid.numBlocks j) ∧
    (∀ j, grid.gMin j ≤ grid.gMax j) ∧
    (∀ l, 0 ≤ grid.lineCap l) ∧
    (∀ b, 0 ≤ grid.load b) ∧
    (∀ j, 0 ≤ grid.costDown j ∧ 0 ≤ grid.costUp j)

/-- Definitional equality for `IsPhysicalGrid`. -/
theorem isPhysicalGrid_def {B L G W : Type*} (grid : PowerGrid B L G W) :
    IsPhysicalGrid grid =
      ((∀ m, 0 ≤ grid.windCap m) ∧
        (∀ j, 0 < grid.numBlocks j) ∧
        (∀ j, grid.gMin j ≤ grid.gMax j) ∧
        (∀ l, 0 ≤ grid.lineCap l) ∧
        (∀ b, 0 ≤ grid.load b) ∧
        (∀ j, 0 ≤ grid.costDown j ∧ 0 ≤ grid.costUp j)) :=
  rfl

/-- Logical equivalence unfolding `IsPhysicalGrid`. -/
@[grind =]
theorem isPhysicalGrid_iff {B L G W : Type*} (grid : PowerGrid B L G W) :
    IsPhysicalGrid grid ↔
      (∀ m, 0 ≤ grid.windCap m) ∧
        (∀ j, 0 < grid.numBlocks j) ∧
        (∀ j, grid.gMin j ≤ grid.gMax j) ∧
        (∀ l, 0 ≤ grid.lineCap l) ∧
        (∀ b, 0 ≤ grid.load b) ∧
        (∀ j, 0 ≤ grid.costDown j ∧ 0 ≤ grid.costUp j) :=
  (isPhysicalGrid_def grid).to_iff

/-- Installed wind capacity is nonnegative on a physical grid. -/
theorem IsPhysicalGrid.windCap_nonneg {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (m : W) : 0 ≤ grid.windCap m :=
  h.1 m

/-- Every generator has at least one piecewise-linear cost block on a physical grid. -/
theorem IsPhysicalGrid.numBlocks_pos {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (j : G) : 0 < grid.numBlocks j :=
  h.2.1 j

/-- Minimum generator output does not exceed maximum generator output on a physical grid. -/
theorem IsPhysicalGrid.gMin_le_gMax {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (j : G) : grid.gMin j ≤ grid.gMax j :=
  h.2.2.1 j

/-- Transmission line capacities are nonnegative on a physical grid. -/
theorem IsPhysicalGrid.lineCap_nonneg {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (l : L) : 0 ≤ grid.lineCap l :=
  h.2.2.2.1 l

/-- Nodal loads are nonnegative on a physical grid. -/
theorem IsPhysicalGrid.load_nonneg {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (b : B) : 0 ≤ grid.load b :=
  h.2.2.2.2.1 b

/-- Downward reserve procurement costs are nonnegative on a physical grid. -/
theorem IsPhysicalGrid.costDown_nonneg {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (j : G) : 0 ≤ grid.costDown j :=
  (h.2.2.2.2.2 j).1

/-- Upward reserve procurement costs are nonnegative on a physical grid. -/
theorem IsPhysicalGrid.costUp_nonneg {B L G W : Type*} {grid : PowerGrid B L G W}
    (h : IsPhysicalGrid grid) (j : G) : 0 ≤ grid.costUp j :=
  (h.2.2.2.2.2 j).2

/-- First-stage DC-OPF decision `x = (g, β, r^D, r^U)`: scheduled generator dispatch `g`,
affine reserve participation factors `beta`, downward reserve capacity `rDown`, and upward
reserve capacity `rUp`. -/
@[ext]
structure DispatchDecision (G : Type*) where
  /-- Scheduled conventional power generation dispatch `g_j` [MW]. -/
  g : G → ℝ
  /-- Affine reserve participation factors `\beta_j`. -/
  beta : G → ℝ
  /-- Scheduled downward reserve capacities `r_j^D` [MW]. -/
  rDown : G → ℝ
  /-- Scheduled upward reserve capacities `r_j^U` [MW]. -/
  rUp : G → ℝ

/-- Second-stage (real-time) re-dispatch decision `(r, Δd, Δω)` for evaluating out-of-sample
recourse: deployed reserves `r`, involuntary load shedding `deltaD`, and wind spillage `deltaW`. -/
@[ext]
structure RealTimeDecision (B G W : Type*) where
  /-- Deployed generator reserve adjustments `r_j` [MW]. -/
  r : G → ℝ
  /-- Nodal involuntary load shedding `\Delta d_b` [MW]. -/
  deltaD : B → ℝ
  /-- Plant-wise wind power spillage `\Delta \omega_m` [MW]. -/
  deltaW : W → ℝ

end CoreTypes

/-! ### Wind error aggregation and affine reserve policy -/

section AffinePolicy

variable {G W : Type*}

/-- System-wide aggregate wind power forecast error `Ω(ω) = ∑ m, ω m`. -/
@[expose] def aggWindError [Fintype W] (ω : W → ℝ) : ℝ :=
  ∑ m, ω m

/-- Definitional unfolding lemma for `aggWindError`. -/
theorem aggWindError_def [Fintype W] (ω : W → ℝ) : aggWindError ω = ∑ m, ω m :=
  rfl

/-- Aggregate forecast error vanishes at zero error vector. -/
@[simp, grind =]
theorem aggWindError_zero [Fintype W] : aggWindError (0 : W → ℝ) = 0 := by
  simp [aggWindError]

/-- Negation commutes with `aggWindError`. -/
@[simp, grind =]
theorem aggWindError_neg [Fintype W] (ω : W → ℝ) : aggWindError (-ω) = -aggWindError ω := by
  simp [aggWindError]

/-- Addition commutes with `aggWindError`. -/
@[simp, grind =]
theorem aggWindError_add [Fintype W] (ω₁ ω₂ : W → ℝ) :
    aggWindError (ω₁ + ω₂) = aggWindError ω₁ + aggWindError ω₂ := by
  simp [aggWindError, Finset.sum_add_distrib]

/-- Subtraction commutes with `aggWindError`. -/
@[simp, grind =]
theorem aggWindError_sub [Fintype W] (ω₁ ω₂ : W → ℝ) :
    aggWindError (ω₁ - ω₂) = aggWindError ω₁ - aggWindError ω₂ := by
  simp [aggWindError]

/-- Scalar multiplication commutes with `aggWindError`. -/
@[simp, grind =]
theorem aggWindError_smul [Fintype W] (c : ℝ) (ω : W → ℝ) :
    aggWindError (c • ω) = c * aggWindError ω := by
  simp [aggWindError, Finset.mul_sum]

/-- Continuity of `aggWindError` on `W → ℝ`. -/
theorem continuous_aggWindError [Fintype W] : Continuous (aggWindError (W := W)) := by
  have hfun : aggWindError (W := W) = fun ω ↦ ∑ m, ω m := funext fun ω ↦ aggWindError_def ω
  rw [hfun]
  fun_prop

/-- Deployed reserve under the affine control policy: `\tilde{r}_j(ω) = -β_j * Ω(ω)`. -/
@[expose] def deployedReserve [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) (j : G) : ℝ :=
  -x.beta j * aggWindError ω

/-- Definitional unfolding lemma for `deployedReserve`. -/
theorem deployedReserve_def [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    deployedReserve x ω = fun j ↦ -x.beta j * aggWindError ω :=
  rfl

/-- Evaluation of `deployedReserve` at generator `j`. -/
@[simp, grind =]
theorem deployedReserve_apply [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) (j : G) :
    deployedReserve x ω j = -x.beta j * aggWindError ω :=
  rfl

/-- Zero wind forecast error induces zero deployed reserve. -/
@[simp, grind =]
theorem deployedReserve_zero [Fintype W] (x : DispatchDecision G) :
    deployedReserve x (0 : W → ℝ) = 0 := by
  ext j
  rw [deployedReserve_apply, aggWindError_zero, mul_zero]
  rfl

/-- Sum of affine deployed reserves across all conventional generators. -/
theorem sum_deployedReserve [Fintype G] [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    ∑ j, deployedReserve x ω j = -(∑ j, x.beta j) * aggWindError ω := by
  simp only [deployedReserve_apply, neg_mul, Finset.sum_neg_distrib, ← Finset.sum_mul]

/-- Actual generator output under the affine reserve policy:
`\tilde{g}_j(ω) = g_j + \tilde{r}_j(ω)`. -/
@[expose] def actualGen [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) (j : G) : ℝ :=
  x.g j + deployedReserve x ω j

/-- Definitional unfolding lemma for `actualGen`. -/
theorem actualGen_def [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    actualGen x ω = fun j ↦ x.g j + deployedReserve x ω j :=
  rfl

/-- Evaluation of `actualGen` at generator `j`. -/
@[simp, grind =]
theorem actualGen_apply [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) (j : G) :
    actualGen x ω j = x.g j + deployedReserve x ω j :=
  rfl

/-- At zero forecast error, actual generation equals scheduled dispatch `x.g`. -/
@[simp, grind =]
theorem actualGen_zero [Fintype W] (x : DispatchDecision G) :
    actualGen x (0 : W → ℝ) = x.g := by
  ext j
  rw [actualGen_apply, deployedReserve_apply, aggWindError_zero, mul_zero, add_zero]

/-- Sum of actual generation across all conventional generators. -/
theorem sum_actualGen [Fintype G] [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    ∑ j, actualGen x ω j = ∑ j, x.g j - (∑ j, x.beta j) * aggWindError ω := by
  simp_rw [actualGen_apply]
  rw [Finset.sum_add_distrib, sum_deployedReserve, sub_eq_add_neg, neg_mul]

end AffinePolicy

/-! ### Operational constraints and deterministic feasibility -/

section Constraints

variable {B L G W : Type*}

/-- Deployed reserve limits: `-r_j^D ≤ \tilde{r}_j(ω) ≤ r_j^U` for every generator `j`. -/
@[expose] def ReserveWithinLimits [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) : Prop :=
  ∀ j, -x.rDown j ≤ deployedReserve x ω j ∧ deployedReserve x ω j ≤ x.rUp j

/-- Definitional equality for `ReserveWithinLimits`. -/
theorem reserveWithinLimits_def [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    ReserveWithinLimits x ω =
      ∀ j, -x.rDown j ≤ deployedReserve x ω j ∧ deployedReserve x ω j ≤ x.rUp j :=
  rfl

/-- Logical equivalence unfolding `ReserveWithinLimits`. -/
@[grind =]
theorem reserveWithinLimits_iff [Fintype W] (x : DispatchDecision G) (ω : W → ℝ) :
    ReserveWithinLimits x ω ↔
      ∀ j, -x.rDown j ≤ deployedReserve x ω j ∧ deployedReserve x ω j ≤ x.rUp j :=
  (reserveWithinLimits_def x ω).to_iff

/-- Transmission line thermal flow limits under realization `ω`:
`-Cap_l ≤ (M^G \tilde{g}(ω) + M^W (f + ω) - M^B L)_l ≤ Cap_l` for every line `l`. -/
@[expose] def LineFlowsWithinLimits [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) : Prop :=
  ∀ l, -grid.lineCap l ≤
        (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
          grid.ptdfBus *ᵥ grid.load) l ∧
      (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
        grid.ptdfBus *ᵥ grid.load) l ≤ grid.lineCap l

/-- Definitional equality for `LineFlowsWithinLimits`. -/
theorem lineFlowsWithinLimits_def [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) :
    LineFlowsWithinLimits grid f x ω =
      ∀ l, -grid.lineCap l ≤
            (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
              grid.ptdfBus *ᵥ grid.load) l ∧
          (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
            grid.ptdfBus *ᵥ grid.load) l ≤ grid.lineCap l :=
  rfl

/-- Logical equivalence unfolding `LineFlowsWithinLimits`. -/
@[grind =]
theorem lineFlowsWithinLimits_iff [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) :
    LineFlowsWithinLimits grid f x ω ↔
      ∀ l, -grid.lineCap l ≤
            (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
              grid.ptdfBus *ᵥ grid.load) l ∧
          (grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
            grid.ptdfBus *ᵥ grid.load) l ≤ grid.lineCap l :=
  (lineFlowsWithinLimits_def grid f x ω).to_iff

/-- Absolute-value characterization of `LineFlowsWithinLimits`. -/
theorem lineFlowsWithinLimits_iff_abs_le [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) :
    LineFlowsWithinLimits grid f x ω ↔
      ∀ l, |(grid.ptdfGen *ᵥ actualGen x ω + grid.ptdfWind *ᵥ (f + ω) -
        grid.ptdfBus *ᵥ grid.load) l| ≤ grid.lineCap l := by
  simp only [lineFlowsWithinLimits_iff grid f x ω, abs_le]

/-- System power balance equation under wind forecast error `ω`:
`∑ j, \tilde{g}_j(ω) + ∑ m, (f_m + ω_m) = ∑ b, L_b`. -/
@[expose] def RandomPowerBalance [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) : Prop :=
  ∑ j, actualGen x ω j + ∑ m, (f m + ω m) = ∑ b, grid.load b

/-- Definitional equality for `RandomPowerBalance`. -/
theorem randomPowerBalance_def [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) :
    RandomPowerBalance grid f x ω =
      (∑ j, actualGen x ω j + ∑ m, (f m + ω m) = ∑ b, grid.load b) :=
  rfl

/-- Logical equivalence unfolding `RandomPowerBalance`. -/
@[grind =]
theorem randomPowerBalance_iff [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ω : W → ℝ) :
    RandomPowerBalance grid f x ω ↔
      ∑ j, actualGen x ω j + ∑ m, (f m + ω m) = ∑ b, grid.load b :=
  (randomPowerBalance_def grid f x ω).to_iff

/-- Deterministic first-stage feasibility predicate `x ∈ X` combining generator physical
headroom limits (`g + r^U ≤ g^{\max}`, `g^{\min} ≤ g - r^D`), deterministic power balance, and
nonnegative unit-sum participation factors (`∑ β = 1`, `β ≥ 0`). -/
@[expose] def IsDeterministicFeasible [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) : Prop :=
  (∀ j, x.g j + x.rUp j ≤ grid.gMax j) ∧
    (∀ j, grid.gMin j ≤ x.g j - x.rDown j) ∧
    (∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b) ∧
    (∑ j, x.beta j = 1 ∧ ∀ j, 0 ≤ x.beta j)

/-- Definitional equality for `IsDeterministicFeasible`. -/
theorem isDeterministicFeasible_def [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) :
    IsDeterministicFeasible grid f x =
      ((∀ j, x.g j + x.rUp j ≤ grid.gMax j) ∧
        (∀ j, grid.gMin j ≤ x.g j - x.rDown j) ∧
        (∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b) ∧
        (∑ j, x.beta j = 1 ∧ ∀ j, 0 ≤ x.beta j)) :=
  rfl

/-- Logical equivalence unfolding `IsDeterministicFeasible`. -/
@[grind =]
theorem isDeterministicFeasible_iff [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) :
    IsDeterministicFeasible grid f x ↔
      (∀ j, x.g j + x.rUp j ≤ grid.gMax j) ∧
        (∀ j, grid.gMin j ≤ x.g j - x.rDown j) ∧
        (∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b) ∧
        (∑ j, x.beta j = 1 ∧ ∀ j, 0 ≤ x.beta j) :=
  (isDeterministicFeasible_def grid f x).to_iff

/-- Scheduled dispatch plus upward reserve does not exceed `gMax`. -/
theorem IsDeterministicFeasible.upper_phys [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) (j : G) : x.g j + x.rUp j ≤ grid.gMax j :=
  hx.1 j

/-- Scheduled dispatch minus downward reserve stays above `gMin`. -/
theorem IsDeterministicFeasible.lower_phys [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) (j : G) : grid.gMin j ≤ x.g j - x.rDown j :=
  hx.2.1 j

/-- Deterministic power balance equality. -/
theorem IsDeterministicFeasible.powerBalance [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) :
    ∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b :=
  hx.2.2.1

/-- Participation factors sum to `1`. -/
theorem IsDeterministicFeasible.sum_beta_eq_one [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) : ∑ j, x.beta j = 1 :=
  hx.2.2.2.1

/-- Participation factors are nonnegative. -/
theorem IsDeterministicFeasible.beta_nonneg [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) (j : G) : 0 ≤ x.beta j :=
  hx.2.2.2.2 j

/-- Deterministic feasible set `X` of first-stage dispatch decisions for grid `grid` and wind
point forecast `f`. -/
@[expose] def feasibleSet [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) : Set (DispatchDecision G) :=
  {x | IsDeterministicFeasible grid f x}

/-- Definitional unfolding of `feasibleSet`. -/
theorem feasibleSet_def [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) :
    feasibleSet grid f = {x | IsDeterministicFeasible grid f x} :=
  rfl

/-- Membership characterization for `feasibleSet`. -/
@[grind =]
theorem mem_feasibleSet_iff [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) :
    x ∈ feasibleSet grid f ↔ IsDeterministicFeasible grid f x :=
  (Iff.rfl : x ∈ feasibleSet grid f ↔ IsDeterministicFeasible grid f x)

/-- Deterministic feasibility together with reserve limits implies physical generator output limits
`g_j^{\min} ≤ \tilde{g}_j(ω) ≤ g_j^{\max}` for every generator `j`. -/
theorem actualGen_mem_Icc_of_reserveWithinLimits [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ω : W → ℝ}
    (hx : IsDeterministicFeasible grid f x) (hres : ReserveWithinLimits x ω) (j : G) :
    grid.gMin j ≤ actualGen x ω j ∧ actualGen x ω j ≤ grid.gMax j := by
  have hup := hx.1 j
  have hdn := hx.2.1 j
  have hr := hres j
  rw [actualGen_apply]
  exact ⟨by linarith, by linarith⟩

/-- Deterministic dispatch power balance and unit-sum participation factors unconditionally
guarantee real-time power balance for every wind forecast error realization `ω`. -/
theorem randomPowerBalance_of_balance_of_sum_beta [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hbal : ∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b) (hbeta : ∑ j, x.beta j = 1)
    (ω : W → ℝ) :
    RandomPowerBalance grid f x ω := by
  rw [randomPowerBalance_iff, sum_actualGen, hbeta, one_mul, Finset.sum_add_distrib,
    aggWindError_def]
  linarith

/-- Any deterministically feasible dispatch decision satisfies real-time power balance for every
wind forecast error realization `ω`. -/
theorem randomPowerBalance_of_isDeterministicFeasible [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G}
    (hx : IsDeterministicFeasible grid f x) (ω : W → ℝ) :
    RandomPowerBalance grid f x ω :=
  randomPowerBalance_of_balance_of_sum_beta hx.2.2.1 hx.2.2.2.1 ω

/-- When there is at least one wind power plant (`Nonempty W`), real-time power balance holds
universally for all `ω : W → ℝ` if and only if the deterministic dispatch balance holds and the
participation factors sum to `1`. -/
theorem randomPowerBalance_iff_deterministic [Fintype B] [Fintype G] [Fintype W] [Nonempty W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) :
    (∀ ω : W → ℝ, RandomPowerBalance grid f x ω) ↔
      (∑ j, x.g j + ∑ m, f m = ∑ b, grid.load b) ∧ ∑ j, x.beta j = 1 := by
  refine ⟨fun hω ↦ ?_, fun ⟨hbal, hbeta⟩ ω ↦ randomPowerBalance_of_balance_of_sum_beta hbal hbeta ω⟩
  have h0 := hω 0
  rw [randomPowerBalance_iff, actualGen_zero] at h0
  simp only [Pi.zero_apply, add_zero] at h0
  obtain ⟨m₀⟩ := ‹Nonempty W›
  classical
  have h1 := hω (Pi.single m₀ 1)
  rw [randomPowerBalance_iff, sum_actualGen, aggWindError_def, Finset.sum_add_distrib] at h1
  have hsingle : ∑ m : W, Pi.single m₀ (1 : ℝ) m = 1 := by simp
  rw [hsingle, mul_one] at h1
  refine ⟨h0, ?_⟩
  linarith

end Constraints

/-! ### Convex piecewise-linear generation cost functions -/

section Costs

variable {B L G W : Type*}

/-- Piecewise-linear production cost `C_j(p) = \max_{s=1,\dots,S_j} (m_{js} p + n_{js})` for
generator `j` when `0 < grid.numBlocks j`, and `0` when `grid.numBlocks j = 0`. -/
@[expose] noncomputable def genBlockCost (grid : PowerGrid B L G W) (j : G) (p : ℝ) : ℝ :=
  if h : 0 < grid.numBlocks j then
    (Finset.univ : Finset (Fin (grid.numBlocks j))).sup'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
      (fun s ↦ grid.blockSlope j s * p + grid.blockIntercept j s)
  else 0

/-- Definitional unfolding of `genBlockCost`. -/
theorem genBlockCost_def (grid : PowerGrid B L G W) (j : G) (p : ℝ) :
    genBlockCost grid j p =
      if h : 0 < grid.numBlocks j then
        (Finset.univ : Finset (Fin (grid.numBlocks j))).sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
          (fun s ↦ grid.blockSlope j s * p + grid.blockIntercept j s)
      else 0 :=
  rfl

/-- Expansion of `genBlockCost` as `Finset.univ.sup'` when `0 < grid.numBlocks j`. -/
theorem genBlockCost_of_pos (grid : PowerGrid B L G W) (j : G) (p : ℝ)
    (h : 0 < grid.numBlocks j) :
    genBlockCost grid j p =
      (Finset.univ : Finset (Fin (grid.numBlocks j))).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
        (fun s ↦ grid.blockSlope j s * p + grid.blockIntercept j s) := by
  simp [genBlockCost_def grid, h]

/-- `genBlockCost` defaults to `0` when `grid.numBlocks j = 0`. -/
@[simp, grind =]
theorem genBlockCost_of_zero (grid : PowerGrid B L G W) (j : G) (p : ℝ)
    (h : grid.numBlocks j = 0) :
    genBlockCost grid j p = 0 := by
  simp [genBlockCost_def grid, h]

/-- Each affine cost block `s` lower-bounds `genBlockCost grid j p`. -/
theorem block_le_genBlockCost (grid : PowerGrid B L G W) (j : G) (p : ℝ)
    (s : Fin (grid.numBlocks j)) :
    grid.blockSlope j s * p + grid.blockIntercept j s ≤ genBlockCost grid j p := by
  rw [genBlockCost_of_pos grid j p s.pos]
  exact Finset.le_sup' (f := fun k ↦ grid.blockSlope j k * p + grid.blockIntercept j k)
    (Finset.mem_univ s)

/-- Upper-bound characterization of `genBlockCost` when `0 < grid.numBlocks j`. -/
theorem genBlockCost_le_iff (grid : PowerGrid B L G W) (j : G) (p c : ℝ)
    (h : 0 < grid.numBlocks j) :
    genBlockCost grid j p ≤ c ↔
      ∀ s : Fin (grid.numBlocks j), grid.blockSlope j s * p + grid.blockIntercept j s ≤ c := by
  rw [genBlockCost_of_pos grid j p h, Finset.sup'_le_iff]
  exact ⟨fun hc s ↦ hc s (Finset.mem_univ s), fun hc s _ ↦ hc s⟩

/-- Lower-bound characterization of `genBlockCost` when `0 < grid.numBlocks j`. -/
theorem le_genBlockCost_iff (grid : PowerGrid B L G W) (j : G) (p c : ℝ)
    (h : 0 < grid.numBlocks j) :
    c ≤ genBlockCost grid j p ↔
      ∃ s : Fin (grid.numBlocks j), c ≤ grid.blockSlope j s * p + grid.blockIntercept j s := by
  rw [genBlockCost_of_pos grid j p h, Finset.le_sup'_iff]
  exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_univ s, hs⟩⟩

/-- Strict lower-bound characterization of `genBlockCost` when `0 < grid.numBlocks j`. -/
theorem lt_genBlockCost_iff (grid : PowerGrid B L G W) (j : G) (p c : ℝ)
    (h : 0 < grid.numBlocks j) :
    c < genBlockCost grid j p ↔
      ∃ s : Fin (grid.numBlocks j), c < grid.blockSlope j s * p + grid.blockIntercept j s := by
  rw [genBlockCost_of_pos grid j p h, Finset.lt_sup'_iff]
  exact ⟨fun ⟨s, _, hs⟩ ↦ ⟨s, hs⟩, fun ⟨s, hs⟩ ↦ ⟨s, Finset.mem_univ s, hs⟩⟩

/-- Attainment of the piecewise-linear maximum by an active block `s` when
`0 < grid.numBlocks j`. -/
theorem exists_genBlockCost_eq (grid : PowerGrid B L G W) (j : G) (p : ℝ)
    (h : 0 < grid.numBlocks j) :
    ∃ s : Fin (grid.numBlocks j),
      genBlockCost grid j p = grid.blockSlope j s * p + grid.blockIntercept j s := by
  rw [genBlockCost_of_pos grid j p h]
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
    (fun k ↦ grid.blockSlope j k * p + grid.blockIntercept j k)
  exact ⟨s, hs⟩

/-- Global convexity of each generator's piecewise-linear cost function `genBlockCost grid j`. -/
theorem convexOn_genBlockCost (grid : PowerGrid B L G W) (j : G) :
    ConvexOn ℝ Set.univ (genBlockCost grid j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  by_cases h : 0 < grid.numBlocks j
  · rw [genBlockCost_le_iff grid j _ _ h]
    intro s
    have hlin : grid.blockSlope j s * (a * x + b * y) + grid.blockIntercept j s =
        a * (grid.blockSlope j s * x + grid.blockIntercept j s) +
          b * (grid.blockSlope j s * y + grid.blockIntercept j s) := by
      calc grid.blockSlope j s * (a * x + b * y) + grid.blockIntercept j s
          = grid.blockSlope j s * (a * x + b * y) + (a + b) * grid.blockIntercept j s := by
              rw [hab, one_mul]
        _ = a * (grid.blockSlope j s * x + grid.blockIntercept j s) +
              b * (grid.blockSlope j s * y + grid.blockIntercept j s) := by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (block_le_genBlockCost grid j x s) ha)
      (mul_le_mul_of_nonneg_left (block_le_genBlockCost grid j y s) hb)
  · have h0 : grid.numBlocks j = 0 := Nat.eq_zero_of_not_pos h
    simp [h0]

private lemma continuous_finset_sup' {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ s.sup' hs (fun i ↦ f i a)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hf i (Finset.mem_singleton_self i)
  | cons i t hi ht ih =>
    have hfun : (fun a ↦ (Finset.cons i t hi).sup' (Finset.cons_nonempty hi) fun k ↦ f k a) =
        fun a ↦ max (f i a) (t.sup' ht fun k ↦ f k a) :=
      funext fun a ↦ Finset.sup'_cons ht (fun k ↦ f k a)
    rw [hfun]
    exact (hf i (Finset.mem_cons_self i t)).max
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

/-- Continuity of `genBlockCost grid j` on `ℝ`. -/
theorem continuous_genBlockCost (grid : PowerGrid B L G W) (j : G) :
    Continuous (genBlockCost grid j) := by
  by_cases h : 0 < grid.numBlocks j
  · have hfun : genBlockCost grid j =
        fun p ↦ (Finset.univ : Finset (Fin (grid.numBlocks j))).sup'
          (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp h))
          (fun s ↦ grid.blockSlope j s * p + grid.blockIntercept j s) :=
      funext fun p ↦ genBlockCost_of_pos grid j p h
    rw [hfun]
    exact continuous_finset_sup' Finset.univ _
      (fun s p ↦ grid.blockSlope j s * p + grid.blockIntercept j s)
      (fun s _ ↦ by fun_prop)
  · have h0 : grid.numBlocks j = 0 := Nat.eq_zero_of_not_pos h
    have hfun : genBlockCost grid j = fun _ ↦ 0 := funext fun p ↦ genBlockCost_of_zero grid j p h0
    rw [hfun]
    exact continuous_const

/-- Total conventional generation production cost `C(p) = ∑ j, C_j(p_j)`. -/
@[expose] noncomputable def totalGenCost [Fintype G] (grid : PowerGrid B L G W) (p : G → ℝ) : ℝ :=
  ∑ j, genBlockCost grid j (p j)

/-- Definitional unfolding of `totalGenCost`. -/
theorem totalGenCost_def [Fintype G] (grid : PowerGrid B L G W) (p : G → ℝ) :
    totalGenCost grid p = ∑ j, genBlockCost grid j (p j) :=
  rfl

/-- Evaluation of `totalGenCost` on affine actual generation `\tilde{g}(ω)` as a function of
the aggregate wind forecast error `Ω = aggWindError ω`. -/
theorem totalGenCost_actualGen [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (ω : W → ℝ) :
    totalGenCost grid (actualGen x ω) =
      totalGenCost grid (fun j ↦ x.g j - x.beta j * aggWindError ω) := by
  rw [totalGenCost_def grid, totalGenCost_def grid]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [actualGen_apply, deployedReserve_apply, sub_eq_add_neg, neg_mul]

/-- Global convexity of the univariate aggregate-error cost function
`Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)`. -/
theorem convexOn_totalGenCost_affine [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    ConvexOn ℝ Set.univ (fun Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)) := by
  refine ⟨convex_univ, fun Ω₁ _ Ω₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, totalGenCost_def, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have harg : x.g j - x.beta j * (a * Ω₁ + b * Ω₂) =
      a * (x.g j - x.beta j * Ω₁) + b * (x.g j - x.beta j * Ω₂) := by
    calc x.g j - x.beta j * (a * Ω₁ + b * Ω₂)
        = (a + b) * x.g j - x.beta j * (a * Ω₁ + b * Ω₂) := by rw [hab, one_mul]
      _ = a * (x.g j - x.beta j * Ω₁) + b * (x.g j - x.beta j * Ω₂) := by ring
  rw [harg]
  simpa only [smul_eq_mul] using
    (convexOn_genBlockCost grid j).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Continuity of `Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)`. -/
theorem continuous_totalGenCost_affine [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    Continuous (fun Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)) := by
  have hfun : (fun Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω)) =
      fun Ω ↦ ∑ j, genBlockCost grid j (x.g j - x.beta j * Ω) :=
    funext fun Ω ↦ totalGenCost_def grid _
  rw [hfun]
  have hterm : ∀ j : G, Continuous fun Ω ↦ genBlockCost grid j (x.g j - x.beta j * Ω) :=
    fun j ↦ (continuous_genBlockCost grid j).comp (by fun_prop)
  fun_prop

/-- Continuity of `totalGenCost grid` on `G → ℝ`. -/
theorem continuous_totalGenCost [Fintype G] (grid : PowerGrid B L G W) :
    Continuous (totalGenCost grid) := by
  have hfun : totalGenCost grid = fun p ↦ ∑ j, genBlockCost grid j (p j) :=
    funext fun p ↦ totalGenCost_def grid p
  rw [hfun]
  have hterm : ∀ j : G, Continuous fun p : G → ℝ ↦ genBlockCost grid j (p j) :=
    fun j ↦ (continuous_genBlockCost grid j).comp (continuous_apply j)
  fun_prop

/-- Total DC-OPF operational cost under wind forecast error `ω`:
`C(\tilde{g}(ω)) + ⟨c^D, r^D⟩ + ⟨c^U, r^U⟩`. -/
@[expose] noncomputable def dispatchOpCost [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (ω : W → ℝ) : ℝ :=
  totalGenCost grid (actualGen x ω) + dotProduct grid.costDown x.rDown +
    dotProduct grid.costUp x.rUp

/-- Definitional unfolding of `dispatchOpCost`. -/
theorem dispatchOpCost_def [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (ω : W → ℝ) :
    dispatchOpCost grid x ω =
      totalGenCost grid (actualGen x ω) + dotProduct grid.costDown x.rDown +
        dotProduct grid.costUp x.rUp :=
  rfl

/-- Aggregate-error factorization of `dispatchOpCost`. -/
theorem dispatchOpCost_eq_affine [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) (ω : W → ℝ) :
    dispatchOpCost grid x ω =
      totalGenCost grid (fun j ↦ x.g j - x.beta j * aggWindError ω) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp := by
  rw [dispatchOpCost_def grid x, totalGenCost_actualGen]

/-- Global convexity of the total operational cost as a function of the aggregate wind forecast
error `Ω`. -/
theorem convexOn_dispatchOpCost_affine [Fintype G] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    ConvexOn ℝ Set.univ
      (fun Ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * Ω) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp) :=
  ((convexOn_totalGenCost_affine grid x).add (convexOn_const _ convex_univ)).add
    (convexOn_const _ convex_univ)

/-- Continuity of `dispatchOpCost grid x` with respect to `ω : W → ℝ`. -/
theorem continuous_dispatchOpCost [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    Continuous (dispatchOpCost grid x) := by
  have hfun : dispatchOpCost grid x =
      fun ω ↦ totalGenCost grid (fun j ↦ x.g j - x.beta j * aggWindError ω) +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp :=
    funext fun ω ↦ dispatchOpCost_eq_affine grid x ω
  rw [hfun]
  exact (((continuous_totalGenCost_affine grid x).comp continuous_aggWindError).add
    continuous_const).add continuous_const

/-- Continuity of `dispatchOpCost grid x` on `PiLp 1 (fun _ : W ↦ ℝ)`. -/
theorem continuous_dispatchOpCost_piLp [Fintype G] [Fintype W] (grid : PowerGrid B L G W)
    (x : DispatchDecision G) :
    Continuous (fun ω : PiLp 1 (fun _ : W ↦ ℝ) ↦ dispatchOpCost grid x (WithLp.ofLp ω)) :=
  (continuous_dispatchOpCost grid x).comp (PiLp.continuous_ofLp 1 (fun _ : W ↦ ℝ))

end Costs

/-! ### Contextual conditional support sets and aggregate-error projection -/

section ContextualSupport

variable {Z W : Type*}

/-- Conditional support hypercube `\widetilde{Ξ}_ω = ∏_{m ∈ W} [-f_m, \overline{C}_m - f_m]`
in `PiLp 1 (fun _ : W ↦ ℝ)`. -/
@[expose] def condWindSupport (f windCap : W → ℝ) : Set (PiLp 1 (fun _ : W ↦ ℝ)) :=
  {ω | ∀ m, -f m ≤ ω m ∧ ω m ≤ windCap m - f m}

/-- Definitional equality for `condWindSupport`. -/
theorem condWindSupport_def (f windCap : W → ℝ) :
    condWindSupport f windCap = {ω | ∀ m, -f m ≤ ω m ∧ ω m ≤ windCap m - f m} :=
  rfl

/-- Membership characterization for `condWindSupport`. -/
@[grind =]
theorem mem_condWindSupport_iff (f windCap : W → ℝ) (ω : PiLp 1 (fun _ : W ↦ ℝ)) :
    ω ∈ condWindSupport f windCap ↔ ∀ m, -f m ≤ ω m ∧ ω m ≤ windCap m - f m :=
  Iff.rfl

/-- Compactness of `condWindSupport f windCap` in `PiLp 1 (fun _ : W ↦ ℝ)`. -/
theorem isCompact_condWindSupport (f windCap : W → ℝ) :
    IsCompact (condWindSupport f windCap) := by
  have hpi : IsCompact ((Set.univ : Set W).pi fun m ↦ Set.Icc (-f m) (windCap m - f m)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hset : condWindSupport f windCap =
      (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)) ⁻¹'
        ((Set.univ : Set W).pi fun m ↦ Set.Icc (-f m) (windCap m - f m)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, mem_condWindSupport_iff]
    rfl
  rw [hset]
  exact (PiLp.homeomorph 1 (fun _ : W ↦ ℝ)).isCompact_preimage.mpr hpi

/-- Closedness of `condWindSupport f windCap`. -/
theorem isClosed_condWindSupport (f windCap : W → ℝ) :
    IsClosed (condWindSupport f windCap) :=
  (isCompact_condWindSupport f windCap).isClosed

/-- Convexity of `condWindSupport f windCap`. -/
theorem convex_condWindSupport (f windCap : W → ℝ) :
    Convex ℝ (condWindSupport f windCap) := by
  intro ω₁ hω₁ ω₂ hω₂ a b ha hb hab m
  have h₁ := hω₁ m
  have h₂ := hω₂ m
  rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc -f m = (a + b) * (-f m) := by rw [hab, one_mul]
      _ = a * (-f m) + b * (-f m) := by ring
      _ ≤ a * ω₁ m + b * ω₂ m :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
  · calc a * ω₁ m + b * ω₂ m
        ≤ a * (windCap m - f m) + b * (windCap m - f m) :=
          add_le_add (mul_le_mul_of_nonneg_left h₁.2 ha) (mul_le_mul_of_nonneg_left h₂.2 hb)
      _ = (a + b) * (windCap m - f m) := by ring
      _ = windCap m - f m := by rw [hab, one_mul]

/-- Characterization of nonemptiness of `condWindSupport f windCap`. -/
theorem condWindSupport_nonempty_iff (f windCap : W → ℝ) :
    (condWindSupport f windCap).Nonempty ↔ ∀ m, 0 ≤ windCap m := by
  refine ⟨fun ⟨ω, hω⟩ m ↦ ?_, fun hcap ↦ ⟨WithLp.toLp 1 (fun m ↦ -f m), fun m ↦ ?_⟩⟩
  · linarith [(hω m).1, (hω m).2]
  · simp [hcap m]

/-- Nonemptiness of `condWindSupport f windCap` whenever installed wind capacities are
nonnegative. -/
theorem nonempty_condWindSupport {f windCap : W → ℝ} (hcap : ∀ m, 0 ≤ windCap m) :
    (condWindSupport f windCap).Nonempty :=
  (condWindSupport_nonempty_iff f windCap).mpr hcap

/-- Zero forecast error belongs to `condWindSupport f windCap` whenever forecasts lie within
`[0, windCap m]`. -/
theorem zero_mem_condWindSupport {f windCap : W → ℝ}
    (hf : ∀ m, 0 ≤ f m ∧ f m ≤ windCap m) :
    (0 : PiLp 1 (fun _ : W ↦ ℝ)) ∈ condWindSupport f windCap := by
  intro m
  simp only [PiLp.zero_apply]
  exact ⟨by linarith [(hf m).1], by linarith [(hf m).2]⟩

/-- Contextual conditioning event `\widetilde{Ξ} = {(z, ω) | z = z^* ∧ ω ∈ \widetilde{Ξ}_ω}`
in `WithLp 1 (PiLp 1 (fun _ : W ↦ ℝ) × PiLp 1 (fun _ : W ↦ ℝ))`. -/
@[expose] def contextEvent (zStar f windCap : W → ℝ) :
    Set (WithLp 1 (PiLp 1 (fun _ : W ↦ ℝ) × PiLp 1 (fun _ : W ↦ ℝ))) :=
  {ξ | ξ.fst = WithLp.toLp 1 zStar ∧ ξ.snd ∈ condWindSupport f windCap}

/-- Definitional equality for `contextEvent`. -/
theorem contextEvent_def (zStar f windCap : W → ℝ) :
    contextEvent zStar f windCap =
      {ξ | ξ.fst = WithLp.toLp 1 zStar ∧ ξ.snd ∈ condWindSupport f windCap} :=
  rfl

/-- Membership characterization for `contextEvent`. -/
@[grind =]
theorem mem_contextEvent_iff (zStar f windCap : W → ℝ)
    (ξ : WithLp 1 (PiLp 1 (fun _ : W ↦ ℝ) × PiLp 1 (fun _ : W ↦ ℝ))) :
    ξ ∈ contextEvent zStar f windCap ↔
      ξ.fst = WithLp.toLp 1 zStar ∧ ξ.snd ∈ condWindSupport f windCap :=
  Iff.rfl

/-- Compactness of `contextEvent zStar f windCap`. -/
theorem isCompact_contextEvent (zStar f windCap : W → ℝ) :
    IsCompact (contextEvent zStar f windCap) := by
  have hprod : IsCompact ({WithLp.toLp 1 zStar} ×ˢ condWindSupport f windCap) :=
    isCompact_singleton.prod (isCompact_condWindSupport f windCap)
  have hset : contextEvent zStar f windCap =
      (WithLp.homeomorphProd 1 (PiLp 1 (fun _ : W ↦ ℝ)) (PiLp 1 (fun _ : W ↦ ℝ))) ⁻¹'
        ({WithLp.toLp 1 zStar} ×ˢ condWindSupport f windCap) := by
    ext ξ
    simp [contextEvent_def, WithLp.homeomorphProd, Set.mem_prod]
  rw [hset]
  exact (WithLp.homeomorphProd 1 (PiLp 1 (fun _ : W ↦ ℝ))
    (PiLp 1 (fun _ : W ↦ ℝ))).isCompact_preimage.mpr hprod

/-- Closedness of `contextEvent zStar f windCap`. -/
theorem isClosed_contextEvent (zStar f windCap : W → ℝ) :
    IsClosed (contextEvent zStar f windCap) :=
  (isCompact_contextEvent zStar f windCap).isClosed

/-- Convexity of `contextEvent zStar f windCap`. -/
theorem convex_contextEvent (zStar f windCap : W → ℝ) :
    Convex ℝ (contextEvent zStar f windCap) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, hξ₁.1, hξ₂.1, ← add_smul, hab, one_smul]
  · rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd]
    exact convex_condWindSupport f windCap hξ₁.2 hξ₂.2 ha hb hab

/-- Characterization of nonemptiness of `contextEvent zStar f windCap`. -/
theorem contextEvent_nonempty_iff (zStar f windCap : W → ℝ) :
    (contextEvent zStar f windCap).Nonempty ↔ ∀ m, 0 ≤ windCap m := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ (condWindSupport_nonempty_iff f windCap).mp ⟨ξ.snd, hξ.2⟩, fun hcap ↦ ?_⟩
  obtain ⟨ω, hω⟩ := nonempty_condWindSupport (f := f) hcap
  exact ⟨WithLp.toLp 1 (WithLp.toLp 1 zStar, ω), rfl, hω⟩

/-- Nonemptiness of `contextEvent zStar f windCap` whenever installed wind capacities are
nonnegative. -/
theorem nonempty_contextEvent (zStar : W → ℝ) {f windCap : W → ℝ}
    (hcap : ∀ m, 0 ≤ windCap m) :
    (contextEvent zStar f windCap).Nonempty :=
  (contextEvent_nonempty_iff zStar f windCap).mpr hcap

/-- Aggregate wind forecast error interval
`[\underline{Ω}, \overline{Ω}] = [-∑ m, f_m, ∑ m, (\overline{C}_m - f_m)]`. -/
@[expose] def aggErrorInterval [Fintype W] (f windCap : W → ℝ) : Set ℝ :=
  Set.Icc (-∑ m, f m) (∑ m, (windCap m - f m))

/-- Definitional equality for `aggErrorInterval`. -/
theorem aggErrorInterval_def [Fintype W] (f windCap : W → ℝ) :
    aggErrorInterval f windCap = Set.Icc (-∑ m, f m) (∑ m, (windCap m - f m)) :=
  rfl

/-- Membership characterization for `aggErrorInterval`. -/
@[grind =]
theorem mem_aggErrorInterval_iff [Fintype W] (f windCap : W → ℝ) (Ω : ℝ) :
    Ω ∈ aggErrorInterval f windCap ↔ -∑ m, f m ≤ Ω ∧ Ω ≤ ∑ m, (windCap m - f m) :=
  Iff.rfl

/-- Compactness of `aggErrorInterval f windCap`. -/
theorem isCompact_aggErrorInterval [Fintype W] (f windCap : W → ℝ) :
    IsCompact (aggErrorInterval f windCap) :=
  isCompact_Icc

/-- Closedness of `aggErrorInterval f windCap`. -/
theorem isClosed_aggErrorInterval [Fintype W] (f windCap : W → ℝ) :
    IsClosed (aggErrorInterval f windCap) :=
  isClosed_Icc

/-- Convexity of `aggErrorInterval f windCap`. -/
theorem convex_aggErrorInterval [Fintype W] (f windCap : W → ℝ) :
    Convex ℝ (aggErrorInterval f windCap) :=
  convex_Icc _ _

/-- Characterization of nonemptiness of `aggErrorInterval f windCap`. -/
theorem aggErrorInterval_nonempty_iff [Fintype W] (f windCap : W → ℝ) :
    (aggErrorInterval f windCap).Nonempty ↔ 0 ≤ ∑ m, windCap m := by
  rw [aggErrorInterval_def, Set.nonempty_Icc]
  have hsum : ∑ m, (windCap m - f m) = ∑ m, windCap m - ∑ m, f m :=
    Finset.sum_sub_distrib _ _
  rw [hsum]
  constructor <;> intro h <;> linarith

/-- Nonemptiness of `aggErrorInterval f windCap` whenever installed wind capacities are
nonnegative. -/
theorem nonempty_aggErrorInterval [Fintype W] {f windCap : W → ℝ}
    (hcap : ∀ m, 0 ≤ windCap m) :
    (aggErrorInterval f windCap).Nonempty :=
  (aggErrorInterval_nonempty_iff f windCap).mpr (Finset.sum_nonneg fun m _ ↦ hcap m)

/-- Summation of pointwise forecast-error bounds maps `condWindSupport` into `aggErrorInterval`. -/
theorem aggWindError_mem_aggErrorInterval_of_bounds [Fintype W] {f windCap ω : W → ℝ}
    (hω : ∀ m, -f m ≤ ω m ∧ ω m ≤ windCap m - f m) :
    aggWindError ω ∈ aggErrorInterval f windCap := by
  rw [mem_aggErrorInterval_iff, aggWindError_def]
  refine ⟨?_, Finset.sum_le_sum fun m _ ↦ (hω m).2⟩
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_le_sum fun m _ ↦ (hω m).1

/-- Any `ω ∈ condWindSupport f windCap` has aggregate forecast error in `aggErrorInterval`. -/
theorem aggWindError_mem_aggErrorInterval [Fintype W] {f windCap : W → ℝ}
    {ω : PiLp 1 (fun _ : W ↦ ℝ)} (hω : ω ∈ condWindSupport f windCap) :
    aggWindError (WithLp.ofLp ω) ∈ aggErrorInterval f windCap :=
  aggWindError_mem_aggErrorInterval_of_bounds hω

/-- Exact surjectivity of the aggregate-error map onto `aggErrorInterval f windCap` whenever
installed wind capacities are nonnegative. -/
theorem image_aggWindError_condWindSupport [Fintype W] {f windCap : W → ℝ}
    (hcap : ∀ m, 0 ≤ windCap m) :
    (fun ω : PiLp 1 (fun _ : W ↦ ℝ) ↦ aggWindError (WithLp.ofLp ω)) ''
        condWindSupport f windCap =
      aggErrorInterval f windCap := by
  refine Set.Subset.antisymm ?_ fun Ω hΩ ↦ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    exact aggWindError_mem_aggErrorInterval hω
  · rw [mem_aggErrorInterval_iff] at hΩ
    have hsum_nonneg : 0 ≤ ∑ m, windCap m := Finset.sum_nonneg fun m _ ↦ hcap m
    have hdiff : ∑ m, (windCap m - f m) = ∑ m, windCap m - ∑ m, f m :=
      Finset.sum_sub_distrib _ _
    rcases eq_or_lt_of_le hsum_nonneg with hzero | hpos
    · have hΩ_eq : Ω = -∑ m, f m := by linarith
      refine ⟨WithLp.toLp 1 (fun m ↦ -f m), fun m ↦ ?_, ?_⟩
      · simp [hcap m]
      · dsimp only
        rw [aggWindError_def, Finset.sum_neg_distrib, hΩ_eq]
    · set t : ℝ := (Ω + ∑ m, f m) / ∑ m, windCap m
      have ht0 : 0 ≤ t := div_nonneg (by linarith [hΩ.1]) hpos.le
      have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith [hΩ.2, hdiff])
      refine ⟨WithLp.toLp 1 (fun m ↦ (1 - t) * (-f m) + t * (windCap m - f m)),
        fun m ↦ ?_, ?_⟩
      · rw [PiLp.toLp_apply]
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
        have hle : -f m ≤ windCap m - f m := by linarith [hcap m]
        have hlo : -f m ≤ (1 - t) * (-f m) + t * (windCap m - f m) := by
          calc -f m = (1 - t) * (-f m) + t * (-f m) := by ring
            _ ≤ (1 - t) * (-f m) + t * (windCap m - f m) :=
                add_le_add le_rfl (mul_le_mul_of_nonneg_left hle ht0)
        have hhi : (1 - t) * (-f m) + t * (windCap m - f m) ≤ windCap m - f m := by
          calc (1 - t) * (-f m) + t * (windCap m - f m)
              ≤ (1 - t) * (windCap m - f m) + t * (windCap m - f m) :=
                add_le_add (mul_le_mul_of_nonneg_left hle h1t) le_rfl
            _ = windCap m - f m := by ring
        exact ⟨hlo, hhi⟩
      · dsimp only
        rw [aggWindError_def]
        calc ∑ m : W, ((1 - t) * (-f m) + t * (windCap m - f m))
            = (1 - t) * (-∑ m, f m) + t * (∑ m, windCap m - ∑ m, f m) := by
                simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_neg_distrib,
                  ← Finset.sum_sub_distrib]
          _ = -(∑ m, f m) + t * ∑ m, windCap m := by ring
          _ = -(∑ m, f m) + (Ω + ∑ m, f m) := by
                rw [div_mul_cancel₀ _ hpos.ne']
          _ = Ω := by ring

/-- Aggregate contextual event `\widetilde{Ξ}_Ω = {(z, Ω) | z = z^* ∧ Ω ∈ [\underline{Ω},
\overline{Ω}]}` in `WithLp 1 (Z × ℝ)`. -/
@[expose] def contextAggEvent [Fintype W] (zStar : Z) (f windCap : W → ℝ) :
    Set (WithLp 1 (Z × ℝ)) :=
  {ξ | ξ.fst = zStar ∧ ξ.snd ∈ aggErrorInterval f windCap}

/-- Definitional equality for `contextAggEvent`. -/
theorem contextAggEvent_def [Fintype W] (zStar : Z) (f windCap : W → ℝ) :
    contextAggEvent zStar f windCap =
      {ξ | ξ.fst = zStar ∧ ξ.snd ∈ aggErrorInterval f windCap} :=
  rfl

/-- Membership characterization for `contextAggEvent`. -/
@[grind =]
theorem mem_contextAggEvent_iff [Fintype W] (zStar : Z) (f windCap : W → ℝ)
    (ξ : WithLp 1 (Z × ℝ)) :
    ξ ∈ contextAggEvent zStar f windCap ↔
      ξ.fst = zStar ∧ ξ.snd ∈ aggErrorInterval f windCap :=
  Iff.rfl

/-- Compactness of `contextAggEvent zStar f windCap` when `Z` is a topological space. -/
theorem isCompact_contextAggEvent [TopologicalSpace Z] [Fintype W]
    (zStar : Z) (f windCap : W → ℝ) :
    IsCompact (contextAggEvent zStar f windCap) := by
  have hprod : IsCompact ({zStar} ×ˢ aggErrorInterval f windCap) :=
    isCompact_singleton.prod (isCompact_aggErrorInterval f windCap)
  have hset : contextAggEvent zStar f windCap =
      (WithLp.homeomorphProd 1 Z ℝ) ⁻¹' ({zStar} ×ˢ aggErrorInterval f windCap) := by
    ext ξ
    simp [contextAggEvent_def, WithLp.homeomorphProd, Set.mem_prod]
  rw [hset]
  exact (WithLp.homeomorphProd 1 Z ℝ).isCompact_preimage.mpr hprod

/-- Closedness of `contextAggEvent zStar f windCap` when `Z` is a T2 space. -/
theorem isClosed_contextAggEvent [TopologicalSpace Z] [T2Space Z] [Fintype W]
    (zStar : Z) (f windCap : W → ℝ) :
    IsClosed (contextAggEvent zStar f windCap) := by
  have hset : contextAggEvent zStar f windCap =
      (WithLp.homeomorphProd 1 Z ℝ) ⁻¹' ({zStar} ×ˢ aggErrorInterval f windCap) := by
    ext ξ
    simp [contextAggEvent_def, WithLp.homeomorphProd, Set.mem_prod]
  rw [hset]
  exact (isClosed_singleton.prod (isClosed_aggErrorInterval f windCap)).preimage
    (WithLp.homeomorphProd 1 Z ℝ).continuous

/-- Convexity of `contextAggEvent zStar f windCap` over any real vector space `Z`. -/
theorem convex_contextAggEvent [AddCommGroup Z] [Module ℝ Z] [Fintype W]
    (zStar : Z) (f windCap : W → ℝ) :
    Convex ℝ (contextAggEvent zStar f windCap) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  refine ⟨?_, ?_⟩
  · rw [WithLp.add_fst, WithLp.smul_fst, WithLp.smul_fst, hξ₁.1, hξ₂.1, ← add_smul, hab, one_smul]
  · rw [WithLp.add_snd, WithLp.smul_snd, WithLp.smul_snd]
    exact convex_aggErrorInterval f windCap hξ₁.2 hξ₂.2 ha hb hab

/-- Characterization of nonemptiness of `contextAggEvent zStar f windCap`. -/
theorem contextAggEvent_nonempty_iff [Fintype W] (zStar : Z) (f windCap : W → ℝ) :
    (contextAggEvent zStar f windCap).Nonempty ↔ 0 ≤ ∑ m, windCap m := by
  refine ⟨fun ⟨ξ, hξ⟩ ↦ (aggErrorInterval_nonempty_iff f windCap).mp ⟨ξ.snd, hξ.2⟩, fun h ↦ ?_⟩
  obtain ⟨Ω, hΩ⟩ := (aggErrorInterval_nonempty_iff f windCap).mpr h
  exact ⟨WithLp.toLp 1 (zStar, Ω), rfl, hΩ⟩

/-- Nonemptiness of `contextAggEvent zStar f windCap` whenever installed wind capacities are
nonnegative. -/
theorem nonempty_contextAggEvent [Fintype W] (zStar : Z) {f windCap : W → ℝ}
    (hcap : ∀ m, 0 ≤ windCap m) :
    (contextAggEvent zStar f windCap).Nonempty :=
  (contextAggEvent_nonempty_iff zStar f windCap).mpr (Finset.sum_nonneg fun m _ ↦ hcap m)

end ContextualSupport

/-! ### Appendix B: Real-time re-dispatch problem -/

section RealTime

variable {B L G W : Type*}

/-- Real-time re-dispatch feasibility predicate for recourse `y = (r, Δd, Δω)` given grid
`grid`, wind forecast `f`, forward decision `x`, and realized forecast error `ωHat`. -/
@[expose] def IsRealTimeFeasible [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ωHat : W → ℝ)
    (y : RealTimeDecision B G W) : Prop :=
  (∀ b, 0 ≤ y.deltaD b ∧ y.deltaD b ≤ grid.load b) ∧
    (∀ m, 0 ≤ y.deltaW m ∧ y.deltaW m ≤ f m + ωHat m) ∧
    (∀ j, -x.rDown j ≤ y.r j ∧ y.r j ≤ x.rUp j) ∧
    ((∑ j, y.r j) + (∑ b, y.deltaD b) + (∑ m, (ωHat m - y.deltaW m)) = 0) ∧
    (∀ l, -grid.lineCap l ≤
        (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
          grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ∧
      (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
        grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ≤ grid.lineCap l)

/-- Definitional equality for `IsRealTimeFeasible`. -/
theorem isRealTimeFeasible_def [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ωHat : W → ℝ)
    (y : RealTimeDecision B G W) :
    IsRealTimeFeasible grid f x ωHat y =
      ((∀ b, 0 ≤ y.deltaD b ∧ y.deltaD b ≤ grid.load b) ∧
        (∀ m, 0 ≤ y.deltaW m ∧ y.deltaW m ≤ f m + ωHat m) ∧
        (∀ j, -x.rDown j ≤ y.r j ∧ y.r j ≤ x.rUp j) ∧
        ((∑ j, y.r j) + (∑ b, y.deltaD b) + (∑ m, (ωHat m - y.deltaW m)) = 0) ∧
        (∀ l, -grid.lineCap l ≤
            (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
              grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ∧
          (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
            grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ≤ grid.lineCap l)) :=
  rfl

/-- Logical equivalence unfolding `IsRealTimeFeasible`. -/
@[grind =]
theorem isRealTimeFeasible_iff [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (f : W → ℝ) (x : DispatchDecision G) (ωHat : W → ℝ)
    (y : RealTimeDecision B G W) :
    IsRealTimeFeasible grid f x ωHat y ↔
      (∀ b, 0 ≤ y.deltaD b ∧ y.deltaD b ≤ grid.load b) ∧
        (∀ m, 0 ≤ y.deltaW m ∧ y.deltaW m ≤ f m + ωHat m) ∧
        (∀ j, -x.rDown j ≤ y.r j ∧ y.r j ≤ x.rUp j) ∧
        ((∑ j, y.r j) + (∑ b, y.deltaD b) + (∑ m, (ωHat m - y.deltaW m)) = 0) ∧
        (∀ l, -grid.lineCap l ≤
            (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
              grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ∧
          (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
            grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ≤ grid.lineCap l) :=
  (isRealTimeFeasible_def grid f x ωHat y).to_iff

/-- Load-shedding bounds `0 ≤ Δd_b ≤ L_b` for real-time feasibility. -/
theorem IsRealTimeFeasible.loadShed_bounds [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    {y : RealTimeDecision B G W} (hy : IsRealTimeFeasible grid f x ωHat y) (b : B) :
    0 ≤ y.deltaD b ∧ y.deltaD b ≤ grid.load b :=
  hy.1 b

/-- Wind-spillage bounds `0 ≤ Δω_m ≤ f_m + \hat{ω}_m` for real-time feasibility. -/
theorem IsRealTimeFeasible.windSpill_bounds [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    {y : RealTimeDecision B G W} (hy : IsRealTimeFeasible grid f x ωHat y) (m : W) :
    0 ≤ y.deltaW m ∧ y.deltaW m ≤ f m + ωHat m :=
  hy.2.1 m

/-- Real-time deployed reserve bounds `-r_j^D ≤ r_j ≤ r_j^U`. -/
theorem IsRealTimeFeasible.reserve_bounds [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    {y : RealTimeDecision B G W} (hy : IsRealTimeFeasible grid f x ωHat y) (j : G) :
    -x.rDown j ≤ y.r j ∧ y.r j ≤ x.rUp j :=
  hy.2.2.1 j

/-- Real-time power balance equation. -/
theorem IsRealTimeFeasible.powerBalance [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    {y : RealTimeDecision B G W} (hy : IsRealTimeFeasible grid f x ωHat y) :
    (∑ j, y.r j) + (∑ b, y.deltaD b) + (∑ m, (ωHat m - y.deltaW m)) = 0 :=
  hy.2.2.2.1

/-- Real-time transmission line thermal limits. -/
theorem IsRealTimeFeasible.flow_bounds [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    {y : RealTimeDecision B G W} (hy : IsRealTimeFeasible grid f x ωHat y) (l : L) :
    -grid.lineCap l ≤
        (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
          grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ∧
      (grid.ptdfGen *ᵥ (x.g + y.r) + grid.ptdfWind *ᵥ (f + ωHat - y.deltaW) -
        grid.ptdfBus *ᵥ (grid.load - y.deltaD)) l ≤ grid.lineCap l :=
  hy.2.2.2.2 l

/-- Total real-time re-dispatch objective cost:
`C(g + r) + ⟨c^{\mathrm{shed}}, Δd⟩ + ⟨c^D, r^D⟩ + ⟨c^U, r^U⟩`. -/
@[expose] noncomputable def realTimeCost [Fintype B] [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (y : RealTimeDecision B G W) : ℝ :=
  totalGenCost grid (x.g + y.r) + dotProduct grid.shedCost y.deltaD +
    dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp

/-- Definitional unfolding of `realTimeCost`. -/
theorem realTimeCost_def [Fintype B] [Fintype G]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (y : RealTimeDecision B G W) :
    realTimeCost grid x y =
      totalGenCost grid (x.g + y.r) + dotProduct grid.shedCost y.deltaD +
        dotProduct grid.costDown x.rDown + dotProduct grid.costUp x.rUp :=
  rfl

/-- Under zero curtailment and affine reserve deployment, `realTimeCost` coincides with
`dispatchOpCost`. -/
theorem realTimeCost_affine_eq_dispatchOpCost [Fintype B] [Fintype G] [Fintype W]
    (grid : PowerGrid B L G W) (x : DispatchDecision G) (ωHat : W → ℝ) :
    realTimeCost grid x ⟨deployedReserve x ωHat, 0, 0⟩ = dispatchOpCost grid x ωHat := by
  have hgen : x.g + deployedReserve x ωHat = actualGen x ωHat := rfl
  simp [realTimeCost_def grid, dispatchOpCost_def grid x, hgen, dotProduct]

/-- Zero-curtailment recourse theorem: if `x` is deterministically feasible, loads and realized
wind outputs are nonnegative, and the affine reserve policy satisfies reserve and transmission line
limits at `ωHat`, then `⟨deployedReserve x ωHat, 0, 0⟩` is real-time feasible with zero load
shedding and zero wind spillage. -/
theorem isRealTimeFeasible_zero_curtailment_of_affine [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    (hx : IsDeterministicFeasible grid f x) (hload : 0 ≤ grid.load) (hwind : 0 ≤ f + ωHat)
    (hres : ReserveWithinLimits x ωHat) (hflow : LineFlowsWithinLimits grid f x ωHat) :
    IsRealTimeFeasible grid f x ωHat ⟨deployedReserve x ωHat, 0, 0⟩ := by
  rw [isRealTimeFeasible_iff]
  refine ⟨fun b ↦ ⟨le_rfl, hload b⟩, fun m ↦ ⟨le_rfl, hwind m⟩, hres, ?_, ?_⟩
  · simp only [Pi.zero_apply, sub_zero, Finset.sum_const_zero, add_zero]
    rw [sum_deployedReserve, hx.2.2.2.1, neg_one_mul, aggWindError_def, neg_add_cancel]
  · intro l
    have hgen : x.g + deployedReserve x ωHat = actualGen x ωHat := rfl
    simpa only [hgen, sub_zero] using hflow l

/-- Corollary of `isRealTimeFeasible_zero_curtailment_of_affine` for a physical grid and any
realization `ωHat` in `condWindSupport f grid.windCap`. -/
theorem isRealTimeFeasible_zero_curtailment_of_mem_condWindSupport
    [Fintype B] [Fintype G] [Fintype W]
    {grid : PowerGrid B L G W} {f : W → ℝ} {x : DispatchDecision G} {ωHat : W → ℝ}
    (hgrid : IsPhysicalGrid grid) (hx : IsDeterministicFeasible grid f x)
    (hsupp : WithLp.toLp 1 ωHat ∈ condWindSupport f grid.windCap)
    (hres : ReserveWithinLimits x ωHat) (hflow : LineFlowsWithinLimits grid f x ωHat) :
    IsRealTimeFeasible grid f x ωHat ⟨deployedReserve x ωHat, 0, 0⟩ :=
  isRealTimeFeasible_zero_curtailment_of_affine hx (fun b ↦ hgrid.load_nonneg b)
    (fun m ↦ show 0 ≤ f m + ωHat m by linarith [(hsupp m).1]) hres hflow

end RealTime

/-! ### Non-degenerate 3-bus, 2-line, 2-generator, 2-wind-plant witness -/

section Witness

/-- Concrete 3-bus radial DC network (`Bus 0 → Bus 1 → Bus 2`, slack at Bus 2) with 2 lines,
2 conventional generators (2 cost blocks each), and 2 wind plants. -/
@[expose] noncomputable def sampleThreeBusGrid : PowerGrid (Fin 3) (Fin 2) (Fin 2) (Fin 2) where
  load := ![20, 30, 50]
  gMin := ![10, 10]
  gMax := ![60, 70]
  lineCap := ![40, 60]
  ptdfGen := Matrix.of fun l j ↦ if l = 0 then (if j = 0 then 1 else 0) else 1
  ptdfWind := Matrix.of fun l m ↦ if l = 0 then (if m = 0 then 1 else 0) else 1
  ptdfBus := Matrix.of fun l b ↦
    if l = 0 then (if b = 0 then 1 else 0) else (if b = 2 then 0 else 1)
  windCap := ![30, 40]
  costDown := ![5, 6]
  costUp := ![7, 8]
  numBlocks := fun _ ↦ 2
  blockSlope := fun j s ↦ if j = 0 then (if s = 0 then 10 else 20) else (if s = 0 then 12 else 25)
  blockIntercept := fun j s ↦
    if j = 0 then (if s = 0 then 0 else -250) else (if s = 0 then 0 else -390)
  shedCost := ![500, 500, 500]

/-- Concrete wind forecast `f = ![15, 25]` [MW] for `sampleThreeBusGrid`. -/
@[expose] noncomputable def sampleForecast : Fin 2 → ℝ := ![15, 25]

/-- Concrete feasible dispatch decision for `sampleThreeBusGrid` and `sampleForecast`:
`g = ![25, 35]`, `β = ![1/2, 1/2]`, `r^D = ![10, 10]`, `r^U = ![15, 15]`. -/
@[expose] noncomputable def sampleDispatch : DispatchDecision (Fin 2) where
  g := ![25, 35]
  beta := ![1 / 2, 1 / 2]
  rDown := ![10, 10]
  rUp := ![15, 15]

/-- Concrete wind forecast error `ωHat = ![-4, 2]` [MW] inside `condWindSupport`. -/
@[expose] noncomputable def sampleWindError : Fin 2 → ℝ := ![-4, 2]

/-- `sampleThreeBusGrid` satisfies all physical grid axioms. -/
theorem isPhysicalGrid_sampleThreeBusGrid : IsPhysicalGrid sampleThreeBusGrid := by
  rw [isPhysicalGrid_iff]
  refine ⟨fun m ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun l ↦ ?_, fun b ↦ ?_, fun j ↦ ⟨?_, ?_⟩⟩
  · fin_cases m <;> norm_num [sampleThreeBusGrid]
  · fin_cases j <;> norm_num [sampleThreeBusGrid]
  · fin_cases j <;> norm_num [sampleThreeBusGrid]
  · fin_cases l <;> norm_num [sampleThreeBusGrid]
  · fin_cases b <;> norm_num [sampleThreeBusGrid]
  · fin_cases j <;> norm_num [sampleThreeBusGrid]
  · fin_cases j <;> norm_num [sampleThreeBusGrid]

/-- `sampleDispatch` is deterministically feasible for `sampleThreeBusGrid` and `sampleForecast`.
-/
theorem isDeterministicFeasible_sampleDispatch :
    IsDeterministicFeasible sampleThreeBusGrid sampleForecast sampleDispatch := by
  rw [isDeterministicFeasible_iff]
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, ?_, ?_, fun j ↦ ?_⟩
  · fin_cases j <;> norm_num [sampleThreeBusGrid, sampleDispatch]
  · fin_cases j <;> norm_num [sampleThreeBusGrid, sampleDispatch]
  · norm_num [sampleThreeBusGrid, sampleForecast, sampleDispatch, Fin.sum_univ_two,
      Fin.sum_univ_three]
  · norm_num [sampleDispatch, Fin.sum_univ_two]
  · fin_cases j <;> norm_num [sampleDispatch]

/-- `sampleWindError` belongs to `condWindSupport sampleForecast sampleThreeBusGrid.windCap`. -/
theorem sampleWindError_mem_condWindSupport :
    WithLp.toLp 1 sampleWindError ∈
      condWindSupport sampleForecast sampleThreeBusGrid.windCap := by
  intro m
  fin_cases m <;> norm_num [sampleThreeBusGrid, sampleForecast, sampleWindError, PiLp.toLp_apply]

/-- `sampleDispatch` satisfies the affine reserve limits at `sampleWindError`. -/
theorem reserveWithinLimits_sampleWindError :
    ReserveWithinLimits sampleDispatch sampleWindError := by
  intro j
  have hagg : aggWindError sampleWindError = -2 := by
    rw [aggWindError_def]
    norm_num [sampleWindError, Fin.sum_univ_two]
  fin_cases j <;> norm_num [sampleDispatch, hagg]

/-- `sampleDispatch` satisfies the DC transmission line limits at `sampleWindError`. -/
theorem lineFlowsWithinLimits_sampleWindError :
    LineFlowsWithinLimits sampleThreeBusGrid sampleForecast sampleDispatch sampleWindError := by
  intro l
  have hagg : aggWindError sampleWindError = -2 := by
    rw [aggWindError_def]
    norm_num [sampleWindError, Fin.sum_univ_two]
  have hact : actualGen sampleDispatch sampleWindError = ![26, 36] := by
    ext j
    fin_cases j <;> norm_num [sampleDispatch, hagg]
  have hwind : sampleForecast + sampleWindError = ![11, 27] := by
    ext m
    fin_cases m <;> norm_num [sampleForecast, sampleWindError]
  rw [hact, hwind]
  dsimp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.sub_apply]
  fin_cases l
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num [sampleThreeBusGrid, Fin.isValue]
  · rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num [sampleThreeBusGrid, Fin.isValue]

/-- Zero-curtailment real-time feasibility witness for `sampleThreeBusGrid` at `sampleWindError`.
-/
theorem isRealTimeFeasible_sampleWindError :
    IsRealTimeFeasible sampleThreeBusGrid sampleForecast sampleDispatch sampleWindError
      ⟨deployedReserve sampleDispatch sampleWindError, 0, 0⟩ :=
  isRealTimeFeasible_zero_curtailment_of_mem_condWindSupport isPhysicalGrid_sampleThreeBusGrid
    isDeterministicFeasible_sampleDispatch sampleWindError_mem_condWindSupport
    reserveWithinLimits_sampleWindError lineFlowsWithinLimits_sampleWindError

/-- Exact evaluation of `dispatchOpCost` on `sampleThreeBusGrid` at `sampleWindError`, verifying
activation of the second piecewise-linear block on both generators (`270 + 510 + 110 + 225 = 1115`).
-/
theorem dispatchOpCost_sampleWindError :
    dispatchOpCost sampleThreeBusGrid sampleDispatch sampleWindError = 1115 := by
  have hagg : aggWindError sampleWindError = -2 := by
    rw [aggWindError_def]
    norm_num [sampleWindError, Fin.sum_univ_two]
  have hact0 : actualGen sampleDispatch sampleWindError 0 = 26 := by
    norm_num [sampleDispatch, hagg]
  have hact1 : actualGen sampleDispatch sampleWindError 1 = 36 := by
    norm_num [sampleDispatch, hagg]
  have hc0 : genBlockCost sampleThreeBusGrid 0 26 = 270 := by
    refine le_antisymm ?_ ?_
    · rw [genBlockCost_le_iff _ _ _ _ (by norm_num [sampleThreeBusGrid])]
      rintro ⟨_ | _ | s, hs⟩
      · simp [sampleThreeBusGrid]; norm_num
      · simp [sampleThreeBusGrid]; norm_num
      · dsimp [sampleThreeBusGrid] at hs; omega
    · have h1 := block_le_genBlockCost sampleThreeBusGrid 0 26
        ⟨1, by simp [sampleThreeBusGrid]⟩
      have hval : sampleThreeBusGrid.blockSlope 0 ⟨1, by simp [sampleThreeBusGrid]⟩ * 26 +
          sampleThreeBusGrid.blockIntercept 0 ⟨1, by simp [sampleThreeBusGrid]⟩ = 270 := by
        simp [sampleThreeBusGrid]; norm_num
      linarith [h1, hval]
  have hc1 : genBlockCost sampleThreeBusGrid 1 36 = 510 := by
    refine le_antisymm ?_ ?_
    · rw [genBlockCost_le_iff _ _ _ _ (by norm_num [sampleThreeBusGrid])]
      rintro ⟨_ | _ | s, hs⟩
      · simp [sampleThreeBusGrid]; norm_num
      · simp [sampleThreeBusGrid]; norm_num
      · dsimp [sampleThreeBusGrid] at hs; omega
    · have h1 := block_le_genBlockCost sampleThreeBusGrid 1 36
        ⟨1, by simp [sampleThreeBusGrid]⟩
      have hval : sampleThreeBusGrid.blockSlope 1 ⟨1, by simp [sampleThreeBusGrid]⟩ * 36 +
          sampleThreeBusGrid.blockIntercept 1 ⟨1, by simp [sampleThreeBusGrid]⟩ = 510 := by
        simp [sampleThreeBusGrid]; norm_num
      linarith [h1, hval]
  rw [dispatchOpCost_def, totalGenCost_def, Fin.sum_univ_two, hact0, hact1, hc0, hc1]
  norm_num [dotProduct, Fin.sum_univ_two, sampleThreeBusGrid, sampleDispatch]

/-- Non-tautology witness: a large positive wind error `![12, 12]` violates downward reserve
capacity `-r_0^D = -10` on `sampleDispatch`. -/
theorem not_reserveWithinLimits_sampleOverflow :
    ¬ ReserveWithinLimits sampleDispatch ![12, 12] := by
  intro h
  have h0 := (h 0).1
  have hagg : aggWindError (![12, 12] : Fin 2 → ℝ) = 24 := by
    rw [aggWindError_def]
    norm_num [Fin.sum_univ_two]
  norm_num [sampleDispatch, hagg] at h0

/-- Sharpness witness for `[Nonempty W]` in `randomPowerBalance_iff_deterministic`: when `W` is
empty (`Empty`), every `ω : Empty → ℝ` satisfies `RandomPowerBalance` whenever deterministic
balance holds, even if `∑ j, x.beta j ≠ 1`. -/
theorem randomPowerBalance_empty_wind_not_sum_beta_witness :
    let grid : PowerGrid (Fin 1) (Fin 1) (Fin 1) Empty :=
      { load := fun _ ↦ 10
        gMin := fun _ ↦ 0
        gMax := fun _ ↦ 20
        lineCap := fun _ ↦ 20
        ptdfGen := 0
        ptdfWind := 0
        ptdfBus := 0
        windCap := Empty.elim
        costDown := fun _ ↦ 1
        costUp := fun _ ↦ 1
        numBlocks := fun _ ↦ 1
        blockSlope := fun _ _ ↦ 1
        blockIntercept := fun _ _ ↦ 0
        shedCost := fun _ ↦ 100 }
    let x : DispatchDecision (Fin 1) :=
      { g := fun _ ↦ 10, beta := fun _ ↦ 0, rDown := fun _ ↦ 0, rUp := fun _ ↦ 0 }
    (∀ ω : Empty → ℝ, RandomPowerBalance grid Empty.elim x ω) ∧
      ∑ j : Fin 1, x.beta j ≠ 1 := by
  intro grid x
  refine ⟨fun ω ↦ ?_, by simp [x]⟩
  rw [randomPowerBalance_iff]
  have hagg : aggWindError ω = 0 := by rw [aggWindError_def]; simp
  simp [grid, x, hagg]

end Witness

end Papers.arxiv_2109_07896.DCOPF
