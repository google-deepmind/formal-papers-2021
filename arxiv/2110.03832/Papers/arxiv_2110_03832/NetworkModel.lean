module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshan N. Patil, Rydell Walthall,
   Stephen D. Boyles, "Budget-constrained rail electrification modeling using symmetric traffic
   assignment -- a North American case study", arXiv:2110.03832,
   https://arxiv.org/abs/2110.03832, DOI: https://doi.org/10.1061/(ASCE)IS.1943-555X.0000682.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Combinatorics.Quiver.Path

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rail Electrification Network Design Model and Cost Formulae

Formalizes the network representation, parallel diesel-electric sub-link expansion,
cost formulae, bilevel rail network design problem (RNDP) constraints, budget-scaling
equivalence, and yard-to-yard candidate corridor pruning from Sections 3, 4, and 6 of
Patil, Walthall, and Boyles (`arXiv:2110.03832`, `Revised_manuscript_v1.tex`).

## Main declarations

- `RailNetwork`, `SublinkMode`, `SplitLink`: directed freight rail network and its
  parallel diesel/electric sub-link expansion.
- `dieselSublinkCost`, `electricSublinkCost`, `totalSplitLinkCost_eq`: non-separable
  shared congestion cost plus separable mode-specific fuel/resistance cost.
- `linkElectrificationCost`, `bprDelay`, `generalizedLinkCost`, `totalResistance`,
  `requiredPower`: capital upgrade cost (Eq. (10)), BPR-type rail link delay (Eq. (11)),
  generalized per-ton cost (Eq. (13)), train resistance (Eq. (14)), and mechanical power
  (Eq. (15)).
- `IsBudgetFeasible`, `IsLowerLevelFlowFeasible`, `isBudgetFeasible_scale_iff`: bilevel
  RNDP feasibility constraints (Eqs. (1)–(9)) and equivalence between scaling upgrade costs
  and scaling the capital budget.
- `HasNoIntermediateYard`, `candidateCorridor_iff`: characterization of candidate
  electrification corridors via yard-pruned shortest paths.

## Source correspondence

`Revised_manuscript_v1.tex` (`arXiv:2110.03832v2`), Sections 3, 4, and 6.

## Formalization Notes

See `README.md` (`## Formalization Notes`) for the curve-resistance constant in
`totalResistance`.
-/

public section

namespace Papers.arxiv_2110_03832

/-- Operating traction mode for a split sub-link in the parallel network expansion. -/
inductive SublinkMode : Type
  | diesel
  | electric
  deriving DecidableEq, Repr

instance instFintypeSublinkMode : Fintype SublinkMode where
  elems := {.diesel, .electric}
  complete x := by cases x <;> simp

@[simp]
theorem fintype_card_sublinkMode : Fintype.card SublinkMode = 2 := by rfl

/-- Parallel sub-link index `A × SublinkMode` splitting each physical link into a diesel
sub-link and an electric sub-link. -/
abbrev SplitLink (A : Type*) := A × SublinkMode

/-- The diesel sub-link corresponding to physical link `i`. -/
def dieselLink {A : Type*} (i : A) : SplitLink A := (i, .diesel)

/-- The electric sub-link corresponding to physical link `i`. -/
def electricLink {A : Type*} (i : A) : SplitLink A := (i, .electric)

@[simp]
theorem dieselLink_def {A : Type*} (i : A) : dieselLink i = (i, .diesel) := by rfl

@[simp]
theorem electricLink_def {A : Type*} (i : A) : electricLink i = (i, .electric) := by rfl

theorem dieselLink_ne_electricLink {A : Type*} (i j : A) :
    dieselLink i ≠ electricLink j := by
  simp [dieselLink, electricLink]

theorem fintype_card_splitLink (A : Type*) [Fintype A] :
    Fintype.card (SplitLink A) = 2 * Fintype.card A := by
  rw [Fintype.card_prod, fintype_card_sublinkMode, Nat.mul_comm]

/-- Directed freight rail network data for the budget-constrained rail electrification
network design problem. -/
structure RailNetwork (V A : Type*) where
  /-- Tail node of each directed physical link. -/
  src : A → V
  /-- Head node of each directed physical link. -/
  dst : A → V
  /-- Subset `A^E ⊆ A` of candidate links eligible for electrification. -/
  electrifiable : Set A
  /-- Subset of yard nodes equipped for diesel-electric switching. -/
  yards : Set V
  /-- Physical link length `l_i`. -/
  length : A → ℝ
  /-- Link capacity `u_i` (tons per day). -/
  capacity : A → ℝ
  /-- Free-flow travel time `t_i^0`. -/
  freeFlowTime : A → ℝ
  /-- Capital electrification cost `c_i^e`. -/
  upgradeCost : A → ℝ
  /-- Mode-switching cost `w_u` at node `u`. -/
  switchCost : V → ℝ
  /-- Origin-destination demand `d_{rs}` (tons per day). -/
  demand : V → V → ℝ

/-- Total physical flow `x_i = x_{Di} + x_{Ei}` on link `i`. -/
def physicalLinkFlow {A : Type*} (x : SplitLink A → ℝ) (i : A) : ℝ :=
  x (dieselLink i) + x (electricLink i)

theorem physicalLinkFlow_def {A : Type*} (x : SplitLink A → ℝ) (i : A) :
    physicalLinkFlow x i = x (dieselLink i) + x (electricLink i) := by rfl

/-- Generalized cost on the diesel sub-link of a parallel pair, combining shared congestion
cost `c'(x_D + x_E)` and diesel fuel/resistance cost `c''_D(x_D)`. -/
def dieselSublinkCost (cShared cDiesel : ℝ → ℝ) (xD xE : ℝ) : ℝ :=
  cShared (xD + xE) + cDiesel xD

/-- Generalized cost on the electric sub-link of a parallel pair, combining shared congestion
cost `c'(x_D + x_E)` and electric fuel/resistance cost `c''_E(x_E)`. -/
def electricSublinkCost (cShared cElec : ℝ → ℝ) (xE xD : ℝ) : ℝ :=
  cShared (xD + xE) + cElec xE

theorem dieselSublinkCost_def (cShared cDiesel : ℝ → ℝ) (xD xE : ℝ) :
    dieselSublinkCost cShared cDiesel xD xE = cShared (xD + xE) + cDiesel xD := by rfl

theorem electricSublinkCost_def (cShared cElec : ℝ → ℝ) (xE xD : ℝ) :
    electricSublinkCost cShared cElec xE xD = cShared (xD + xE) + cElec xE := by rfl

/-- Sum of diesel and electric sub-link costs on a physical link:
`c_D(x_D, x_E) + c_E(x_E, x_D) = 2 c'(x_D + x_E) + c''_D(x_D) + c''_E(x_E)`. -/
theorem totalSplitLinkCost_eq (cShared cDiesel cElec : ℝ → ℝ) (xD xE : ℝ) :
    dieselSublinkCost cShared cDiesel xD xE + electricSublinkCost cShared cElec xE xD =
      2 * cShared (xD + xE) + cDiesel xD + cElec xE := by
  simp only [dieselSublinkCost_def, electricSublinkCost_def]
  ring

/-- Unit electrification rate parameters for ideal (`min`) and worst (`max`) terrain across
overhead contact system (OCS), substations, transmission lines, and public works. -/
structure ElectrificationRateParams where
  /-- Ideal-terrain OCS cost per unit length. -/
  ocsMin : ℝ
  /-- Worst-terrain OCS cost per unit length. -/
  ocsMax : ℝ
  /-- Ideal-terrain electrical substation cost per unit length. -/
  subMin : ℝ
  /-- Worst-terrain electrical substation cost per unit length. -/
  subMax : ℝ
  /-- Ideal-terrain transmission line cost per unit length. -/
  trnMin : ℝ
  /-- Worst-terrain transmission line cost per unit length. -/
  trnMax : ℝ
  /-- Ideal-terrain public works cost per unit length. -/
  pubMin : ℝ
  /-- Worst-terrain public works cost per unit length. -/
  pubMax : ℝ

/-- Normalized terrain roughness factor `(α - α_min) / (α_max - α_min)`. -/
noncomputable def normalizedTerrainFactor (α αMin αMax : ℝ) : ℝ :=
  (α - αMin) / (αMax - αMin)

theorem normalizedTerrainFactor_def (α αMin αMax : ℝ) :
    normalizedTerrainFactor α αMin αMax = (α - αMin) / (αMax - αMin) := by rfl

theorem normalizedTerrainFactor_mem_Icc {α αMin αMax : ℝ}
    (hlt : αMin < αMax) (hα : α ∈ Set.Icc αMin αMax) :
    normalizedTerrainFactor α αMin αMax ∈ Set.Icc 0 1 := by
  have hden : 0 < αMax - αMin := sub_pos.mpr hlt
  refine ⟨div_nonneg (sub_nonneg.mpr hα.1) hden.le, ?_⟩
  rw [normalizedTerrainFactor_def, div_le_one hden]
  linarith [hα.2]

/-- Link electrification capital cost `c_i^e` as a terrain-interpolated combination of ideal
and worst unit rates plus link signaling replacement cost (Section 4.1, Eq. (10)). -/
noncomputable def linkElectrificationCost (p : ElectrificationRateParams)
    (αMin αMax l α cSignal : ℝ) : ℝ :=
  let τ := normalizedTerrainFactor α αMin αMax
  let maxSum := p.ocsMax + p.subMax + p.trnMax + p.pubMax
  let minSum := p.ocsMin + p.subMin + p.trnMin + p.pubMin
  l * (τ * maxSum + (1 - τ) * minSum + cSignal)

theorem linkElectrificationCost_nonneg {p : ElectrificationRateParams}
    {αMin αMax l α cSignal : ℝ}
    (hlt : αMin < αMax) (hα : α ∈ Set.Icc αMin αMax)
    (hl : 0 ≤ l) (hsig : 0 ≤ cSignal)
    (hmin : 0 ≤ p.ocsMin + p.subMin + p.trnMin + p.pubMin)
    (hmax : 0 ≤ p.ocsMax + p.subMax + p.trnMax + p.pubMax) :
    0 ≤ linkElectrificationCost p αMin αMax l α cSignal := by
  have hτ := normalizedTerrainFactor_mem_Icc hlt hα
  dsimp only [linkElectrificationCost]
  refine mul_nonneg hl ?_
  have h1 : 0 ≤ normalizedTerrainFactor α αMin αMax *
      (p.ocsMax + p.subMax + p.trnMax + p.pubMax) := mul_nonneg hτ.1 hmax
  have h2 : 0 ≤ (1 - normalizedTerrainFactor α αMin αMax) *
      (p.ocsMin + p.subMin + p.trnMin + p.pubMin) := mul_nonneg (sub_nonneg.mpr hτ.2) hmin
  linarith

/-- Bureau of Public Roads (BPR) rail link travel-time delay function
`t_i(x) = t_i^0 (1 + (x / u_i)^β)` with real exponent `β`. -/
noncomputable def bprDelay (t₀ u β x : ℝ) : ℝ :=
  t₀ * (1 + (x / u) ^ β)

/-- Polynomial-exponent BPR rail link travel-time delay function
`t_i(x) = t_i^0 (1 + (x / u_i)^β)` for natural number exponent `β` (e.g. `β = 4`). -/
noncomputable def bprDelayNat (t₀ u : ℝ) (β : ℕ) (x : ℝ) : ℝ :=
  t₀ * (1 + (x / u) ^ β)

theorem bprDelayNat_def (t₀ u : ℝ) (β : ℕ) (x : ℝ) :
    bprDelayNat t₀ u β x = t₀ * (1 + (x / u) ^ β) := by rfl

theorem bprDelay_natCast (t₀ u : ℝ) (β : ℕ) (x : ℝ) :
    bprDelay t₀ u (β : ℝ) x = bprDelayNat t₀ u β x := by
  simp [bprDelay, bprDelayNat]

/-- Generalized per-ton link cost (Eq. (13)) separating congestion-dependent crew/cargo
time cost from fixed free-flow fuel/energy cost. -/
noncomputable def generalizedLinkCost
    (t t₀ crewRate cargoRate power eta fuelCost nC mCargo : ℝ) : ℝ :=
  (t * (crewRate + cargoRate) + t₀ * (power / eta) * fuelCost) / (nC * mCargo)

theorem generalizedLinkCost_def
    (t t₀ crewRate cargoRate power eta fuelCost nC mCargo : ℝ) :
    generalizedLinkCost t t₀ crewRate cargoRate power eta fuelCost nC mCargo =
      (t * (crewRate + cargoRate) + t₀ * (power / eta) * fuelCost) / (nC * mCargo) := by rfl

/-- Additive decomposition of Eq. (13) into a flow-dependent congestion cost term and
a flow-independent fuel/resistance cost term. -/
theorem generalizedLinkCost_decomp
    (t t₀ crewRate cargoRate power eta fuelCost nC mCargo : ℝ) :
    generalizedLinkCost t t₀ crewRate cargoRate power eta fuelCost nC mCargo =
      t * (crewRate + cargoRate) / (nC * mCargo) +
        t₀ * (power / eta) * fuelCost / (nC * mCargo) := by
  simp only [generalizedLinkCost_def, add_div]

/-- Average train consist parameters used in the track resistance model (Sec. 4.3). -/
structure TrainUnitParams where
  /-- Number of locomotives `n_L`. -/
  numLocomotives : ℕ
  /-- Number of railcars `n_C`. -/
  numRailcars : ℕ
  /-- Individual locomotive mass `m_L` (tons). -/
  locomotiveMass : ℝ
  /-- Individual railcar tare mass `m_c` (tons). -/
  railcarTareMass : ℝ
  /-- Cargo mass per railcar `m_{cargo}` (tons). -/
  cargoMassPerCar : ℝ
  /-- Bearing resistance coefficient `a`. -/
  bearingCoeffA : ℝ
  /-- Bearing resistance axle coefficient `b`. -/
  bearingCoeffB : ℝ
  /-- Locomotive flange resistance coefficient `B_L`. -/
  flangeCoeffLoco : ℝ
  /-- Railcar flange resistance coefficient `B_C`. -/
  flangeCoeffCar : ℝ
  /-- Aerodynamic drag coefficient sum `∑ K_k`. -/
  totalAeroCoeff : ℝ
  /-- Total axle count `∑ N_{ax,k}`. -/
  totalAxles : ℝ
  /-- Gravitational acceleration `g`. -/
  gravity : ℝ

/-- Link-specific physical operating parameters for resistance and power calculations. -/
structure LinkResistanceParams where
  /-- Air density adjustment factor `k_{a,i}`. -/
  airFactor : ℝ
  /-- Track quality flange adjustment factor `k_{f,i}`. -/
  flangeFactor : ℝ
  /-- Train operating speed `v_i` (m/s). -/
  speed : ℝ
  /-- Average track grade `gr_i`. -/
  grade : ℝ
  /-- Average radius of curvature `r_i` (m). -/
  curveRadius : ℝ
  /-- Brake resistance `R_{brake, i}`. -/
  brakeResistance : ℝ
  /-- Average acceleration `a` along the link. -/
  acceleration : ℝ

/-- Total loaded train mass `m_T = n_L m_L + n_C (m_c + m_{cargo})`. -/
def totalTrainMass (tp : TrainUnitParams) : ℝ :=
  (tp.numLocomotives : ℝ) * tp.locomotiveMass +
    (tp.numRailcars : ℝ) * (tp.railcarTareMass + tp.cargoMassPerCar)

/-- Total average train resistance `R_i` (Eq. (14)). -/
noncomputable def totalResistance (tp : TrainUnitParams) (lp : LinkResistanceParams) : ℝ :=
  let mT := totalTrainMass tp
  (tp.bearingCoeffA * mT + tp.bearingCoeffB * tp.totalAxles +
      tp.totalAeroCoeff * lp.airFactor * lp.speed ^ 2) +
    lp.speed * (tp.flangeCoeffLoco * (tp.numLocomotives : ℝ) +
      tp.flangeCoeffCar * (tp.numRailcars : ℝ)) * lp.flangeFactor +
    mT * tp.gravity * lp.grade +
    0.45836 * mT * tp.gravity * Real.arcsin (15.24 / lp.curveRadius) +
    lp.brakeResistance + mT * lp.acceleration

/-- Mechanical power level `P_i = R_i v_i` required along link `i` (Eq. (15)). -/
def requiredPower (resistance speed : ℝ) : ℝ :=
  resistance * speed

/-- Upper-level binary decision and capital budget feasibility
(Eqs. (2) and (4)). -/
def IsBudgetFeasible {A : Type*} [Fintype A] (cE : A → ℝ) (B : ℝ) (y : A → ℝ) : Prop :=
  (∀ i, y i = 0 ∨ y i = 1) ∧ ∑ i : A, cE i * y i ≤ B

/-- Scaling all link electrification costs by `λ > 0` is equivalent to scaling the total
electrification budget by `λ` (Section 6). -/
theorem isBudgetFeasible_scale_iff {A : Type*} [Fintype A]
    (cE : A → ℝ) (B lam : ℝ) (hlam : 0 < lam) (y : A → ℝ) :
    IsBudgetFeasible (fun i ↦ lam * cE i) (lam * B) y ↔ IsBudgetFeasible cE B y := by
  refine and_congr_right fun _ ↦ ?_
  have hsum : ∑ i : A, lam * cE i * y i = lam * ∑ i : A, cE i * y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, mul_le_mul_iff_right₀ hlam]

/-- Scaling all link electrification costs by `λ > 0` at fixed budget `B` is equivalent to
dividing the budget by `λ` at unscaled costs. -/
theorem isBudgetFeasible_scale_cost_iff_div_budget {A : Type*} [Fintype A]
    (cE : A → ℝ) (B lam : ℝ) (hlam : 0 < lam) (y : A → ℝ) :
    IsBudgetFeasible (fun i ↦ lam * cE i) B y ↔ IsBudgetFeasible cE (B / lam) y := by
  have hB : B = lam * (B / lam) := (mul_div_cancel₀ B hlam.ne').symm
  conv_lhs => rw [hB]
  exact isBudgetFeasible_scale_iff cE (B / lam) lam hlam y

/-- Lower-level traffic assignment flow feasibility constraints
(Eqs. (6)–(9)): link-path flow incidence, electrification
activation `x_{Ei} ≤ M y_i`, OD demand satisfaction, and path flow non-negativity. -/
def IsLowerLevelFlowFeasible {V A P : Type*} [Fintype P]
    [DecidableEq (SplitLink A)]
    (net : RailNetwork V A) (paths : P → Finset (SplitLink A))
    (odPaths : V → V → Finset P) (bigM : ℝ)
    (y : A → ℝ) (x : SplitLink A → ℝ) (h : P → ℝ) : Prop :=
  (∀ a : SplitLink A, x a = ∑ π ∈ Finset.univ.filter (fun π ↦ a ∈ paths π), h π) ∧
  (∀ i ∈ net.electrifiable, x (electricLink i) ≤ bigM * y i) ∧
  (∀ r s : V, ∑ π ∈ odPaths r s, h π = net.demand r s) ∧
  (∀ π : P, 0 ≤ h π)

/-- Upper-level total system operational usage cost (Eq. (1)) summed over all
physical links and their diesel/electric sub-links. -/
def upperLevelUsageCost {A : Type*} [Fintype A]
    (cD cE : A → ℝ → ℝ → ℝ) (x : SplitLink A → ℝ) : ℝ :=
  ∑ i : A,
    (cD i (x (dieselLink i)) (x (electricLink i)) * x (dieselLink i) +
      cE i (x (electricLink i)) (x (dieselLink i)) * x (electricLink i))

/-- Total weight of a directed walk in a quiver with edge weights `w`. -/
def walkWeight {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ) :
    ∀ {u v : V}, Quiver.Path u v → ℝ
  | _, _, .nil => 0
  | _, _, .cons p e => walkWeight w p + w e

@[simp]
theorem walkWeight_nil {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ) (u : V) :
    walkWeight w (.nil : Quiver.Path u u) = 0 := by simp [walkWeight]

@[simp]
theorem walkWeight_cons {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ)
    {u v z : V} (p : Quiver.Path u v) (e : v ⟶ z) :
    walkWeight w (.cons p e) = walkWeight w p + w e := by simp [walkWeight]

/-- Inductive characterization of a walk having no intermediate vertex in `yards`:
every strictly intermediate vertex `z` along `u → ... → z → v` lies outside `yards`. -/
def HasNoIntermediateYard {V : Type*} [Quiver V] (yards : Set V) :
    ∀ {u v : V}, Quiver.Path u v → Prop
  | _, _, .nil => True
  | _, _, @Quiver.Path.cons _ _ _ z _ p _ =>
      HasNoIntermediateYard yards p ∧ (match p with | .nil => True | .cons _ _ => z ∉ yards)

/-- A walk `p` from `y₁` to `y₂` is an all-pairs shortest walk between `y₁` and `y₂`. -/
def IsShortestWalk {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ)
    {y₁ y₂ : V} (p : Quiver.Path y₁ y₂) : Prop :=
  ∀ q : Quiver.Path y₁ y₂, walkWeight w p ≤ walkWeight w q

/-- A walk `p` from `y₁` to `y₂` is a yard-pruned shortest walk (minimum weight among
walks between `y₁` and `y₂` with no intermediate yard). -/
def IsPrunedShortestWalk {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ)
    (yards : Set V) {y₁ y₂ : V} (p : Quiver.Path y₁ y₂) : Prop :=
  HasNoIntermediateYard yards p ∧
    ∀ q : Quiver.Path y₁ y₂, HasNoIntermediateYard yards q → walkWeight w p ≤ walkWeight w q

/-- Characterization of the Section 6 candidate corridor selection procedure: a walk
between yards belongs to both the unrestricted APSP set and the yard-pruned APSP set
if and only if it is a shortest walk with no intermediate yards. -/
theorem candidateCorridor_iff {V : Type*} [Quiver V] (w : ∀ {u v : V}, (u ⟶ v) → ℝ)
    (yards : Set V) {y₁ y₂ : V} (p : Quiver.Path y₁ y₂) :
    (IsShortestWalk w p ∧ IsPrunedShortestWalk w yards p) ↔
      (IsShortestWalk w p ∧ HasNoIntermediateYard yards p) := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun q _ ↦ h.1 q⟩⟩

end Papers.arxiv_2110_03832
