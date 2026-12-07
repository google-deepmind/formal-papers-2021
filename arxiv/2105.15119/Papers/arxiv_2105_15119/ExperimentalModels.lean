module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Paulo da Costa, Peter Verleijsdonk, Simon Voorberg, Alp Akcay, Stella Kapodistria,
Willem van Jaarsveld, and Yingqian Zhang, "Policies for the Dynamic Traveling Maintainer Problem
with Alerts", arXiv:2105.15119 (v1, dated 2021-05-31),
https://arxiv.org/abs/2105.15119. Original paper copyright (c) 2021 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2105_15119.GeometricMDP
public import Papers.arxiv_2105_15119.Model
public import Papers.arxiv_2105_15119.Trajectory
public import Papers.arxiv_2105_15119.TravelingMaintainer
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

/-!
# Dynamic Traveling Maintainer Problem with Alerts: Experimental Models and Observability

Formalization of the experimental machine-degradation models (`Q1`–`Q4`), cost structures
(`C1`–`C3`), benchmark asset networks (`M1-Q1` through `M6-Q2Q3Q4-C`), the shifted negative binomial
law of residual lifetime $T_m^{\mathrm{f}}$, and the full-observability collapse ($\mathbf{L}_0 =
\mathbf{L}_3$) of three-state `Q1` networks vs. strict phase censoring on `Q2`–`Q4` from da Costa et
al. (`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `degradationMatrix`, `degradationMatrix_nonneg`, `degradationMatrix_row_sum`,
  `matrixQ1`, `matrixQ2`, `matrixQ3`, `matrixQ4`: upper-bidiagonal geometric degradation matrix $Q$,
  row-stochasticity, and the four experimental transition matrices.
- `CostStructure`, `costC1`, `costC2`, `costC3`, `assetQ1`, `assetQ2`, `assetQ3`, `assetQ4`,
  `networkM1Q1`, `networkM1Q4`, `networkM2Q2Q3`, `networkM4Q2Q3`, `networkM6Q2Q3Q4`,
  `networkM6Q2Q3Q4Custom`: cost configurations, cost-ratio identities, single-asset models (bridged
  to `degradationMatrix` via `toReal_map_fst_machineStepPMF_eq_degradationMatrix`), and benchmark
  networks.
- `shiftedNegBinPMF`, `toMeasure_shiftedNegBinPMF`, `finSumPNatPMF_geometricPNatPMF`,
  `residualLifetimePMF_eq_shiftedNegBin`,
  `toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure`,
  `experimental_assets_residualLifetimeMeasure`, `assetQ1_residualLifetime_offByOne_witness`:
  shifted negative binomial distribution $r + \mathrm{NegBin}(r, p)$, exact measure pushforward
  bridge to `TauCeti.Probability.negativeBinomialMeasure`, finite geometric-sum convolution
  identity, residual-lifetime corollaries, and explicit counterexample to the printed upper
  summation index.
- `AssetDegradation.stateOfPhase`, `AssetDegradation.phaseOf_bijective_of_threeStates`,
  `exists_optimal_L0_of_threeState_geometric`,
  `not_injective_phaseOf_of_two_le_alertStates`: phase bijection and $\mathbf{L}_0 = \mathbf{L}_3$
  optimality equivalence on three-state (`Q1`) geometric networks vs. strict non-injectivity of
  `phaseOf` when `2 ≤ alertStates` (`Q2`–`Q4`).

## Source correspondence

In `numresults.tex` (`arXiv:2105.15119v2`):

- ``, `` (``, ``):
  `degradationMatrix`, `matrixQ1`, `matrixQ2`, `matrixQ3`, `matrixQ4`, `assetQ1`, `assetQ2`,
  `assetQ3`, `assetQ4`, `shiftedNegBinPMF`, `toMeasure_shiftedNegBinPMF`,
  `finSumPNatPMF_geometricPNatPMF`, `residualLifetimePMF_eq_shiftedNegBin`,
  `toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure`,
  `experimental_assets_residualLifetimeMeasure`,
  `AssetDegradation.phaseOf_bijective_of_threeStates`,
  `exists_optimal_L0_of_threeState_geometric`, `not_injective_phaseOf_of_two_le_alertStates`.
- ``: `CostStructure`, `costC1`, `costC2`, `costC3`,
  `costStructures_ordered_and_ratios`, `combinedCMCost_div_combinedPMCost_of_unit_duration`.
- Section 6.3 (`Asset networks`): `networkM1Q1`, `networkM1Q4`, `networkM2Q2Q3`, `networkM4Q2Q3`,
  `networkM6Q2Q3Q4`, `networkM6Q2Q3Q4Custom`.

## Formalization Notes

In `numresults.tex` (`arXiv:2105.15119v2`, dated 2021-05-31):

1. In Section 6.1 (line 6), for 1-based state indices $x_m^{\mathrm{h}} = 1$,
   $x_m^{\mathrm{a}} = 2$, and failed state $x_m^{\mathrm{f}}$, the residual lifetime display writes
   $T_m^{\mathrm{f}} = \sum_{k=2}^{x_m^{\mathrm{f}}} \mathrm{Geo}(p_m^{\mathrm{a}})
   \overset{\mathrm{d}}{=} x_m^{\mathrm{f}} - 2 + \mathrm{NegBin}(x_m^{\mathrm{f}} - 2,
   p_m^{\mathrm{a}})$. Because transitions occur only out of the non-failed alert states
   $\{2, \dots, x_m^{\mathrm{f}} - 1\}$, the sum has $x_m^{\mathrm{f}} - 2$ summands (matching the
   right-hand side) rather than $x_m^{\mathrm{f}} - 1$ summands ($\sum_{k=2}^{x_m^{\mathrm{f}} -
   1}$). On `assetQ1` ($x^{\mathrm{f}} = 3$), `assetQ1_residualLifetime_offByOne_witness` proves
   that $T_m^{\mathrm{f}}$ assigns mass $3/10 \ne 0$ to $1$, whereas the 2-term sum
   $\sum_{k=2}^{3} \mathrm{Geo}(3/10)$ assigns mass $0$ to $1$.
-/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119

open ProbabilityTheory

/-! ### Subsection 1: Geometric degradation matrix $Q$, `Q1`–`Q4`, `C1`–`C3`, and networks -/

/-- Upper-bidiagonal geometric degradation transition matrix $Q \in \mathbb{R}^{n \times n}$: for
non-failed states $i < n - 1$, $Q_{i,i} = 1 - p_i$ and $Q_{i,i+1} = p_i$; at the absorbing failed
state $n - 1$, $Q_{n-1,n-1} = 1$; all other entries vanish. -/
def degradationMatrix (n : ℕ) (p : Fin (n - 1) → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦
    if hi : i.1 + 1 < n then
      if j.1 = i.1 then 1 - p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
      else if j.1 = i.1 + 1 then p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
      else 0
    else if j = i then 1 else 0
lemma degradationMatrix_apply (n : ℕ) (p : Fin (n - 1) → ℝ) (i j : Fin n) :
    degradationMatrix n p i j =
      if hi : i.1 + 1 < n then
        if j.1 = i.1 then 1 - p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
        else if j.1 = i.1 + 1 then p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩
        else 0
      else if j = i then 1 else 0 := by rfl
@[simp] lemma degradationMatrix_diag_of_lt {n : ℕ} (p : Fin (n - 1) → ℝ) {i : Fin n}
    (hi : i.1 + 1 < n) :
    degradationMatrix n p i i = 1 - p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ := by
  simp [degradationMatrix_apply, hi]
@[simp] lemma degradationMatrix_superdiag_of_lt {n : ℕ} (p : Fin (n - 1) → ℝ) {i : Fin n}
    (hi : i.1 + 1 < n) :
    degradationMatrix n p i ⟨i.1 + 1, hi⟩ = p ⟨i.1, Nat.lt_sub_of_add_lt hi⟩ := by
  simp [degradationMatrix_apply, hi]
lemma degradationMatrix_last_diag {n : ℕ} (p : Fin (n - 1) → ℝ) (hn : 0 < n) :
    degradationMatrix n p ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
      ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = 1 := by
  simp [degradationMatrix_apply, show ¬ ((n - 1) + 1 < n) by omega]

/-- Entrywise nonnegativity of `degradationMatrix n p` whenever every $p_k \in [0, 1]$. -/
theorem degradationMatrix_nonneg {n : ℕ} {p : Fin (n - 1) → ℝ}
    (hp : ∀ k : Fin (n - 1), p k ∈ Set.Icc 0 1) (i j : Fin n) :
    0 ≤ degradationMatrix n p i j := by
  rw [degradationMatrix_apply]; split_ifs with hi
  exacts [sub_nonneg.mpr (hp ⟨i.1, Nat.lt_sub_of_add_lt hi⟩).2,
    (hp ⟨i.1, Nat.lt_sub_of_add_lt hi⟩).1, le_rfl, zero_le_one, le_rfl]

/-- Every row of `degradationMatrix n p` sums to $1$. -/
theorem degradationMatrix_row_sum (n : ℕ) (p : Fin (n - 1) → ℝ) (i : Fin n) :
    ∑ j : Fin n, degradationMatrix n p i j = 1 := by
  by_cases hi : i.1 + 1 < n
  · let i' : Fin n := ⟨i.1 + 1, hi⟩
    have hne : i ≠ i' := fun h ↦ Nat.succ_ne_self i.1 (congrArg Fin.val h).symm
    have hsub : ∑ j : Fin n, degradationMatrix n p i j =
        ∑ j ∈ ({i, i'} : Finset (Fin n)), degradationMatrix n p i j := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      simp [degradationMatrix_apply, hi, show j.1 ≠ i.1 from fun h ↦ hj.1 (Fin.ext h),
        show j.1 ≠ i.1 + 1 from fun h ↦ hj.2 (Fin.ext h)]
    rw [hsub, Finset.sum_pair hne, degradationMatrix_diag_of_lt p hi,
      degradationMatrix_superdiag_of_lt p hi, sub_add_cancel]
  · simp [show ∀ j : Fin n, degradationMatrix n p i j = if j = i then 1 else 0 from
      fun j ↦ by simp [degradationMatrix_apply, hi]]

/-- Experimental degradation matrix `Q1` ($3 \times 3$, $p^{\mathrm{h}} = 0.2$,
$p^{\mathrm{a}} = 0.3$). -/
noncomputable def matrixQ1 : Matrix (Fin 3) (Fin 3) ℝ := degradationMatrix 3 ![1 / 5, 3 / 10]
/-- Experimental degradation matrix `Q2` ($5 \times 5$, $p^{\mathrm{h}} = 0.2$,
$p^{\mathrm{a}} = 0.3$). -/
noncomputable def matrixQ2 : Matrix (Fin 5) (Fin 5) ℝ :=
  degradationMatrix 5 ![1 / 5, 3 / 10, 3 / 10, 3 / 10]
/-- Experimental degradation matrix `Q3` ($5 \times 5$, $p^{\mathrm{h}} = 0.2$,
$p^{\mathrm{a}} = 0.7$). -/
noncomputable def matrixQ3 : Matrix (Fin 5) (Fin 5) ℝ :=
  degradationMatrix 5 ![1 / 5, 7 / 10, 7 / 10, 7 / 10]
/-- Experimental degradation matrix `Q4` ($7 \times 7$, $p^{\mathrm{h}} = 0.2$,
$p^{\mathrm{a}} = 0.3$). -/
noncomputable def matrixQ4 : Matrix (Fin 7) (Fin 7) ℝ :=
  degradationMatrix 7 ![1 / 5, 3 / 10, 3 / 10, 3 / 10, 3 / 10, 3 / 10]

/-- Row-stochasticity of all four experimental degradation matrices `Q1`–`Q4`. -/
theorem experimental_matrices_row_stochastic :
    ((∀ i j, 0 ≤ matrixQ1 i j) ∧ ∀ i, ∑ j, matrixQ1 i j = 1) ∧
    ((∀ i j, 0 ≤ matrixQ2 i j) ∧ ∀ i, ∑ j, matrixQ2 i j = 1) ∧
    ((∀ i j, 0 ≤ matrixQ3 i j) ∧ ∀ i, ∑ j, matrixQ3 i j = 1) ∧
    ((∀ i j, 0 ≤ matrixQ4 i j) ∧ ∀ i, ∑ j, matrixQ4 i j = 1) := by
  refine ⟨⟨degradationMatrix_nonneg ?_, degradationMatrix_row_sum 3 _⟩,
    ⟨degradationMatrix_nonneg ?_, degradationMatrix_row_sum 5 _⟩,
    ⟨degradationMatrix_nonneg ?_, degradationMatrix_row_sum 5 _⟩,
    ⟨degradationMatrix_nonneg ?_, degradationMatrix_row_sum 7 _⟩⟩
  all_goals intro k; fin_cases k <;> constructor <;> norm_num

/-- Cost-parameter triple $(c^{\mathrm{PM}}, c^{\mathrm{CM}}, c^{\mathrm{DT}})$. -/
@[ext]
structure CostStructure where
  /-- Preventive maintenance initiation cost $c^{\mathrm{PM}} \in \mathbb{R}_{\ge 0}$. -/
  pmCost : NNReal
  /-- Corrective maintenance initiation cost $c^{\mathrm{CM}} \in \mathbb{R}_{\ge 0}$. -/
  cmCost : NNReal
  /-- Per-period downtime cost $c^{\mathrm{DT}} \in \mathbb{R}_{\ge 0}$. -/
  dtCost : NNReal

/-- Cost-ordering predicate $c^{\mathrm{PM}} \le c^{\mathrm{CM}}$ on `CostStructure`. -/
def CostStructure.IsCostOrdered (c : CostStructure) : Prop := c.pmCost ≤ c.cmCost
@[simp, grind =] lemma CostStructure.isCostOrdered_iff (c : CostStructure) :
    c.IsCostOrdered ↔ c.pmCost ≤ c.cmCost := by rfl
/-- Unit-duration corrective-to-preventive cycle cost ratio
$(c^{\mathrm{CM}} + c^{\mathrm{DT}}) / (c^{\mathrm{PM}} + c^{\mathrm{DT}})$. -/
noncomputable def CostStructure.unitDurationRatio (c : CostStructure) : ℝ :=
  ((c.cmCost : ℝ) + (c.dtCost : ℝ)) / ((c.pmCost : ℝ) + (c.dtCost : ℝ))
lemma CostStructure.unitDurationRatio_def (c : CostStructure) :
    c.unitDurationRatio = ((c.cmCost : ℝ) + (c.dtCost : ℝ)) / ((c.pmCost : ℝ) + (c.dtCost : ℝ)) :=
  by rfl
/-- Experimental cost structure `C1`: $(0, 9, 1)$. -/
noncomputable def costC1 : CostStructure := ⟨0, 9, 1⟩
/-- Experimental cost structure `C2`: $(1, 2, 10)$. -/
noncomputable def costC2 : CostStructure := ⟨1, 2, 10⟩
/-- Experimental cost structure `C3`: $(1, 4, 1)$. -/
noncomputable def costC3 : CostStructure := ⟨1, 4, 1⟩

/-- `IsCostOrdered` and exact cost ratios (`10`, `12 / 11`, `5 / 2`) for `C1`–`C3`. -/
theorem costStructures_ordered_and_ratios :
    costC1.IsCostOrdered ∧ costC2.IsCostOrdered ∧ costC3.IsCostOrdered ∧
      costC1.unitDurationRatio = 10 ∧
      costC2.unitDurationRatio = 12 / 11 ∧
      costC3.unitDurationRatio = 5 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [CostStructure.IsCostOrdered, CostStructure.unitDurationRatio, costC1, costC2, costC3]
theorem costC1_unitDurationRatio : costC1.unitDurationRatio = 10 :=
  costStructures_ordered_and_ratios.2.2.2.1
theorem costC2_unitDurationRatio : costC2.unitDurationRatio = 12 / 11 :=
  costStructures_ordered_and_ratios.2.2.2.2.1
theorem costC3_unitDurationRatio : costC3.unitDurationRatio = 5 / 2 :=
  costStructures_ordered_and_ratios.2.2.2.2.2

/-- When $t^{\mathrm{PM}} = t^{\mathrm{CM}} = 1$, the combined cycle cost ratio
$\bar{c}^{\mathrm{CM}} / \bar{c}^{\mathrm{PM}}$ equals
$(c^{\mathrm{CM}} + c^{\mathrm{DT}}) / (c^{\mathrm{PM}} + c^{\mathrm{DT}})$ for every $\gamma$. -/
theorem combinedCMCost_div_combinedPMCost_of_unit_duration (a : AssetDegradation)
    (hpm : a.pmDuration = 1) (hcm : a.cmDuration = 1) (γ : ℝ) :
    combinedCMCost a γ / combinedPMCost a γ =
      ((a.cmCost : ℝ) + (a.dtCost : ℝ)) / ((a.pmCost : ℝ) + (a.dtCost : ℝ)) := by
  simp [combinedCMCost_def, combinedPMCost_def, hpm, hcm]

/-- General experimental geometric asset constructor with `healthyStates = 1`, `alertStates` alert
stages, healthy transition probability `pH`, alert transition probability `pA`, unit maintenance
durations $t^{\mathrm{PM}} = t^{\mathrm{CM}} = 1$, and cost structure `c`. -/
noncomputable def mkExperimentalAsset (alertStates : ℕ+) {pH pA : ℝ}
    (hpH : pH ∈ Set.Ioo 0 1) (hpA : pA ∈ Set.Ioo 0 1) (c : CostStructure) : AssetDegradation where
  healthyStates := 1; alertStates := alertStates
  stepLaw x := if x.1 = 0 then geometricPNatPMF hpH else geometricPNatPMF hpA
  pmDuration := 1; cmDuration := 1
  pmCost := c.pmCost; cmCost := c.cmCost; dtCost := c.dtCost
/-- Single-asset model `Q1` ($3$ states: $1$ healthy, $1$ alert, $1$ failed; $p^{\mathrm{h}} = 1/5$,
$p^{\mathrm{a}} = 3/10$). -/
noncomputable def assetQ1 (c : CostStructure) : AssetDegradation :=
  mkExperimentalAsset 1 (pH := 1 / 5) (pA := 3 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c
/-- Single-asset model `Q2` ($5$ states: $1$ healthy, $3$ alert, $1$ failed; $p^{\mathrm{h}} = 1/5$,
$p^{\mathrm{a}} = 3/10$). -/
noncomputable def assetQ2 (c : CostStructure) : AssetDegradation :=
  mkExperimentalAsset 3 (pH := 1 / 5) (pA := 3 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c
/-- Single-asset model `Q3` ($5$ states: $1$ healthy, $3$ alert, $1$ failed; $p^{\mathrm{h}} = 1/5$,
$p^{\mathrm{a}} = 7/10$). -/
noncomputable def assetQ3 (c : CostStructure) : AssetDegradation :=
  mkExperimentalAsset 3 (pH := 1 / 5) (pA := 7 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c
/-- Single-asset model `Q4` ($7$ states: $1$ healthy, $5$ alert, $1$ failed; $p^{\mathrm{h}} = 1/5$,
$p^{\mathrm{a}} = 3/10$). -/
noncomputable def assetQ4 (c : CostStructure) : AssetDegradation :=
  mkExperimentalAsset 5 (pH := 1 / 5) (pA := 3 / 10)
    ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ c
@[simp] lemma numStates_assetQ1 (c : CostStructure) : (assetQ1 c).numStates = 3 := by rfl
@[simp] lemma numStates_assetQ2 (c : CostStructure) : (assetQ2 c).numStates = 5 := by rfl
@[simp] lemma numStates_assetQ3 (c : CostStructure) : (assetQ3 c).numStates = 5 := by rfl
@[simp] lemma numStates_assetQ4 (c : CostStructure) : (assetQ4 c).numStates = 7 := by rfl
@[simp] lemma alertStates_assetQ1 (c : CostStructure) : (assetQ1 c).alertStates = 1 := by rfl
@[simp] lemma alertStates_assetQ2 (c : CostStructure) : (assetQ2 c).alertStates = 3 := by rfl
@[simp] lemma alertStates_assetQ3 (c : CostStructure) : (assetQ3 c).alertStates = 3 := by rfl
@[simp] lemma alertStates_assetQ4 (c : CostStructure) : (assetQ4 c).alertStates = 5 := by rfl
lemma mkExperimentalAsset_isCostOrdered (alertStates : ℕ+) {pH pA : ℝ}
    (hpH : pH ∈ Set.Ioo 0 1) (hpA : pA ∈ Set.Ioo 0 1) {c : CostStructure}
    (hc : c.IsCostOrdered) : (mkExperimentalAsset alertStates hpH hpA c).IsCostOrdered := hc

private lemma pmf_map_fst_pure {α β : Type*} (a : α) (b : β) :
    (PMF.pure (a, b)).map Prod.fst = PMF.pure a := PMF.pure_map Prod.fst (a, b)

/-- Bridge between `degradationMatrix` and the DTMPA kernel `machineStepPMF`: for any machine $m$
with geometric sojourn probabilities $p$, when $m$ is not completing maintenance, the marginalized
next-state probability equals `degradationMatrix` entry `(h.state m, x')`. -/
theorem toReal_map_fst_machineStepPMF_eq_degradationMatrix {M : ℕ} {net : MaintenanceNetwork M}
    {h : HiddenState net} {m : Fin M}
    (hnc : ¬ (h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1))
    (p : Fin ((net.assets m).numStates - 1) → ℝ)
    (hp : ∀ x : Fin ((net.assets m).healthyStates + (net.assets m).alertStates),
      ∃ hpx : p ⟨x.1, by have hx := x.2; rw [AssetDegradation.numStates_def]; simp at hx; omega⟩ ∈
          Set.Ioo 0 1,
        (net.assets m).stepLaw x = geometricPNatPMF hpx)
    (x' : Fin (net.assets m).numStates) :
    (((machineStepPMF h m).map Prod.fst) x').toReal =
      degradationMatrix (net.assets m).numStates p (h.state m) x' := by
  by_cases hfail : h.state m = (net.assets m).failedIdx
  · rw [machineStepPMF_of_failed hnc hfail, pmf_map_fst_pure]
    have hnot : ¬ ((h.state m).1 + 1 < (net.assets m).numStates) := by
      have hnum := (net.assets m).numStates_def; rw [hfail, AssetDegradation.val_failedIdx]; omega
    rw [degradationMatrix_apply, dite_eq_right hnot, hfail, PMF.pure_apply]; split_ifs <;> simp
  · have hi : (h.state m).1 + 1 < (net.assets m).numStates := by
      have hlt := ((net.assets m).lt_failedIdx_iff_ne_failedIdx (h.state m)).mpr hfail
      rw [Fin.lt_def, AssetDegradation.val_failedIdx] at hlt
      have hnum := (net.assets m).numStates_def; omega
    obtain ⟨hpx, hstep⟩ := hp ((net.assets m).toNonFailed hfail)
    have hhaz : (net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m) =
        p ⟨(h.state m).1, Nat.lt_sub_of_add_lt hi⟩ :=
      (net.assets m).hazardProb_eq_of_stepLaw_geometric
        ((net.assets m).toNonFailed hfail) hpx hstep (h.elapsed m)
    rw [machineStepPMF_of_nonFailed hnc hfail]
    have hmap :
        (bernoulliChoicePMF ((net.assets m).succState hfail, 0) (h.state m, h.elapsed m + 1)
          ((net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m))
          ((net.assets m).hazardProb_nonneg _ _) ((net.assets m).hazardProb_le_one _ _)).map
          Prod.fst =
        bernoulliChoicePMF ((net.assets m).succState hfail) (h.state m)
          ((net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m))
          ((net.assets m).hazardProb_nonneg _ _) ((net.assets m).hazardProb_le_one _ _) := by
      classical
      ext z
      have hne_pair : ((net.assets m).succState hfail, (0 : ℕ)) ≠ (h.state m, h.elapsed m + 1) :=
        fun heq ↦ Nat.succ_ne_zero (h.elapsed m) (congrArg Prod.snd heq).symm
      rw [PMF.map_apply, bernoulliChoicePMF_apply,
        tsum_eq_sum (s := {((net.assets m).succState hfail, 0), (h.state m, h.elapsed m + 1)})]
      · rw [Finset.sum_pair hne_pair, bernoulliChoicePMF_apply_left hne_pair,
          bernoulliChoicePMF_apply_right hne_pair]
        dsimp only; split_ifs <;> rfl
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
        rw [bernoulliChoicePMF_apply_other hw.1 hw.2, ite_self]
    have hne_st : (net.assets m).succState hfail ≠ h.state m := fun heq ↦ by
      have := congrArg Fin.val heq; simp at this
    rw [hmap, degradationMatrix_apply, dite_eq_left hi]
    by_cases hx1 : x'.1 = (h.state m).1
    · rw [show x' = h.state m from Fin.ext hx1, bernoulliChoicePMF_apply_right hne_st,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ((net.assets m).hazardProb_le_one _ _)),
        ite_eq_left rfl, hhaz]
    · by_cases hx2 : x'.1 = (h.state m).1 + 1
      · rw [ite_eq_right hx1, ite_eq_left hx2,
          show x' = (net.assets m).succState hfail from Fin.ext hx2,
          bernoulliChoicePMF_apply_left hne_st,
          ENNReal.toReal_ofReal ((net.assets m).hazardProb_nonneg _ _), hhaz]
      · rw [ite_eq_right hx1, ite_eq_right hx2,
          bernoulliChoicePMF_apply_other (fun heq ↦ hx2 (congrArg Fin.val heq))
            (fun heq ↦ hx1 (congrArg Fin.val heq)), ENNReal.toReal_zero]

/-- Unit off-diagonal travel-time metric $\theta_{i,j} = \mathbf{1}_{\{i \ne j\}}$. -/
def unitTravelTime (M : ℕ) (i j : Fin M) : ℕ := if i = j then 0 else 1
/-- Single-asset benchmark network `M1-Q1`. -/
noncomputable def networkM1Q1 (c : CostStructure) : MaintenanceNetwork 1 where
  assets _ := assetQ1 c; travelTime := unitTravelTime 1
/-- Single-asset benchmark network `M1-Q4`. -/
noncomputable def networkM1Q4 (c : CostStructure) : MaintenanceNetwork 1 where
  assets _ := assetQ4 c; travelTime := unitTravelTime 1
/-- Two-asset benchmark network `M2-Q2Q3`. -/
noncomputable def networkM2Q2Q3 (c : CostStructure) : MaintenanceNetwork 2 where
  assets m := if m.1 < 1 then assetQ2 c else assetQ3 c; travelTime := unitTravelTime 2
/-- Four-asset benchmark network `M4-Q2Q3` (two `Q2` machines and two `Q3` machines). -/
noncomputable def networkM4Q2Q3 (c : CostStructure) : MaintenanceNetwork 4 where
  assets m := if m.1 < 2 then assetQ2 c else assetQ3 c; travelTime := unitTravelTime 4
/-- Six-asset benchmark network `M6-Q2Q3Q4` (two `Q2`, two `Q3`, and two `Q4` machines). -/
noncomputable def networkM6Q2Q3Q4 (c : CostStructure) : MaintenanceNetwork 6 where
  assets m := if m.1 < 2 then assetQ2 c else if m.1 < 4 then assetQ3 c else assetQ4 c
  travelTime := unitTravelTime 6
/-- Heterogeneous-cost six-asset benchmark network `M6-Q2Q3Q4-C`: `Q2` with `C2`, `Q3` with `C3`,
and `Q4` with `C1`. -/
noncomputable def networkM6Q2Q3Q4Custom : MaintenanceNetwork 6 where
  assets m :=
    if m.1 < 2 then assetQ2 costC2 else if m.1 < 4 then assetQ3 costC3 else assetQ4 costC1
  travelTime := unitTravelTime 6

private lemma mkExperimentalAsset_stepLaw_geometric (alertStates : ℕ+) {pH pA : ℝ}
    (hpH : pH ∈ Set.Ioo 0 1) (hpA : pA ∈ Set.Ioo 0 1) (c : CostStructure)
    (x : Fin ((mkExperimentalAsset alertStates hpH hpA c).healthyStates +
      (mkExperimentalAsset alertStates hpH hpA c).alertStates)) :
    ∃ (p : ℝ) (hp : p ∈ Set.Ioo 0 1),
      (mkExperimentalAsset alertStates hpH hpA c).stepLaw x = geometricPNatPMF hp := by
  change ∃ (p : ℝ) (hp : p ∈ Set.Ioo 0 1),
    (if x.1 = 0 then geometricPNatPMF hpH else geometricPNatPMF hpA) = geometricPNatPMF hp
  split_ifs; exacts [⟨pH, hpH, rfl⟩, ⟨pA, hpA, rfl⟩]

/-- Every benchmark asset network satisfies `IsGeometric` and `IsWithinDelayBound 1`. -/
theorem experimental_networks_geometric_and_delay_one (c : CostStructure) :
    ((networkM1Q1 c).IsGeometric ∧ (networkM1Q1 c).IsWithinDelayBound 1) ∧
    ((networkM1Q4 c).IsGeometric ∧ (networkM1Q4 c).IsWithinDelayBound 1) ∧
    ((networkM2Q2Q3 c).IsGeometric ∧ (networkM2Q2Q3 c).IsWithinDelayBound 1) ∧
    ((networkM4Q2Q3 c).IsGeometric ∧ (networkM4Q2Q3 c).IsWithinDelayBound 1) ∧
    ((networkM6Q2Q3Q4 c).IsGeometric ∧ (networkM6Q2Q3Q4 c).IsWithinDelayBound 1) ∧
    (networkM6Q2Q3Q4Custom.IsGeometric ∧ networkM6Q2Q3Q4Custom.IsWithinDelayBound 1) := by
  have hut (M : ℕ) (i j : Fin M) : unitTravelTime M i j ≤ 1 := by
    rw [unitTravelTime]; split_ifs <;> omega
  refine ⟨⟨fun _ x ↦ mkExperimentalAsset_stepLaw_geometric _ _ _ c x,
      ⟨hut 1, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun _ x ↦ mkExperimentalAsset_stepLaw_geometric _ _ _ c x,
      ⟨hut 1, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun m x ↦ by fin_cases m <;> exact mkExperimentalAsset_stepLaw_geometric _ _ _ c x,
      ⟨hut 2, fun m ↦ by fin_cases m <;> exact ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun m x ↦ by fin_cases m <;> exact mkExperimentalAsset_stepLaw_geometric _ _ _ c x,
      ⟨hut 4, fun m ↦ by fin_cases m <;> exact ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun m x ↦ by fin_cases m <;> exact mkExperimentalAsset_stepLaw_geometric _ _ _ c x,
      ⟨hut 6, fun m ↦ by fin_cases m <;> exact ⟨le_rfl, le_rfl⟩⟩⟩,
    ⟨fun m x ↦ by fin_cases m <;> exact mkExperimentalAsset_stepLaw_geometric _ _ _ _ x,
      ⟨hut 6, fun m ↦ by fin_cases m <;> exact ⟨le_rfl, le_rfl⟩⟩⟩⟩

/-! ### Subsection 2: Shifted negative binomial law of $T_m^{\mathrm{f}}$ and off-by-one witness -/

private lemma sum_range_choose_bottom (N m : ℕ) :
    ∑ j ∈ Finset.range N, j.choose m = N.choose (m + 1) := by
  induction N with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, Nat.add_comm, ← Nat.choose_succ_succ]

private lemma sum_Icc_sub_choose (m n : ℕ) (hmn : m + 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n - (m + 1)), (n - k - 1).choose m = (n - 1).choose (m + 1) := by
  have hbij : ∑ k ∈ Finset.Icc 1 (n - (m + 1)), (n - k - 1).choose m =
      ∑ j ∈ Finset.Ico m (n - 1), j.choose m := by
    refine Finset.sum_bij (fun k _ ↦ n - k - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
    · intro k₁ hk₁ k₂ hk₂ _; rw [Finset.mem_Icc] at hk₁ hk₂; omega
    · intro j hj; rw [Finset.mem_Ico] at hj
      exact ⟨n - 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hsub : ∑ j ∈ Finset.Ico m (n - 1), j.choose m =
      ∑ j ∈ Finset.range (n - 1), j.choose m := by
    refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) ?_
    intro j hj hnot
    exact Nat.choose_eq_zero_of_lt
      (by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico] at hnot; omega)
  rw [hbij, hsub, sum_range_choose_bottom]

private lemma pmf_map_pnat_val_apply (q : PMF ℕ+) (k : ℕ+) :
    (q.map PNat.val) (k : ℕ) = q k := by
  classical
  rw [PMF.map_apply, tsum_eq_single k]
  · simp
  · intro a ha; simp [show (k : ℕ) ≠ (a : ℕ) from fun h ↦ ha (PNat.eq h.symm)]

private lemma finSumPNatPMF_geometric_eq_mass (m : ℕ) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (n : ℕ) :
    finSumPNatPMF (fun _ : Fin (m + 1) ↦ geometricPNatPMF hp) n =
      if m + 1 ≤ n then
        ENNReal.ofReal ((Nat.choose (n - 1) m : ℝ) * p ^ (m + 1) * (1 - p) ^ (n - (m + 1)))
      else 0 := by
  have hp0 : 0 ≤ p := hp.1.le
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2.le
  induction m generalizing n with
  | zero =>
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn, finSumPNatPMF_succ_apply]
      simp_rw [finSumPNatPMF_zero]
      rw [Finset.sum_eq_single n]
      · let np : ℕ+ := ⟨n, hn⟩
        rw [Nat.sub_self, PMF.pure_apply_self, mul_one,
          show n = (np : ℕ) from rfl, pmf_map_pnat_val_apply _ np, geometricPNatPMF_apply]
        simp [np]
      · intro k hk hkn
        have hlt : k < n := lt_of_le_of_ne (Finset.mem_Icc.mp hk).2 hkn
        rw [PMF.pure_apply, ite_eq_right (by omega), mul_zero]
      · exact fun hmem ↦ absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hmem
    · rw [ite_eq_right hn, finSumPNatPMF_apply_of_lt _ (Nat.lt_of_not_ge hn)]
  | succ m ih =>
    by_cases hn : m + 2 ≤ n
    · rw [ite_eq_left hn, finSumPNatPMF_succ_apply]
      have hsub : ∑ k ∈ Finset.Icc 1 n,
            ((geometricPNatPMF hp).map PNat.val k) *
              finSumPNatPMF (fun _ : Fin (m + 1) ↦ geometricPNatPMF hp) (n - k) =
          ∑ k ∈ Finset.Icc 1 (n - (m + 1)),
            ((geometricPNatPMF hp).map PNat.val k) *
              finSumPNatPMF (fun _ : Fin (m + 1) ↦ geometricPNatPMF hp) (n - k) := by
        refine (Finset.sum_subset (fun k hk ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans (Nat.sub_le _ _)⟩) ?_).symm
        intro k hk hnot
        rw [finSumPNatPMF_apply_of_lt _ (by rw [Finset.mem_Icc] at hk hnot; omega), mul_zero]
      rw [hsub]
      have hterm : ∀ k ∈ Finset.Icc 1 (n - (m + 1)),
          ((geometricPNatPMF hp).map PNat.val k) *
              finSumPNatPMF (fun _ : Fin (m + 1) ↦ geometricPNatPMF hp) (n - k) =
            ENNReal.ofReal
              (((n - k - 1).choose m : ℝ) * (p ^ (m + 2) * (1 - p) ^ (n - (m + 2)))) := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        have hnk : m + 1 ≤ n - k := by omega
        let kp : ℕ+ := ⟨k, hk1⟩
        have hkp : (kp : ℕ) = k := rfl
        rw [← hkp, pmf_map_pnat_val_apply _ kp, geometricPNatPMF_apply, hkp, ih (n - k),
          ite_eq_left hnk, ← ENNReal.ofReal_mul (mul_nonneg hp0 (pow_nonneg h1p _))]
        congr 1; rw [show kp.1 = k from rfl]
        have hexp : (k - 1) + (n - k - (m + 1)) = n - (m + 2) := by omega
        calc (p * (1 - p) ^ (k - 1)) *
              (((n - k - 1).choose m : ℝ) * p ^ (m + 1) * (1 - p) ^ (n - k - (m + 1)))
            = ((n - k - 1).choose m : ℝ) * (p * p ^ (m + 1)) *
                ((1 - p) ^ (k - 1) * (1 - p) ^ (n - k - (m + 1))) := by ring
          _ = ((n - k - 1).choose m : ℝ) * (p ^ (m + 2) * (1 - p) ^ (n - (m + 2))) := by
                rw [← pow_succ', ← pow_add, hexp, mul_assoc]
      rw [Finset.sum_congr rfl hterm, ← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦
        mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg h1p _))),
        ← Finset.sum_mul, ← Nat.cast_sum, sum_Icc_sub_choose m n hn, mul_assoc]
    · rw [ite_eq_right hn, finSumPNatPMF_apply_of_lt _ (Nat.lt_of_not_ge hn)]

/-- Shifted negative binomial law $r + \mathrm{NegBin}(r, p)$ on $\mathbb{N}$ for $r \in
\mathbb{N}^+$ and $p \in (0, 1)$, assigning probability mass
$\binom{n - 1}{r - 1} p^r (1 - p)^{n - r}$ to $n \ge r$ and $0$ to $n < r$. -/
noncomputable def shiftedNegBinPMF (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : PMF ℕ :=
  ⟨fun n ↦
    if (r : ℕ) ≤ n then
      ENNReal.ofReal
        ((Nat.choose (n - 1) ((r : ℕ) - 1) : ℝ) * p ^ (r : ℕ) * (1 - p) ^ (n - (r : ℕ)))
    else 0, by
    have hr : (r : ℕ) = ((r : ℕ) - 1) + 1 := (Nat.sub_add_cancel r.2).symm
    have hfun : (fun n : ℕ ↦
        if (r : ℕ) ≤ n then
          ENNReal.ofReal
            ((Nat.choose (n - 1) ((r : ℕ) - 1) : ℝ) * p ^ (r : ℕ) * (1 - p) ^ (n - (r : ℕ)))
        else 0) =
        finSumPNatPMF (fun _ : Fin (((r : ℕ) - 1) + 1) ↦ geometricPNatPMF hp) := by
      funext n; rw [finSumPNatPMF_geometric_eq_mass ((r : ℕ) - 1) hp n, ← hr]
    rw [hfun]; exact (finSumPNatPMF (fun _ : Fin (((r : ℕ) - 1) + 1) ↦ geometricPNatPMF hp)).2⟩
@[simp, grind =] lemma shiftedNegBinPMF_apply (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (n : ℕ) :
    shiftedNegBinPMF r hp n =
      if (r : ℕ) ≤ n then
        ENNReal.ofReal
          ((Nat.choose (n - 1) ((r : ℕ) - 1) : ℝ) * p ^ (r : ℕ) * (1 - p) ^ (n - (r : ℕ)))
      else 0 := by rfl
lemma shiftedNegBinPMF_apply_of_lt (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {n : ℕ}
    (hn : n < (r : ℕ)) : shiftedNegBinPMF r hp n = 0 := by
  rw [shiftedNegBinPMF_apply, ite_eq_right (not_le.mpr hn)]
lemma shiftedNegBinPMF_apply_of_le (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {n : ℕ}
    (hn : (r : ℕ) ≤ n) : shiftedNegBinPMF r hp n =
      ENNReal.ofReal
        ((Nat.choose (n - 1) ((r : ℕ) - 1) : ℝ) * p ^ (r : ℕ) * (1 - p) ^ (n - (r : ℕ))) := by
  rw [shiftedNegBinPMF_apply, ite_eq_left hn]

/-- Shifted-argument mass formula $r + k \mapsto \binom{k + r - 1}{k} p^r (1 - p)^k$ exhibiting
`shiftedNegBinPMF r hp` as $r + \mathrm{NegBin}(r, p)$. -/
theorem shiftedNegBinPMF_add_apply (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (k : ℕ) :
    shiftedNegBinPMF r hp ((r : ℕ) + k) =
      ENNReal.ofReal ((Nat.choose (k + (r : ℕ) - 1) k : ℝ) * p ^ (r : ℕ) * (1 - p) ^ k) := by
  have hr : 1 ≤ (r : ℕ) := r.2
  rw [shiftedNegBinPMF_apply_of_le r hp (Nat.le_add_right (r : ℕ) k), Nat.add_sub_cancel_left]
  have h1 : (r : ℕ) + k - 1 = k + (r : ℕ) - 1 := by omega
  have h2 : k + (r : ℕ) - 1 - k = (r : ℕ) - 1 := by omega
  rw [h1, ← h2, Nat.choose_symm (by omega)]

/-- Measure-level identity identifying `(shiftedNegBinPMF r hp).toMeasure` with the pushforward of
`TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p` under `(r : ℕ) + ·`. -/
theorem toMeasure_shiftedNegBinPMF (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    (shiftedNegBinPMF r hp).toMeasure =
      (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p).map ((r : ℕ) + ·) := by
  refine Measure.ext_of_singleton fun n ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ n (measurableSet_singleton n),
    Measure.map_apply (measurable_of_countable _) (measurableSet_singleton n)]
  by_cases hn : n < (r : ℕ)
  · have hpre : ((r : ℕ) + ·) ⁻¹' {n} = ∅ :=
      Set.eq_empty_of_forall_notMem fun k hk ↦ by
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hk; omega
    rw [shiftedNegBinPMF_apply_of_lt r hp hn, hpre, measure_empty]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
    have hpre : ((r : ℕ) + ·) ⁻¹' {(r : ℕ) + k} = {k} := by
      ext j; simp only [Set.mem_preimage, Set.mem_singleton_iff]; omega
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg (r : ℕ)
    have _ : IsProbabilityMeasure (TauCeti.Probability.negativeBinomialMeasure (r : ℝ) p) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure hr0 hp.1 hp.2.le
    have hfin : TauCeti.Probability.negativeBinomialWeight (r : ℝ) p k ≠ ⊤ := by
      rw [← TauCeti.Probability.negativeBinomialMeasure_singleton hr0 hp.1 hp.2.le k]
      exact measure_ne_top _ _
    rw [shiftedNegBinPMF_add_apply r hp k, hpre,
      TauCeti.Probability.negativeBinomialMeasure_singleton hr0 hp.1 hp.2.le k,
      ← ENNReal.ofReal_toReal hfin,
      TauCeti.Probability.negativeBinomialWeight_toReal hr0 hp.1.le hp.2.le k,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff hr0 k]
    congr 1
    have hmc : Ring.multichoose ((r : ℕ) : ℝ) k = (Nat.choose (k + (r : ℕ) - 1) k : ℝ) := by
      have harg : ((r : ℕ) : ℝ) + (k : ℝ) - 1 = ((k + (r : ℕ) - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.le_trans r.2 (Nat.le_add_left (r : ℕ) k))]; push_cast; ring
      rw [Ring.multichoose_eq, harg, Ring.choose_natCast]
    rw [hmc, Real.rpow_eq_pow, Real.rpow_natCast]

/-- Sum of $r$ independent $\mathrm{Geo}(p)$ random variables on $\mathbb{N}^+$ has law
`shiftedNegBinPMF r hp`. -/
theorem finSumPNatPMF_geometricPNatPMF (r : ℕ+) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    finSumPNatPMF (fun _ : Fin r ↦ geometricPNatPMF hp) = shiftedNegBinPMF r hp := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero r.ne_zero
  ext n; have hr : (r : ℕ) = m + 1 := hm
  have hcast : finSumPNatPMF (fun _ : Fin (r : ℕ) ↦ geometricPNatPMF hp) n =
      finSumPNatPMF (fun _ : Fin (m + 1) ↦ geometricPNatPMF hp) n := by rw [hr]
  rw [hcast, finSumPNatPMF_geometric_eq_mass m hp n, shiftedNegBinPMF_apply, hr,
    Nat.add_sub_cancel]

/-- For any asset `a` whose `a.alertStates` alert-phase step laws all equal `geometricPNatPMF hp`,
the residual lifetime law `a.residualLifetimePMF` equals `shiftedNegBinPMF a.alertStates hp`. -/
theorem residualLifetimePMF_eq_shiftedNegBin (a : AssetDegradation) {p : ℝ}
    (hp : p ∈ Set.Ioo 0 1)
    (halert : ∀ j : Fin a.alertStates,
      a.stepLaw ⟨(a.healthyStates : ℕ) + j.1, by simp⟩ = geometricPNatPMF hp) :
    a.residualLifetimePMF = shiftedNegBinPMF a.alertStates hp := by
  rw [AssetDegradation.residualLifetimePMF_def]
  have hfun : (fun j : Fin a.alertStates ↦
      a.stepLaw ⟨(a.healthyStates : ℕ) + j.1, by simp⟩) =
      fun _ : Fin a.alertStates ↦ geometricPNatPMF hp := funext halert
  rw [hfun, finSumPNatPMF_geometricPNatPMF]

/-- For any asset `a` with geometric alert-phase step laws, `a.residualLifetimePMF.toMeasure`
equals the pushforward of `TauCeti.Probability.negativeBinomialMeasure (a.alertStates : ℝ) p` under
`(a.alertStates : ℕ) + ·`. -/
theorem toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure (a : AssetDegradation)
    {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (halert : ∀ j : Fin a.alertStates,
      a.stepLaw ⟨(a.healthyStates : ℕ) + j.1, by simp⟩ = geometricPNatPMF hp) :
    a.residualLifetimePMF.toMeasure =
      (TauCeti.Probability.negativeBinomialMeasure (a.alertStates : ℝ) p).map
        ((a.alertStates : ℕ) + ·) := by
  rw [residualLifetimePMF_eq_shiftedNegBin a hp halert, toMeasure_shiftedNegBinPMF]

/-- Explicit shifted negative binomial residual-lifetime laws for `assetQ1`–`assetQ4`. -/
theorem experimental_assets_residualLifetimePMF (c : CostStructure) :
    (assetQ1 c).residualLifetimePMF =
        shiftedNegBinPMF 1 (p := 3 / 10) ⟨by norm_num, by norm_num⟩ ∧
      (assetQ2 c).residualLifetimePMF =
        shiftedNegBinPMF 3 (p := 3 / 10) ⟨by norm_num, by norm_num⟩ ∧
      (assetQ3 c).residualLifetimePMF =
        shiftedNegBinPMF 3 (p := 7 / 10) ⟨by norm_num, by norm_num⟩ ∧
      (assetQ4 c).residualLifetimePMF =
        shiftedNegBinPMF 5 (p := 3 / 10) ⟨by norm_num, by norm_num⟩ := by
  refine ⟨residualLifetimePMF_eq_shiftedNegBin _ _ fun j ↦ ?_,
    residualLifetimePMF_eq_shiftedNegBin _ _ fun j ↦ ?_,
    residualLifetimePMF_eq_shiftedNegBin _ _ fun j ↦ ?_,
    residualLifetimePMF_eq_shiftedNegBin _ _ fun j ↦ ?_⟩
  all_goals change (if (1 : ℕ) + j.1 = 0 then _ else _) = _; exact ite_eq_right (by omega)

/-- Explicit `TauCeti.Probability.negativeBinomialMeasure` pushforward laws
$x_m^{\mathrm{f}} - 2 + \mathrm{NegBin}(x_m^{\mathrm{f}} - 2, p_m^{\mathrm{a}})$ (`r = 1, 3, 3, 5`)
for the residual lifetime measures of `assetQ1`–`assetQ4`. -/
theorem experimental_assets_residualLifetimeMeasure (c : CostStructure) :
    (assetQ1 c).residualLifetimePMF.toMeasure =
        (TauCeti.Probability.negativeBinomialMeasure 1 (3 / 10)).map (1 + ·) ∧
      (assetQ2 c).residualLifetimePMF.toMeasure =
        (TauCeti.Probability.negativeBinomialMeasure 3 (3 / 10)).map (3 + ·) ∧
      (assetQ3 c).residualLifetimePMF.toMeasure =
        (TauCeti.Probability.negativeBinomialMeasure 3 (7 / 10)).map (3 + ·) ∧
      (assetQ4 c).residualLifetimePMF.toMeasure =
        (TauCeti.Probability.negativeBinomialMeasure 5 (3 / 10)).map (5 + ·) := by
  have hp3 : (3 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp7 : (7 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure (assetQ1 c) hp3
      fun j ↦ by change (if (1 : ℕ) + j.1 = 0 then _ else _) = _; exact ite_eq_right (by omega)
  · simpa using toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure (assetQ2 c) hp3
      fun j ↦ by change (if (1 : ℕ) + j.1 = 0 then _ else _) = _; exact ite_eq_right (by omega)
  · simpa using toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure (assetQ3 c) hp7
      fun j ↦ by change (if (1 : ℕ) + j.1 = 0 then _ else _) = _; exact ite_eq_right (by omega)
  · simpa using toMeasure_residualLifetimePMF_eq_map_negativeBinomialMeasure (assetQ4 c) hp3
      fun j ↦ by change (if (1 : ℕ) + j.1 = 0 then _ else _) = _; exact ite_eq_right (by omega)

/-- Upper-index off-by-one discrepancy witness on `assetQ1 c` ($x^{\mathrm{h}} = 1$,
$x^{\mathrm{a}} = 2$, $x^{\mathrm{f}} = 3$, `alertStates = 1`): `residualLifetimePMF` equals
`shiftedNegBinPMF 1 hp` ($x^{\mathrm{f}} - 2 + \mathrm{NegBin}(x^{\mathrm{f}} - 2,
p^{\mathrm{a}})$) and assigns nonzero mass $3/10$ to $1$, whereas the 2-term sum
$\sum_{k=2}^{x^{\mathrm{f}}} \mathrm{Geo}(p^{\mathrm{a}})$ assigns mass $0$ to $1$. -/
theorem assetQ1_residualLifetime_offByOne_witness (c : CostStructure) :
    let hp : (3 / 10 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
    (assetQ1 c).residualLifetimePMF 1 = ENNReal.ofReal (3 / 10) ∧
      (assetQ1 c).residualLifetimePMF 1 ≠ 0 ∧
      finSumPNatPMF (fun _ : Fin 2 ↦ geometricPNatPMF hp) 1 = 0 ∧
      (assetQ1 c).residualLifetimePMF ≠ finSumPNatPMF (fun _ : Fin 2 ↦ geometricPNatPMF hp) := by
  intro hp
  have hres : (assetQ1 c).residualLifetimePMF = shiftedNegBinPMF 1 hp :=
    (experimental_assets_residualLifetimePMF c).1
  have h1 : (assetQ1 c).residualLifetimePMF 1 = ENNReal.ofReal (3 / 10) := by
    rw [hres, shiftedNegBinPMF_apply]; norm_num
  have hnz : (assetQ1 c).residualLifetimePMF 1 ≠ 0 := by
    rw [h1, ne_eq, ENNReal.ofReal_eq_zero, not_le]; norm_num
  have h2 : finSumPNatPMF (fun _ : Fin 2 ↦ geometricPNatPMF hp) 1 = 0 :=
    finSumPNatPMF_apply_of_lt _ (by decide)
  exact ⟨h1, hnz, h2, fun heq ↦ hnz (heq ▸ h2)⟩

/-! ### Subsection 3: Full observability of `Q1` networks vs. strict censoring of `Q2`–`Q4` -/

/-- Canonical section $\mathcal{X}_m \to \mathcal{N}_m$ sending `.healthy`, `.alert`, `.failed` to
`healthyIdx`, `alertIdx`, `failedIdx`. -/
def AssetDegradation.stateOfPhase (a : AssetDegradation) :
    DegradationPhase → Fin a.numStates
  | .healthy => a.healthyIdx | .alert => a.alertIdx | .failed => a.failedIdx
@[simp, grind =] lemma AssetDegradation.phaseOf_stateOfPhase (a : AssetDegradation)
    (ph : DegradationPhase) : a.phaseOf (a.stateOfPhase ph) = ph := by
  cases ph <;> simp [AssetDegradation.stateOfPhase]

/-- `a.phaseOf` is surjective for every `AssetDegradation`. -/
theorem AssetDegradation.phaseOf_surjective (a : AssetDegradation) :
    Function.Surjective a.phaseOf :=
  Function.RightInverse.surjective a.phaseOf_stateOfPhase

/-- When `a.healthyStates = 1` and `a.alertStates = 1` (`numStates = 3`, as in `Q1`),
`a.stateOfPhase` is a left inverse to `a.phaseOf`. -/
theorem AssetDegradation.stateOfPhase_phaseOf_of_threeStates {a : AssetDegradation}
    (hh : a.healthyStates = 1) (ha : a.alertStates = 1) (x : Fin a.numStates) :
    a.stateOfPhase (a.phaseOf x) = x := by
  have hnum : a.numStates = 3 := by rw [AssetDegradation.numStates_def, hh, ha]; rfl
  have halert : (a.alertIdx : ℕ) = 1 := by simp [hh]
  have hfail : (a.failedIdx : ℕ) = 2 := by simp [hh, ha]
  have hxlt : x.1 < 3 := hnum ▸ x.2
  rcases (show x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2 by omega) with hx0 | hx1 | hx2
  · rw [show x = a.healthyIdx from Fin.ext hx0, a.phaseOf_healthyIdx]; rfl
  · rw [show x = a.alertIdx from Fin.ext (hx1.trans halert.symm), a.phaseOf_alertIdx]; rfl
  · rw [show x = a.failedIdx from Fin.ext (hx2.trans hfail.symm), a.phaseOf_failedIdx]; rfl

/-- When `a.healthyStates = 1` and `a.alertStates = 1` (`Q1`), `a.phaseOf` is a bijection
($\mathcal{N}_m \simeq \mathcal{X}_m$). -/
theorem AssetDegradation.phaseOf_bijective_of_threeStates {a : AssetDegradation}
    (hh : a.healthyStates = 1) (ha : a.alertStates = 1) : Function.Bijective a.phaseOf :=
  ⟨Function.LeftInverse.injective (AssetDegradation.stateOfPhase_phaseOf_of_threeStates hh ha),
    a.phaseOf_surjective⟩

/-- Observable reconstruction of `FiniteHiddenState net maxDelay` via `stateOfPhase` on each
asset. -/
def obsToFiniteHidden {M : ℕ} (net : MaintenanceNetwork M) (maxDelay : ℕ) (o : ObsState M) :
    FiniteHiddenState net maxDelay where
  state m := (net.assets m).stateOfPhase (o.phase m)
  loc := o.loc; maintaining := o.maintaining
  remTime := ⟨min o.remTime maxDelay, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- When every asset has `healthyStates = 1` and `alertStates = 1`, `s.hidden.toFinite maxDelay`
factors through the censored observable state `s.toObsState`. -/
theorem toFinite_eq_obsToFiniteHidden_of_threeStates {M : ℕ} {net : MaintenanceNetwork M}
    (maxDelay : ℕ)
    (hstates : ∀ m : Fin M, (net.assets m).healthyStates = 1 ∧ (net.assets m).alertStates = 1)
    (s : NetworkState net) :
    s.hidden.toFinite maxDelay = obsToFiniteHidden net maxDelay s.toObsState := by
  refine FiniteHiddenState.ext (funext fun m ↦ ?_) rfl rfl rfl
  change s.hidden.state m = (net.assets m).stateOfPhase (s.toObsState.phase m)
  rw [NetworkState.toObsState_phase, HiddenState.obsPhase_apply]
  exact ((net.assets m).stateOfPhase_phaseOf_of_threeStates (hstates m).1 (hstates m).2
    (s.hidden.state m)).symm

/-- When every asset has `healthyStates = 1` and `alertStates = 1`, every stationary finite-state
policy `stationaryFinitePolicy net maxDelay d` is observable-measurable ($\mathbf{L}_0$). -/
theorem stationaryFinitePolicy_isObsMeasurable_of_threeStates {M : ℕ} {net : MaintenanceNetwork M}
    (maxDelay : ℕ)
    (hstates : ∀ m : Fin M, (net.assets m).healthyStates = 1 ∧ (net.assets m).alertStates = 1)
    (d : FiniteHiddenState net maxDelay → MaintAction M) :
    (stationaryFinitePolicy net maxDelay d).IsObsMeasurable := by
  intro t hs₁ hs₂ as hobs
  have heq := hobs ⟨t, Nat.lt_succ_self t⟩
  have hrem : (hs₁ ⟨t, Nat.lt_succ_self t⟩).hidden.remTime =
      (hs₂ ⟨t, Nat.lt_succ_self t⟩).hidden.remTime := congrArg ObsState.remTime heq
  have hloc : (hs₁ ⟨t, Nat.lt_succ_self t⟩).hidden.loc =
      (hs₂ ⟨t, Nat.lt_succ_self t⟩).hidden.loc := congrArg ObsState.loc heq
  have hfin : (hs₁ ⟨t, Nat.lt_succ_self t⟩).hidden.toFinite maxDelay =
      (hs₂ ⟨t, Nat.lt_succ_self t⟩).hidden.toFinite maxDelay := by
    rw [toFinite_eq_obsToFiniteHidden_of_threeStates maxDelay hstates,
      toFinite_eq_obsToFiniteHidden_of_threeStates maxDelay hstates, heq]
  simp only [stationaryFinitePolicy_choose, hrem, hloc, hfin]

/-- **Full-observability optimality collapse on three-state (`Q1`) geometric networks**: when every
asset has `healthyStates = 1` and `alertStates = 1`, `net.IsGeometric`, and
`net.IsWithinDelayBound maxDelay`, the optimal stationary $\mathbf{L}_3$ policy is
`IsObsMeasurable` ($\mathbf{L}_0$-eligible), and the optimal discounted cost infimum over
$\mathbf{L}_0$ policies equals the infimum over $\mathbf{L}_3$ policies. -/
theorem exists_optimal_L0_of_threeState_geometric {M : ℕ} (net : MaintenanceNetwork M)
    (maxDelay : ℕ)
    (hstates : ∀ m : Fin M, (net.assets m).healthyStates = 1 ∧ (net.assets m).alertStates = 1)
    (hgeom : net.IsGeometric) (hdelay : net.IsWithinDelayBound maxDelay)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ π : HistoryPolicy net,
      π.IsAllowedAt .L0 ∧ π.IsObsMeasurable ∧
      ∀ (s₀ : NetworkState net), s₀.hidden.remTime ≤ maxDelay →
        (∀ π' : HistoryPolicy net, π'.IsAdmissible →
          discountedPolicyCost net π γ s₀ ≤ discountedPolicyCost net π' γ s₀) ∧
        sInf {v : ℝ | ∃ π' : HistoryPolicy net,
            π'.IsAllowedAt .L0 ∧ v = discountedPolicyCost net π' γ s₀} =
          sInf {v : ℝ | ∃ π' : HistoryPolicy net,
            π'.IsAllowedAt .L3 ∧ v = discountedPolicyCost net π' γ s₀} := by
  obtain ⟨d, _, hpi_adm, _, _, hopt⟩ :=
    exists_optimal_stationary_geometric_L3 net maxDelay hgeom hdelay hγ0 hγ1
  let π := stationaryFinitePolicy net maxDelay d
  have hpi_obs : π.IsObsMeasurable :=
    stationaryFinitePolicy_isObsMeasurable_of_threeStates maxDelay hstates d
  have hpi_L0 : π.IsAllowedAt .L0 := ⟨hpi_adm, fun _ ↦ hpi_obs⟩
  refine ⟨π, hpi_L0, hpi_obs, fun s₀ hs₀ ↦ ?_⟩
  obtain ⟨_, hmin⟩ := hopt s₀ hs₀
  refine ⟨hmin, le_antisymm ?_
    (sInf_discountedPolicyCost_antitone_infoLevel net hγ0 .L0 .L3 (InfoLevel.L0_le .L3) s₀)⟩
  have hbdd_L0 : BddBelow {v : ℝ | ∃ π' : HistoryPolicy net,
      π'.IsAllowedAt .L0 ∧ v = discountedPolicyCost net π' γ s₀} := by
    refine ⟨0, ?_⟩; rintro _ ⟨π', _, rfl⟩; exact discountedPolicyCost_nonneg net π' hγ0 s₀
  refine (csInf_le hbdd_L0 ⟨π, hpi_L0, rfl⟩).trans
    (le_csInf ⟨discountedPolicyCost net π γ s₀, π, hpi_L0.mono (InfoLevel.L0_le .L3), rfl⟩ ?_)
  rintro _ ⟨π', hπ', rfl⟩; exact hmin π' hπ'.1

/-- Concrete instantiation of `exists_optimal_L0_of_threeState_geometric` on `networkM1Q1 c`:
$\mathbf{L}_0$ and $\mathbf{L}_3$ optimal discounted cost infima coincide. -/
theorem networkM1Q1_optimal_L0_eq_L3 (c : CostStructure) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ π : HistoryPolicy (networkM1Q1 c),
      π.IsAllowedAt .L0 ∧
      ∀ (s₀ : NetworkState (networkM1Q1 c)), s₀.hidden.remTime ≤ 1 →
        sInf {v : ℝ | ∃ π' : HistoryPolicy (networkM1Q1 c),
            π'.IsAllowedAt .L0 ∧ v = discountedPolicyCost (networkM1Q1 c) π' γ s₀} =
          sInf {v : ℝ | ∃ π' : HistoryPolicy (networkM1Q1 c),
            π'.IsAllowedAt .L3 ∧ v = discountedPolicyCost (networkM1Q1 c) π' γ s₀} := by
  have hnet := (experimental_networks_geometric_and_delay_one c).1
  obtain ⟨π, hL0, _, hopt⟩ := exists_optimal_L0_of_threeState_geometric (networkM1Q1 c) 1
    (fun _ ↦ ⟨rfl, rfl⟩) hnet.1 hnet.2 hγ0 hγ1
  exact ⟨π, hL0, fun s₀ hs₀ ↦ (hopt s₀ hs₀).2⟩

/-- Strict censoring theorem: whenever an asset has at least $2$ alert states (`2 ≤ a.alertStates`),
`a.phaseOf` maps distinct alert states `a.alertIdx` and `a.alertIdx + 1` to `.alert`, hence is not
injective. -/
theorem not_injective_phaseOf_of_two_le_alertStates {a : AssetDegradation}
    (halert : 2 ≤ (a.alertStates : ℕ)) : ¬ Function.Injective a.phaseOf := by
  let x₁ : Fin a.numStates := a.alertIdx
  let x₂ : Fin a.numStates := a.succState a.alertIdx_lt_failedIdx.ne
  have hph2 : a.phaseOf x₂ = .alert := by
    rw [a.phaseOf_eq_alert_iff]
    simp only [Fin.le_def, Fin.lt_def, AssetDegradation.val_alertIdx,
      AssetDegradation.val_failedIdx, x₂, AssetDegradation.val_succState]; omega
  have hne : x₁ ≠ x₂ := fun heq ↦ by have hval := congrArg Fin.val heq; simp [x₁, x₂] at hval
  exact fun hinj ↦ hne (hinj (a.phaseOf_alertIdx.trans hph2.symm))

/-- On `assetQ1`, `phaseOf` is bijective, whereas on `assetQ2`, `assetQ3`, and `assetQ4`
(`alertStates ≥ 3`), `phaseOf` is strictly non-injective. -/
theorem experimental_assets_observability_contrast (c : CostStructure) :
    Function.Bijective (assetQ1 c).phaseOf ∧
      ¬ Function.Injective (assetQ2 c).phaseOf ∧
      ¬ Function.Injective (assetQ3 c).phaseOf ∧
      ¬ Function.Injective (assetQ4 c).phaseOf :=
  ⟨AssetDegradation.phaseOf_bijective_of_threeStates rfl rfl,
    not_injective_phaseOf_of_two_le_alertStates (by rw [alertStates_assetQ2]; decide),
    not_injective_phaseOf_of_two_le_alertStates (by rw [alertStates_assetQ3]; decide),
    not_injective_phaseOf_of_two_le_alertStates (by rw [alertStates_assetQ4]; decide)⟩

end Papers.arxiv_2105_15119

end
