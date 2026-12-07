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

public import PaperLib.Probability.Renewal.DiscreteKernel
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Dynamic Traveling Maintainer Problem with Alerts: Degradation, States, Transitions, and Costs

Formalization of the asset degradation process, hidden and observable network state spaces,
admissible action sets, two-stage Markov transition kernel, and immediate cost structure of the
Dynamic Traveling Maintainer Problem with Alerts (DTMPA) from da Costa et al.
(`arXiv:2105.15119v2`), proved under standard Lean axioms.

## Main declarations

- `DegradationPhase`, `InfoLevel`: observable asset degradation
  phases (`healthy | alert | failed`) and ordered information levels (`L0 ≤ L1 ≤ L2 ≤ L3`).
- `finProdPMF`, `finSumPNatPMF`,
  `bernoulliChoicePMF`: finite independent product `PMF` on arbitrary fiber
  families, positive-integer sum convolution, and two-point Bernoulli choice `PMF`.
- `AssetDegradation`, `AssetDegradation.IsCostOrdered`,
  `AssetDegradation.numStates`, `AssetDegradation.healthyIdx`,
  `AssetDegradation.alertIdx`, `AssetDegradation.failedIdx`,
  `AssetDegradation.phaseOf`: single-asset state space, phase censoring, and cost
  ordering $c_m^{\mathrm{PM}} \le c_m^{\mathrm{CM}}$.
- `AssetDegradation.stepKernelSeq`,
  `AssetDegradation.hazardProb`,
  `AssetDegradation.timeToAlertPMF`,
  `AssetDegradation.residualLifetimePMF`: renewal kernel sequence bridged to
  `ProbabilityTheory.IsProperDiscreteRenewalKernel`, guarded hazard probability in $[0, 1]$, and
  finite-convolution laws of time to alert $T_m^{\mathrm{a}}$ and residual lifetime
  $T_m^{\mathrm{f}}$.
- `MaintenanceNetwork`, `HiddenState`,
  `ObsState`, `MaintAction`,
  `admissibleActions`, `obsAdmissibleActions`: multi-asset
  network, hidden and observable states, actions, and state-dependent admissible action sets.
- `actionStep`, `machineStepPMF`,
  `stepPMF`, `stepPMF_apply`: post-action state update
  $h \xrightarrow{u} h^u$, per-machine transition `PMF`, network Markov kernel, and product
  factorization across machines.
- `stepCostLiteral`, `stepCost`,
  `obsStepCost`, `networkCostBound`,
  `stepCost_eq_stepCostLiteral_of_not_pm`,
  `stepCost_pm_sub_stepCostLiteral`: pre-action and post-action one-step costs,
  uniform cost bounds, agreement outside PM initiation, and exact $c_\ell^{\mathrm{DT}}$ PM gap.
- `geometricPNatPMF`, `twoAssetWitness`: geometric positive
  sojourn law with constant hazard and concrete non-degenerate two-asset network witness.

## Source correspondence

In `problem.tex` (`arXiv:2105.15119v2`):

- ``, ``: `DegradationPhase`,
  `AssetDegradation`, `AssetDegradation.numStates`,
  `AssetDegradation.healthyIdx`, `AssetDegradation.alertIdx`,
  `AssetDegradation.failedIdx`, `AssetDegradation.phaseOf`,
  `AssetDegradation.stepKernelSeq`,
  `AssetDegradation.isProperDiscreteRenewalKernel_stepKernelSeq`,
  `AssetDegradation.hazardProb`,
  `AssetDegradation.timeToAlertPMF`,
  `AssetDegradation.timeToAlertPMF_apply_zero`,
  `AssetDegradation.residualLifetimePMF`,
  `AssetDegradation.residualLifetimePMF_apply_zero`,
  `MaintenanceNetwork`.
- `` (``, ``, ``, ``):
  `InfoLevel`, `InfoLevel.strict_hierarchy`.
- ``, ``, ``:
  `HiddenState`, `ObsState`.
- ``: `MaintAction`,
  `admissibleActions`, `obsAdmissibleActions`,
  `mem_admissibleActions_iff`, `admissibleActions_nonempty`.
- ``: `actionStep`,
  `machineStepPMF`, `stepPMF`,
  `stepPMF_apply`.
- ``, ``:
  `AssetDegradation.IsCostOrdered`,
  `MaintenanceNetwork.IsCostOrdered`, `stepCostLiteral`,
  `stepCost`, `obsStepCost`,
  `networkCostBound`, `stepCost_nonneg`,
  `stepCost_le_bound`,
  `stepCost_eq_stepCostLiteral_of_not_pm`,
  `stepCost_pm_sub_stepCostLiteral`, `twoAssetWitness`.

## Formalization Notes

In `problem.tex` (`arXiv:2105.15119v2`, dated 2021-05-31):

1. In Section 4.4 (``), the displayed downtime sum writes the pre-action
   indicator $\mathbf{1}_{\{x_m = x_m^{\mathrm{f}}\}}$, whereas Section 4.3 (line 69), Section 4.4
   prose (line 87), the $\tau$-TBM cycle cost $\bar{c}_m^{\mathrm{PM}}$ in Section 5.2 and
   Appendix A (``), and Table 1 in Section 6.2 evaluate downtime on the post-action
   state $x_m^u = x_m^{\mathrm{f}}$ so that preventive maintenance of duration $t_\ell^{\mathrm{PM}}
   \ge 1$ incurs $t_\ell^{\mathrm{PM}}$ rather than $t_\ell^{\mathrm{PM}} - 1$ downtime periods.
   Both `stepCostLiteral` and `stepCost` are formalized and
   compared in `stepCost_eq_stepCostLiteral_of_not_pm` and
   `stepCost_pm_sub_stepCostLiteral`.
2. On the right-hand side of the $h \xrightarrow{u} h^u$ display in Section 4.3 (lines 62–65), the
   unchanged elapsed-time coordinates are printed as $\hat{t}_k^u$ rather than $\hat{t}_k$.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2105_15119

open ProbabilityTheory

/-! ### Subsection 1: Observable degradation phases and information levels -/

/-- Observable degradation phase $\tilde{x}_m \in \{\tilde{x}_m^{\mathrm{h}},
\tilde{x}_m^{\mathrm{a}}, \tilde{x}_m^{\mathrm{f}}\}$ of an asset in the network. -/
inductive DegradationPhase : Type
  /-- Healthy phase $\tilde{x}_m^{\mathrm{h}}$ prior to alert emission. -/
  | healthy
  /-- Alert phase $\tilde{x}_m^{\mathrm{a}}$ signalling early degradation before failure. -/
  | alert
  /-- Failed or under-repair phase $\tilde{x}_m^{\mathrm{f}}$. -/
  | failed
  deriving DecidableEq

/-- Canonical equivalence between `DegradationPhase` and `Fin 3`. -/
def DegradationPhase.equivFin3 : DegradationPhase ≃ Fin 3 where
  toFun | .healthy => 0 | .alert => 1 | .failed => 2
  invFun | ⟨0, _⟩ => .healthy | ⟨1, _⟩ => .alert | ⟨2, _⟩ => .failed
  left_inv x := by cases x <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Finite enumeration of the three observable degradation phases. -/
instance instFintypeDegradationPhase : Fintype DegradationPhase :=
  Fintype.ofEquiv (Fin 3) DegradationPhase.equivFin3.symm

@[simp, grind =] lemma card_degradationPhase : Fintype.card DegradationPhase = 3 := by
  simpa using Fintype.card_congr DegradationPhase.equivFin3

/-- Discrete measurable space (`⊤`) on `DegradationPhase`. -/
instance instMeasurableSpaceDegradationPhase : MeasurableSpace DegradationPhase := ⊤

/-- Discrete measurable singletons on `DegradationPhase`. -/
instance instDiscreteMeasurableSpaceDegradationPhase :
    DiscreteMeasurableSpace DegradationPhase := ⟨fun _ ↦ trivial⟩

/-- Decision-maker information level $\mathbf{L}_0 \le \mathbf{L}_1 \le \mathbf{L}_2 \le
\mathbf{L}_3$ ordered by increasing distributional and state knowledge. -/
inductive InfoLevel : Type
  /-- Phase observations only, without distributional knowledge of $T_m^{\mathrm{a}}$ or
  $T_m^{\mathrm{f}}$. -/
  | L0
  /-- Phase observations with partial summary moments of $T_m^{\mathrm{a}}$ and
  $T_m^{\mathrm{f}}$. -/
  | L1
  /-- Phase observations with full knowledge of the laws of $T_m^{\mathrm{a}}$ and
  $T_m^{\mathrm{f}}$. -/
  | L2
  /-- Full observation of the underlying states $x_m \in \mathcal{N}_m$ and transition laws. -/
  | L3

/-- Numerical rank of `InfoLevel` in `Fin 4`. -/
def InfoLevel.toFin4 : InfoLevel → Fin 4 | .L0 => 0 | .L1 => 1 | .L2 => 2 | .L3 => 3

/-- Canonical equivalence between `InfoLevel` and `Fin 4`. -/
def InfoLevel.equivFin4 : InfoLevel ≃ Fin 4 where
  toFun := InfoLevel.toFin4
  invFun | ⟨0, _⟩ => .L0 | ⟨1, _⟩ => .L1 | ⟨2, _⟩ => .L2 | ⟨3, _⟩ => .L3
  left_inv l := by cases l <;> rfl
  right_inv i := by fin_cases i <;> rfl

@[simp, grind =] lemma InfoLevel.toFin4_L0 : InfoLevel.L0.toFin4 = 0 := rfl
@[simp, grind =] lemma InfoLevel.toFin4_L1 : InfoLevel.L1.toFin4 = 1 := rfl
@[simp, grind =] lemma InfoLevel.toFin4_L2 : InfoLevel.L2.toFin4 = 2 := rfl
@[simp, grind =] lemma InfoLevel.toFin4_L3 : InfoLevel.L3.toFin4 = 3 := rfl

/-- Linear order on `InfoLevel` with `L0 ≤ L1 ≤ L2 ≤ L3`. -/
instance instLinearOrderInfoLevel : LinearOrder InfoLevel :=
  LinearOrder.lift' InfoLevel.toFin4 InfoLevel.equivFin4.injective

@[simp, grind =] lemma InfoLevel.le_iff {l₁ l₂ : InfoLevel} :
    l₁ ≤ l₂ ↔ l₁.toFin4 ≤ l₂.toFin4 := Iff.rfl
@[simp, grind =] lemma InfoLevel.lt_iff {l₁ l₂ : InfoLevel} :
    l₁ < l₂ ↔ l₁.toFin4 < l₂.toFin4 := Iff.rfl
lemma InfoLevel.L0_le (l : InfoLevel) : InfoLevel.L0 ≤ l := by cases l <;> decide
lemma InfoLevel.le_L3 (l : InfoLevel) : l ≤ InfoLevel.L3 := by cases l <;> decide

/-- Strict hierarchy $\mathbf{L}_0 < \mathbf{L}_1 < \mathbf{L}_2 < \mathbf{L}_3$. -/
theorem InfoLevel.strict_hierarchy :
    InfoLevel.L0 < InfoLevel.L1 ∧ InfoLevel.L1 < InfoLevel.L2 ∧ InfoLevel.L2 < InfoLevel.L3 := by
  decide

/-- Finite enumeration of the four information levels. -/
instance instFintypeInfoLevel : Fintype InfoLevel :=
  Fintype.ofEquiv (Fin 4) InfoLevel.equivFin4.symm

@[simp, grind =] lemma card_infoLevel : Fintype.card InfoLevel = 4 := by
  simpa using Fintype.card_congr InfoLevel.equivFin4

/-- Discrete measurable space (`⊤`) on `InfoLevel`. -/
instance instMeasurableSpaceInfoLevel : MeasurableSpace InfoLevel := ⊤

/-- Discrete measurable singletons on `InfoLevel`. -/
instance instDiscreteMeasurableSpaceInfoLevel :
    DiscreteMeasurableSpace InfoLevel := ⟨fun _ ↦ trivial⟩

/-! ### Subsection 2: Finite independent product, sum convolution, and Bernoulli `PMF`s -/

private lemma pmf_map_injective_apply {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (p : PMF α) (a : α) : (p.map f) (f a) = p a := by
  classical
  rw [PMF.map_apply, tsum_eq_single a]
  · simp
  · intro a' ha'; simp [hf.eq_iff, ha'.symm]

private lemma pmf_map_apply_of_forall_ne {α β : Type*} (f : α → β) (p : PMF α) {b : β}
    (hb : ∀ a, f a ≠ b) : (p.map f) b = 0 := by
  classical
  rw [PMF.map_apply]
  simp [show ∀ a, (if b = f a then p a else 0) = 0 from fun a ↦ ite_eq_right fun h ↦ hb a h.symm]

/-- Independent product `PMF` on $\prod_{m : \mathrm{Fin}\,M} \alpha_m$ for marginal laws
`P m : PMF (α m)` on arbitrary fiber types. -/
noncomputable def finProdPMF : {M : ℕ} → {α : Fin M → Type*} →
    ((m : Fin M) → PMF (α m)) → PMF ((m : Fin M) → α m)
  | 0, _, _ => PMF.pure fun m ↦ m.elim0
  | _ + 1, _, P => (P 0).bind fun x₀ ↦ (finProdPMF (fun i ↦ P i.succ)).map (Fin.cons x₀)

@[simp] lemma finProdPMF_zero {α : Fin 0 → Type*} (P : (m : Fin 0) → PMF (α m)) :
    finProdPMF P = PMF.pure fun m ↦ m.elim0 := rfl
lemma finProdPMF_succ {M : ℕ} {α : Fin (M + 1) → Type*} (P : (m : Fin (M + 1)) → PMF (α m)) :
    finProdPMF P = (P 0).bind fun x₀ ↦ (finProdPMF (fun i ↦ P i.succ)).map (Fin.cons x₀) := rfl

/-- Pointwise product factorization of `finProdPMF`. -/
@[simp, grind =] theorem finProdPMF_apply {M : ℕ} {α : Fin M → Type*}
    (P : (m : Fin M) → PMF (α m)) (w : (m : Fin M) → α m) :
    finProdPMF P w = ∏ m : Fin M, P m (w m) := by
  induction M with
  | zero =>
    rw [finProdPMF_zero, Finset.univ_eq_empty, Finset.prod_empty,
      Subsingleton.elim w (fun m ↦ m.elim0), PMF.pure_apply_self]
  | succ M ih =>
    classical
    rw [finProdPMF_succ, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (w 0)]
    · have hinj : Function.Injective (Fin.cons (α := α) (w 0)) := fun g₁ g₂ h ↦
        funext fun i ↦ by simpa using congr_fun h i.succ
      have hmap : ((finProdPMF fun i ↦ P i.succ).map (Fin.cons (w 0))) w =
          (finProdPMF fun i ↦ P i.succ) (fun i ↦ w i.succ) := by
        conv_lhs => rw [(Fin.cons_self_tail w).symm]
        exact pmf_map_injective_apply hinj _ _
      rw [hmap, ih]
    · intro x₀ hx₀
      have hne : ∀ g : (i : Fin M) → α i.succ, Fin.cons x₀ g ≠ w := fun g hg ↦
        hx₀ (by simpa using congr_fun hg 0)
      rw [pmf_map_apply_of_forall_ne _ _ hne, mul_zero]

/-- Projecting `finProdPMF` onto coordinate $m$ recovers `P m`. -/
@[simp] theorem map_eval_finProdPMF {M : ℕ} {α : Fin M → Type*}
    (P : (m : Fin M) → PMF (α m)) (m : Fin M) :
    (finProdPMF P).map (fun w ↦ w m) = P m := by
  induction M with
  | zero => exact m.elim0
  | succ M ih =>
    rw [finProdPMF_succ, PMF.map_bind]
    refine Fin.cases ?_ ?_ m
    · have h0 : ∀ x₀, ((finProdPMF fun i ↦ P i.succ).map (Fin.cons x₀)).map (fun w ↦ w 0) =
          PMF.pure x₀ := fun x₀ ↦ by rw [PMF.map_comp]; exact PMF.map_const _ x₀
      simp [h0]
    · intro i; simp [PMF.map_comp, Function.comp_def, ih (fun j ↦ P j.succ) i]

/-- Law of the finite sum $\sum_{i=0}^{k-1} T_i \in \mathbb{N}$ of $k$ independent `ℕ+` steps. -/
noncomputable def finSumPNatPMF {k : ℕ} (P : Fin k → PMF ℕ+) : PMF ℕ :=
  (finProdPMF P).map fun s ↦ ∑ i : Fin k, (s i : ℕ)

lemma finSumPNatPMF_def {k : ℕ} (P : Fin k → PMF ℕ+) :
    finSumPNatPMF P = (finProdPMF P).map fun s ↦ ∑ i : Fin k, (s i : ℕ) := rfl
@[simp] lemma finSumPNatPMF_zero (P : Fin 0 → PMF ℕ+) : finSumPNatPMF P = PMF.pure 0 := by
  rw [finSumPNatPMF_def, finProdPMF_zero, PMF.pure_map]; simp

/-- Convolution recursion for `finSumPNatPMF` across `Fin (k + 1)`. -/
theorem finSumPNatPMF_succ {k : ℕ} (P : Fin (k + 1) → PMF ℕ+) :
    finSumPNatPMF P =
      (P 0).bind fun x₀ ↦ (finSumPNatPMF (fun i ↦ P i.succ)).map ((x₀ : ℕ) + ·) := by
  simp only [finSumPNatPMF, finProdPMF_succ, PMF.map_bind, PMF.map_comp]
  congr 1; funext x₀; congr 1; funext g; simp [Fin.sum_univ_succ]

/-- Explicit finite-convolution formula for `finSumPNatPMF` on `Fin (k + 1)`. -/
theorem finSumPNatPMF_succ_apply {k : ℕ} (P : Fin (k + 1) → PMF ℕ+) (N : ℕ) :
    finSumPNatPMF P N =
      ∑ n ∈ Finset.Icc 1 N,
        ((P 0).map PNat.val n) * finSumPNatPMF (fun i ↦ P i.succ) (N - n) := by
  classical
  rw [finSumPNatPMF_succ, PMF.bind_apply]
  have hterm : ∀ x₀ : ℕ+, P 0 x₀ * ((finSumPNatPMF (fun i ↦ P i.succ)).map ((x₀ : ℕ) + ·)) N =
      if (x₀ : ℕ) ≤ N then P 0 x₀ * finSumPNatPMF (fun i ↦ P i.succ) (N - x₀) else 0 := by
    intro x₀; split_ifs with hle
    · conv_lhs => rw [(Nat.add_sub_of_le hle).symm]
      rw [pmf_map_injective_apply (add_right_injective (x₀ : ℕ))]
    · rw [pmf_map_apply_of_forall_ne _ _ (fun y hy ↦ hle (by omega)), mul_zero]
  simp_rw [hterm]
  let S : Finset ℕ+ := (Finset.Icc 1 N).attach.map
    ⟨fun x : {n : ℕ // n ∈ Finset.Icc 1 N} ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩,
      fun a b h ↦ Subtype.ext (congrArg PNat.val h)⟩
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_map, ← Finset.sum_attach (Finset.Icc 1 N)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    let xp : ℕ+ := ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩
    have hxN : (xp : ℕ) ≤ N := (Finset.mem_Icc.mp x.2).2
    change (if (xp : ℕ) ≤ N then P 0 xp * finSumPNatPMF (fun i ↦ P i.succ) (N - xp) else 0) = _
    rw [ite_eq_left hxN, ← pmf_map_injective_apply PNat.coe_injective (P 0) xp]; rfl
  · intro x₀ hx₀
    exact ite_eq_right fun hle ↦ hx₀ <| Finset.mem_map.mpr
      ⟨⟨x₀.1, Finset.mem_Icc.mpr ⟨x₀.2, hle⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- The sum of $k$ positive-integer random variables vanishes strictly below $k$. -/
theorem finSumPNatPMF_apply_of_lt {k n : ℕ} (P : Fin k → PMF ℕ+) (hn : n < k) :
    finSumPNatPMF P n = 0 := by
  rw [finSumPNatPMF_def]
  refine pmf_map_apply_of_forall_ne _ _ fun s hs ↦ ?_
  have hge : ∑ _i : Fin k, 1 ≤ ∑ i : Fin k, (s i : ℕ) := Finset.sum_le_sum fun i _ ↦ (s i).2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hge
  omega

/-- Every element in the support of `finSumPNatPMF` is at least $k$. -/
theorem le_of_mem_support_finSumPNatPMF {k n : ℕ} {P : Fin k → PMF ℕ+}
    (hn : n ∈ (finSumPNatPMF P).support) : k ≤ n := by
  by_contra hlt
  exact (PMF.mem_support_iff _ _).mp hn (finSumPNatPMF_apply_of_lt P (Nat.lt_of_not_ge hlt))

/-- Two-point Bernoulli choice `PMF` assigning mass $p \in [0, 1]$ to `a` and $1 - p$ to `b`. -/
noncomputable def bernoulliChoicePMF {α : Type*} (a b : α) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) : PMF α :=
  (PMF.ofFintype (fun flag : Bool ↦ if flag then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    (by rw [Fintype.sum_bool]; simp only [Bool.false_eq_true, ↓reduceIte]
        rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one])).map
    (fun flag : Bool ↦ if flag then a else b)

lemma bernoulliChoicePMF_apply {α : Type*} [DecidableEq α] (a b : α) (p : ℝ)
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (z : α) :
    bernoulliChoicePMF a b p hp₀ hp₁ z =
      (if z = a then ENNReal.ofReal p else 0) + (if z = b then ENNReal.ofReal (1 - p) else 0) := by
  rw [bernoulliChoicePMF, PMF.map_apply, tsum_fintype, Fintype.sum_bool]; simp

@[simp, grind =] lemma bernoulliChoicePMF_apply_left {α : Type*} {a b : α} (hab : a ≠ b)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliChoicePMF a b p hp₀ hp₁ a = ENNReal.ofReal p := by
  classical rw [bernoulliChoicePMF_apply]; simp [hab]
@[simp, grind =] lemma bernoulliChoicePMF_apply_right {α : Type*} {a b : α} (hab : a ≠ b)
    (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliChoicePMF a b p hp₀ hp₁ b = ENNReal.ofReal (1 - p) := by
  classical rw [bernoulliChoicePMF_apply]; simp [hab.symm]
@[simp, grind =] lemma bernoulliChoicePMF_apply_other {α : Type*} {a b z : α}
    (hza : z ≠ a) (hzb : z ≠ b) (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    bernoulliChoicePMF a b p hp₀ hp₁ z = 0 := by
  classical rw [bernoulliChoicePMF_apply]; simp [hza, hzb]

/-! ### Subsection 3: Single-asset degradation, renewal kernels, hazard, and lifetime laws -/

private lemma isProperDiscreteRenewalKernel_of_pmf_zero {p : PMF ℕ} (hp0 : p 0 = 0) :
    IsProperDiscreteRenewalKernel (fun n ↦ (p n).toReal) := by
  let q : {q : PMF ℕ // q 0 = 0} := ⟨p, hp0⟩
  have heq : (properDiscreteRenewalKernelEquivPMF.symm q : ℕ → ℝ) = fun n ↦ (p n).toReal :=
    funext fun n ↦ properDiscreteRenewalKernelEquivPMF_symm_apply q n
  exact heq ▸ (properDiscreteRenewalKernelEquivPMF.symm q).2

/-- Underlying degradation and maintenance specification of a single asset in the DTMPA network. -/
@[ext]
structure AssetDegradation where
  /-- Number of healthy states $0, \dots, \mathrm{healthyStates} - 1$ before alert ($\ge 1$). -/
  healthyStates : ℕ+
  /-- Number of alert states before failure ($\ge 1$). -/
  alertStates : ℕ+
  /-- Positive-integer sojourn-time law $T_m^{x_m} \in \mathbb{N}^+$ from state $x$ to $x + 1$. -/
  stepLaw : Fin (healthyStates + alertStates) → PMF ℕ+
  /-- Preventive maintenance duration $t_m^{\mathrm{PM}} \in \mathbb{N}^+$. -/
  pmDuration : ℕ+
  /-- Corrective maintenance duration $t_m^{\mathrm{CM}} \in \mathbb{N}^+$. -/
  cmDuration : ℕ+
  /-- Preventive maintenance initiation cost $c_m^{\mathrm{PM}} \in \mathbb{R}_{\ge 0}$. -/
  pmCost : NNReal
  /-- Corrective maintenance initiation cost $c_m^{\mathrm{CM}} \in \mathbb{R}_{\ge 0}$. -/
  cmCost : NNReal
  /-- Per-period downtime cost $c_m^{\mathrm{DT}} \in \mathbb{R}_{\ge 0}$. -/
  dtCost : NNReal

section SingleAsset

variable (a : AssetDegradation)

/-- Standing economic cost-ordering condition $c_m^{\mathrm{PM}} \le c_m^{\mathrm{CM}}$. -/
def AssetDegradation.IsCostOrdered : Prop := a.pmCost ≤ a.cmCost
lemma AssetDegradation.isCostOrdered_def : a.IsCostOrdered = (a.pmCost ≤ a.cmCost) := rfl
@[simp, grind =] lemma AssetDegradation.isCostOrdered_iff :
    a.IsCostOrdered ↔ a.pmCost ≤ a.cmCost := Iff.rfl

/-- Total number of underlying states $|\mathcal{N}_m| = \mathrm{healthyStates} +
\mathrm{alertStates} + 1 \ge 3$. -/
def AssetDegradation.numStates : ℕ := (a.healthyStates : ℕ) + (a.alertStates : ℕ) + 1
lemma AssetDegradation.numStates_def :
    a.numStates = (a.healthyStates : ℕ) + (a.alertStates : ℕ) + 1 := rfl

/-- Every asset has at least $3$ degradation states. -/
theorem AssetDegradation.three_le_numStates : 3 ≤ a.numStates := by
  have h1 : 1 ≤ (a.healthyStates : ℕ) := a.healthyStates.2
  have h2 : 1 ≤ (a.alertStates : ℕ) := a.alertStates.2
  rw [AssetDegradation.numStates_def]; omega

/-- `a.numStates` is always nonzero, enabling `0 : Fin a.numStates`. -/
instance instNeZeroAssetNumStates : NeZero a.numStates :=
  ⟨by have h := a.three_le_numStates; omega⟩

/-- As-good-as-new healthy state index $x_m^{\mathrm{h}} = 0$. -/
def AssetDegradation.healthyIdx : Fin a.numStates := 0

/-- First alert state index $x_m^{\mathrm{a}} = \mathrm{healthyStates}$. -/
def AssetDegradation.alertIdx : Fin a.numStates :=
  ⟨a.healthyStates, by
    have h2 : 1 ≤ (a.alertStates : ℕ) := a.alertStates.2
    rw [AssetDegradation.numStates_def]; omega⟩

/-- Failed state index $x_m^{\mathrm{f}} = \mathrm{healthyStates} + \mathrm{alertStates}$. -/
def AssetDegradation.failedIdx : Fin a.numStates :=
  ⟨(a.healthyStates : ℕ) + (a.alertStates : ℕ), by rw [AssetDegradation.numStates_def]; omega⟩

@[simp, grind =] lemma AssetDegradation.val_healthyIdx : (a.healthyIdx : ℕ) = 0 := rfl
@[simp, grind =] lemma AssetDegradation.val_alertIdx : (a.alertIdx : ℕ) = a.healthyStates := rfl
@[simp, grind =] lemma AssetDegradation.val_failedIdx :
    (a.failedIdx : ℕ) = (a.healthyStates : ℕ) + (a.alertStates : ℕ) := rfl
lemma AssetDegradation.healthyIdx_lt_alertIdx : a.healthyIdx < a.alertIdx := a.healthyStates.2
lemma AssetDegradation.alertIdx_lt_failedIdx : a.alertIdx < a.failedIdx := by
  simp only [Fin.lt_def, val_alertIdx, val_failedIdx]
  exact Nat.lt_add_of_pos_right a.alertStates.2
lemma AssetDegradation.healthyIdx_lt_failedIdx : a.healthyIdx < a.failedIdx :=
  a.healthyIdx_lt_alertIdx.trans a.alertIdx_lt_failedIdx

@[simp] lemma AssetDegradation.le_failedIdx (x : Fin a.numStates) : x ≤ a.failedIdx := by
  have hx : (x : ℕ) < a.numStates := x.2
  have hnum := a.numStates_def
  simp only [Fin.le_def, val_failedIdx]; omega

lemma AssetDegradation.lt_failedIdx_iff_ne_failedIdx (x : Fin a.numStates) :
    x < a.failedIdx ↔ x ≠ a.failedIdx := ⟨ne_of_lt, fun hne ↦ lt_of_le_of_ne (a.le_failedIdx x) hne⟩

/-- Cast a non-failed state $x \ne x_m^{\mathrm{f}}$ to `Fin (a.healthyStates + a.alertStates)`. -/
def AssetDegradation.toNonFailed {x : Fin a.numStates} (hx : x ≠ a.failedIdx) :
    Fin (a.healthyStates + a.alertStates) :=
  ⟨x.1, by
    have hlt : x < a.failedIdx := (a.lt_failedIdx_iff_ne_failedIdx x).mpr hx
    simpa [Fin.lt_def, PNat.add_coe] using hlt⟩

/-- Next degradation state $x + 1 \in \mathrm{Fin}\,a.\mathrm{numStates}$ for $x \ne failedIdx$. -/
def AssetDegradation.succState {x : Fin a.numStates} (hx : x ≠ a.failedIdx) : Fin a.numStates :=
  ⟨x.1 + 1, by
    have hlt : x < a.failedIdx := (a.lt_failedIdx_iff_ne_failedIdx x).mpr hx
    rw [Fin.lt_def, val_failedIdx] at hlt
    have hnum := a.numStates_def; omega⟩

@[simp, grind =] lemma AssetDegradation.val_toNonFailed {x : Fin a.numStates}
    (hx : x ≠ a.failedIdx) : ((a.toNonFailed hx : Fin _) : ℕ) = x.1 := rfl
@[simp, grind =] lemma AssetDegradation.val_succState {x : Fin a.numStates}
    (hx : x ≠ a.failedIdx) : ((a.succState hx : Fin a.numStates) : ℕ) = x.1 + 1 := rfl

/-- Observable phase censoring map $\mathcal{N}_m \to \mathcal{X}_m$. -/
def AssetDegradation.phaseOf (x : Fin a.numStates) : DegradationPhase :=
  if x < a.alertIdx then .healthy else if x < a.failedIdx then .alert else .failed

lemma AssetDegradation.phaseOf_def (x : Fin a.numStates) :
    a.phaseOf x =
      if x < a.alertIdx then .healthy else if x < a.failedIdx then .alert else .failed := rfl

@[simp, grind =] lemma AssetDegradation.phaseOf_eq_healthy_iff (x : Fin a.numStates) :
    a.phaseOf x = .healthy ↔ x < a.alertIdx := by
  rw [phaseOf_def]; split_ifs with h1 h2 <;> simp [h1]

@[simp, grind =] lemma AssetDegradation.phaseOf_eq_alert_iff (x : Fin a.numStates) :
    a.phaseOf x = .alert ↔ a.alertIdx ≤ x ∧ x < a.failedIdx := by
  rw [phaseOf_def]; split_ifs with h1 h2
  · simp [not_le.mpr h1]
  · simp [not_lt.mp h1, h2]
  · simp [h2]

@[simp, grind =] lemma AssetDegradation.phaseOf_eq_failed_iff (x : Fin a.numStates) :
    a.phaseOf x = .failed ↔ x = a.failedIdx := by
  rw [phaseOf_def]; split_ifs with h1 h2
  · simp [(h1.trans a.alertIdx_lt_failedIdx).ne]
  · simp [h2.ne]
  · simp [(a.lt_failedIdx_iff_ne_failedIdx x).not_left.mp h2]

@[simp] lemma AssetDegradation.phaseOf_healthyIdx : a.phaseOf a.healthyIdx = .healthy :=
  (a.phaseOf_eq_healthy_iff _).mpr a.healthyIdx_lt_alertIdx
@[simp] lemma AssetDegradation.phaseOf_zero : a.phaseOf 0 = .healthy := a.phaseOf_healthyIdx
@[simp] lemma AssetDegradation.phaseOf_alertIdx : a.phaseOf a.alertIdx = .alert :=
  (a.phaseOf_eq_alert_iff _).mpr ⟨le_rfl, a.alertIdx_lt_failedIdx⟩
@[simp] lemma AssetDegradation.phaseOf_failedIdx : a.phaseOf a.failedIdx = .failed :=
  (a.phaseOf_eq_failed_iff _).mpr rfl

/-- Pushforward of `a.stepLaw x` along `PNat.val : ℕ+ → ℕ` onto `PMF ℕ`. -/
noncomputable def AssetDegradation.stepNatPMF
    (x : Fin (a.healthyStates + a.alertStates)) : PMF ℕ := (a.stepLaw x).map PNat.val

@[simp, grind =] lemma AssetDegradation.stepNatPMF_zero
    (x : Fin (a.healthyStates + a.alertStates)) : a.stepNatPMF x 0 = 0 :=
  pmf_map_apply_of_forall_ne PNat.val (a.stepLaw x) fun k ↦ k.ne_zero
@[simp, grind =] lemma AssetDegradation.stepNatPMF_pnat
    (x : Fin (a.healthyStates + a.alertStates)) (k : ℕ+) : a.stepNatPMF x k = a.stepLaw x k :=
  pmf_map_injective_apply PNat.coe_injective (a.stepLaw x) k

/-- Real-valued sojourn probability sequence $\psi_{m,x} : \mathbb{N} \to \mathbb{R}$ associated to
`a.stepLaw x`. -/
noncomputable def AssetDegradation.stepKernelSeq
    (x : Fin (a.healthyStates + a.alertStates)) (n : ℕ) : ℝ := (a.stepNatPMF x n).toReal

lemma AssetDegradation.stepKernelSeq_def
    (x : Fin (a.healthyStates + a.alertStates)) (n : ℕ) :
    a.stepKernelSeq x n = (a.stepNatPMF x n).toReal := rfl
@[simp, grind =] lemma AssetDegradation.stepKernelSeq_zero
    (x : Fin (a.healthyStates + a.alertStates)) : a.stepKernelSeq x 0 = 0 := by
  simp [AssetDegradation.stepKernelSeq]
@[simp, grind =] lemma AssetDegradation.stepKernelSeq_pnat
    (x : Fin (a.healthyStates + a.alertStates)) (k : ℕ+) :
    a.stepKernelSeq x k = (a.stepLaw x k).toReal := by simp [AssetDegradation.stepKernelSeq]
@[simp] lemma AssetDegradation.stepKernelSeq_succ
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) :
    a.stepKernelSeq x (t + 1) = (a.stepLaw x ⟨t + 1, Nat.succ_pos t⟩).toReal :=
  a.stepKernelSeq_pnat x ⟨t + 1, Nat.succ_pos t⟩

/-- Every `a.stepKernelSeq x` is a proper discrete renewal kernel. -/
theorem AssetDegradation.isProperDiscreteRenewalKernel_stepKernelSeq
    (x : Fin (a.healthyStates + a.alertStates)) :
    IsProperDiscreteRenewalKernel (a.stepKernelSeq x) :=
  isProperDiscreteRenewalKernel_of_pmf_zero (a.stepNatPMF_zero x)

/-- Guarded conditional hazard probability $\mathbb{P}(T_m^x = t + 1 \mid T_m^x > t) \in [0, 1]$
defined via `discreteRenewalHazard` at $t + 1$ and guarded to $1$ when survival vanishes. -/
noncomputable def AssetDegradation.hazardProb
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) : ℝ :=
  if discreteRenewalSurvival (a.stepKernelSeq x) t = 0 then 1
  else discreteRenewalHazard (a.stepKernelSeq x) (t + 1)

lemma AssetDegradation.hazardProb_def (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) :
    a.hazardProb x t = if discreteRenewalSurvival (a.stepKernelSeq x) t = 0 then 1
      else discreteRenewalHazard (a.stepKernelSeq x) (t + 1) := rfl
lemma AssetDegradation.hazardProb_of_survival_ne_zero
    (x : Fin (a.healthyStates + a.alertStates)) {t : ℕ}
    (hs : discreteRenewalSurvival (a.stepKernelSeq x) t ≠ 0) :
    a.hazardProb x t = discreteRenewalHazard (a.stepKernelSeq x) (t + 1) := ite_eq_right hs
lemma AssetDegradation.hazardProb_of_survival_eq_zero
    (x : Fin (a.healthyStates + a.alertStates)) {t : ℕ}
    (hs : discreteRenewalSurvival (a.stepKernelSeq x) t = 0) :
    a.hazardProb x t = 1 := ite_eq_left hs

/-- `a.hazardProb x t` is nonnegative for all states $x$ and elapsed times $t \in \mathbb{N}$. -/
theorem AssetDegradation.hazardProb_nonneg
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) : 0 ≤ a.hazardProb x t := by
  rw [hazardProb_def]; split_ifs
  · exact zero_le_one
  · exact discreteRenewalHazard_nonneg
      (a.isProperDiscreteRenewalKernel_stepKernelSeq x).nonneg (t + 1)

/-- `a.hazardProb x t` is at most $1$ for all states $x$ and elapsed times $t \in \mathbb{N}$. -/
theorem AssetDegradation.hazardProb_le_one
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) : a.hazardProb x t ≤ 1 := by
  rw [hazardProb_def]; split_ifs
  · exact le_rfl
  · have hp := a.isProperDiscreteRenewalKernel_stepKernelSeq x
    exact discreteRenewalHazard_le_one hp.nonneg hp.summable (t + 1)

/-- At zero elapsed time $t = 0$, `a.hazardProb x 0` equals $\mathbb{P}(T_m^x = 1)$. -/
@[simp] theorem AssetDegradation.hazardProb_zero (x : Fin (a.healthyStates + a.alertStates)) :
    a.hazardProb x 0 = (a.stepLaw x 1).toReal := by
  have hs0 := (a.isProperDiscreteRenewalKernel_stepKernelSeq x).discreteRenewalSurvival_zero
  rw [a.hazardProb_of_survival_ne_zero x (by linarith),
    discreteRenewalHazard_eq_div_survival (le_refl 1), Nat.sub_self, hs0, div_one]
  exact a.stepKernelSeq_pnat x 1

lemma AssetDegradation.stepKernelSeq_succ_eq_hazardProb_mul_survival
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) :
    a.stepKernelSeq x (t + 1) =
      a.hazardProb x t * discreteRenewalSurvival (a.stepKernelSeq x) t := by
  have hp := a.isProperDiscreteRenewalKernel_stepKernelSeq x
  have hrec := discreteRenewalSurvival_sub_eq hp.summable (Nat.le_add_left 1 t)
  rw [Nat.add_sub_cancel] at hrec
  by_cases hs : discreteRenewalSurvival (a.stepKernelSeq x) t = 0
  · have hnn1 := discreteRenewalSurvival_nonneg hp.nonneg (t + 1)
    have hnn2 := hp.nonneg (t + 1)
    rw [hs, show a.stepKernelSeq x (t + 1) = 0 by linarith, mul_zero]
  · rw [a.hazardProb_of_survival_ne_zero x hs,
      discreteRenewalHazard_eq_div_survival (Nat.le_add_left 1 t), Nat.add_sub_cancel]
    exact (div_mul_cancel₀ _ hs).symm

/-- Survival factorization $\Phi^{(0)}(t) = \prod_{r=0}^{t-1} (1 - \mathrm{hazardProb}(x, r))$. -/
theorem AssetDegradation.discreteRenewalSurvival_eq_prod_hazardProb
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) :
    discreteRenewalSurvival (a.stepKernelSeq x) t =
      ∏ r ∈ Finset.range t, (1 - a.hazardProb x r) := by
  have hp := a.isProperDiscreteRenewalKernel_stepKernelSeq x
  induction t with
  | zero => simpa using hp.discreteRenewalSurvival_zero
  | succ k ih =>
    rw [Finset.prod_range_succ, ← ih]
    have hrec := discreteRenewalSurvival_sub_eq hp.summable (Nat.le_add_left 1 k)
    rw [Nat.add_sub_cancel, a.stepKernelSeq_succ_eq_hazardProb_mul_survival x k] at hrec
    linarith

/-- Point-mass hazard factorization of `a.stepKernelSeq x (t + 1)` via `a.hazardProb x`. -/
theorem AssetDegradation.stepKernelSeq_succ_eq_hazardProb_mul_prod
    (x : Fin (a.healthyStates + a.alertStates)) (t : ℕ) :
    a.stepKernelSeq x (t + 1) =
      a.hazardProb x t * ∏ r ∈ Finset.range t, (1 - a.hazardProb x r) := by
  rw [a.stepKernelSeq_succ_eq_hazardProb_mul_survival, a.discreteRenewalSurvival_eq_prod_hazardProb]

/-- Law of time until alert $T_m^{\mathrm{a}} \in \mathbb{N}$ as the finite convolution of
`a.stepLaw` across healthy transitions. -/
noncomputable def AssetDegradation.timeToAlertPMF : PMF ℕ :=
  finSumPNatPMF fun i : Fin a.healthyStates ↦ a.stepLaw ⟨i.1, by have h := i.2; omega⟩

lemma AssetDegradation.timeToAlertPMF_def :
    a.timeToAlertPMF =
      finSumPNatPMF fun i : Fin a.healthyStates ↦ a.stepLaw ⟨i.1, by have h := i.2; omega⟩ := rfl

/-- `timeToAlertPMF` vanishes strictly below `healthyStates`. -/
theorem AssetDegradation.timeToAlertPMF_apply_of_lt {n : ℕ} (hn : n < a.healthyStates) :
    a.timeToAlertPMF n = 0 := finSumPNatPMF_apply_of_lt _ hn

/-- `timeToAlertPMF` assigns zero probability to $0$ ($T_m^{\mathrm{a}} \ge 1$ almost surely). -/
@[simp, grind =] theorem AssetDegradation.timeToAlertPMF_apply_zero : a.timeToAlertPMF 0 = 0 :=
  a.timeToAlertPMF_apply_of_lt a.healthyStates.2

/-- Every point in `a.timeToAlertPMF.support` satisfies $\mathrm{healthyStates} \le n$. -/
theorem AssetDegradation.healthyStates_le_of_mem_support_timeToAlertPMF {n : ℕ}
    (hn : n ∈ a.timeToAlertPMF.support) : (a.healthyStates : ℕ) ≤ n :=
  le_of_mem_support_finSumPNatPMF hn

/-- Every point in `a.timeToAlertPMF.support` is strictly positive. -/
theorem AssetDegradation.pos_of_mem_support_timeToAlertPMF {n : ℕ}
    (hn : n ∈ a.timeToAlertPMF.support) : 0 < n :=
  lt_of_lt_of_le a.healthyStates.2 (a.healthyStates_le_of_mem_support_timeToAlertPMF hn)

/-- The real mass sequence of `a.timeToAlertPMF` is a proper discrete renewal kernel. -/
theorem AssetDegradation.isProperDiscreteRenewalKernel_timeToAlert :
    IsProperDiscreteRenewalKernel (fun n ↦ (a.timeToAlertPMF n).toReal) :=
  isProperDiscreteRenewalKernel_of_pmf_zero a.timeToAlertPMF_apply_zero

/-- Law of residual lifetime after alert $T_m^{\mathrm{f}} \in \mathbb{N}$ as the finite
convolution of `a.stepLaw` across alert transitions. -/
noncomputable def AssetDegradation.residualLifetimePMF : PMF ℕ :=
  finSumPNatPMF fun j : Fin a.alertStates ↦ a.stepLaw ⟨(a.healthyStates : ℕ) + j.1, by simp⟩

lemma AssetDegradation.residualLifetimePMF_def :
    a.residualLifetimePMF =
      finSumPNatPMF fun j : Fin a.alertStates ↦
        a.stepLaw ⟨(a.healthyStates : ℕ) + j.1, by simp⟩ := rfl

/-- `residualLifetimePMF` vanishes strictly below `alertStates`. -/
theorem AssetDegradation.residualLifetimePMF_apply_of_lt {n : ℕ} (hn : n < a.alertStates) :
    a.residualLifetimePMF n = 0 := finSumPNatPMF_apply_of_lt _ hn

/-- `residualLifetimePMF` assigns zero probability to $0$ ($T_m^{\mathrm{f}} \ge 1$). -/
@[simp, grind =] theorem AssetDegradation.residualLifetimePMF_apply_zero :
    a.residualLifetimePMF 0 = 0 := a.residualLifetimePMF_apply_of_lt a.alertStates.2

/-- Every point in `a.residualLifetimePMF.support` satisfies $\mathrm{alertStates} \le n$. -/
theorem AssetDegradation.alertStates_le_of_mem_support_residualLifetimePMF {n : ℕ}
    (hn : n ∈ a.residualLifetimePMF.support) : (a.alertStates : ℕ) ≤ n :=
  le_of_mem_support_finSumPNatPMF hn

/-- Every point in `a.residualLifetimePMF.support` is strictly positive. -/
theorem AssetDegradation.pos_of_mem_support_residualLifetimePMF {n : ℕ}
    (hn : n ∈ a.residualLifetimePMF.support) : 0 < n :=
  lt_of_lt_of_le a.alertStates.2 (a.alertStates_le_of_mem_support_residualLifetimePMF hn)

/-- The real mass sequence of `a.residualLifetimePMF` is a proper discrete renewal kernel. -/
theorem AssetDegradation.isProperDiscreteRenewalKernel_residualLifetime :
    IsProperDiscreteRenewalKernel (fun n ↦ (a.residualLifetimePMF n).toReal) :=
  isProperDiscreteRenewalKernel_of_pmf_zero a.residualLifetimePMF_apply_zero

end SingleAsset

/-! ### Subsection 4: Multi-asset network, hidden/observable states, and admissible actions -/

/-- Network of $M$ assets together with pairwise travel times $\theta_{ij} \in \mathbb{N}$. -/
@[ext]
structure MaintenanceNetwork (M : ℕ) where
  /-- Per-asset degradation, maintenance duration, and cost parameters. -/
  assets : Fin M → AssetDegradation
  /-- Travel time $\theta_{ij} \in \mathbb{N}$ from asset location $i$ to asset location $j$. -/
  travelTime : Fin M → Fin M → ℕ

/-- Network-wide cost ordering: $c_m^{\mathrm{PM}} \le c_m^{\mathrm{CM}}$ for all $m$. -/
def MaintenanceNetwork.IsCostOrdered {M : ℕ} (net : MaintenanceNetwork M) : Prop :=
  ∀ m : Fin M, (net.assets m).IsCostOrdered

@[simp, grind =] lemma MaintenanceNetwork.isCostOrdered_iff {M : ℕ} (net : MaintenanceNetwork M) :
    net.IsCostOrdered ↔ ∀ m : Fin M, (net.assets m).pmCost ≤ (net.assets m).cmCost := Iff.rfl

/-- Underlying (hidden) Markov network state $h \in \mathcal{H}$ of a `MaintenanceNetwork M`. -/
@[ext]
structure HiddenState {M : ℕ} (net : MaintenanceNetwork M) where
  /-- Degradation state $x_m \in \mathcal{N}_m$ of each asset $m$. -/
  state : (m : Fin M) → Fin (net.assets m).numStates
  /-- Current location $\ell \in \mathcal{M}$ of the maintenance engineer. -/
  loc : Fin M
  /-- Indicator $\iota$ of whether the engineer is currently performing maintenance. -/
  maintaining : Bool
  /-- Remaining busy time $\delta \in \mathbb{N}$ until the engineer becomes available again. -/
  remTime : ℕ
  /-- Elapsed sojourn time $\hat{t}_m \in \mathbb{N}$ spent by asset $m$ in `state m`. -/
  elapsed : (m : Fin M) → ℕ

/-- Canonical tuple equivalence for `HiddenState`. -/
def HiddenState.equivTuple {M : ℕ} (net : MaintenanceNetwork M) :
    HiddenState net ≃
      ((m : Fin M) → Fin (net.assets m).numStates) × Fin M × Bool × ℕ × (Fin M → ℕ) where
  toFun h := (h.state, h.loc, h.maintaining, h.remTime, h.elapsed)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv h := by cases h; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Decidable equality on `HiddenState`. -/
instance instDecidableEqHiddenState {M : ℕ} {net : MaintenanceNetwork M} :
    DecidableEq (HiddenState net) := Equiv.decidableEq (HiddenState.equivTuple net)

/-- Countability of the underlying state space $\mathcal{H}$. -/
instance instCountableHiddenState {M : ℕ} {net : MaintenanceNetwork M} :
    Countable (HiddenState net) := (HiddenState.equivTuple net).injective.countable

/-- Discrete measurable space (`⊤`) on `HiddenState`. -/
instance instMeasurableSpaceHiddenState {M : ℕ} {net : MaintenanceNetwork M} :
    MeasurableSpace (HiddenState net) := ⊤

/-- Discrete measurable singletons on `HiddenState`. -/
instance instDiscreteMeasurableSpaceHiddenState {M : ℕ} {net : MaintenanceNetwork M} :
    DiscreteMeasurableSpace (HiddenState net) := ⟨fun _ ↦ trivial⟩

/-- Observable degradation phase of asset $m$ induced by hidden state `h`. -/
def HiddenState.obsPhase {M : ℕ} {net : MaintenanceNetwork M} (h : HiddenState net) (m : Fin M) :
    DegradationPhase := (net.assets m).phaseOf (h.state m)

@[simp, grind =] lemma HiddenState.obsPhase_apply {M : ℕ} {net : MaintenanceNetwork M}
    (h : HiddenState net) (m : Fin M) : h.obsPhase m = (net.assets m).phaseOf (h.state m) := rfl

/-- Observable network state $o \in \Omega$ available under censored phase observation. -/
@[ext]
structure ObsState (M : ℕ) where
  /-- Observable degradation phase $\tilde{x}_m$ of each asset $m$. -/
  phase : Fin M → DegradationPhase
  /-- Current location $\ell \in \mathcal{M}$ of the maintenance engineer. -/
  loc : Fin M
  /-- Indicator $\iota$ of whether the engineer is currently performing maintenance. -/
  maintaining : Bool
  /-- Remaining busy time $\delta \in \mathbb{N}$ until the engineer becomes available. -/
  remTime : ℕ
  /-- Elapsed time $\tilde{t}_m \in \mathbb{N}$ since asset $m$ entered `phase m`. -/
  obsElapsed : Fin M → ℕ

/-- Canonical tuple equivalence for `ObsState`. -/
def ObsState.equivTuple (M : ℕ) :
    ObsState M ≃ (Fin M → DegradationPhase) × Fin M × Bool × ℕ × (Fin M → ℕ) where
  toFun o := (o.phase, o.loc, o.maintaining, o.remTime, o.obsElapsed)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv o := by cases o; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Decidable equality on `ObsState`. -/
instance instDecidableEqObsState {M : ℕ} : DecidableEq (ObsState M) :=
  Equiv.decidableEq (ObsState.equivTuple M)

/-- Countability of the observable state space $\Omega$. -/
instance instCountableObsState {M : ℕ} : Countable (ObsState M) :=
  (ObsState.equivTuple M).injective.countable

/-- Discrete measurable space (`⊤`) on `ObsState`. -/
instance instMeasurableSpaceObsState {M : ℕ} : MeasurableSpace (ObsState M) := ⊤

/-- Discrete measurable singletons on `ObsState`. -/
instance instDiscreteMeasurableSpaceObsState {M : ℕ} :
    DiscreteMeasurableSpace (ObsState M) := ⟨fun _ ↦ trivial⟩

/-- Decision-maker action $u \in \mathcal{U} = \{u_m\}_{m=0}^{M-1} \cup \{v\}$. -/
inductive MaintAction (M : ℕ) : Type
  /-- Action $u_m$: initiate travel to location $m \ne \ell$, or continue/idle when $m = \ell$. -/
  | travel (m : Fin M)
  /-- Action $v$: initiate maintenance at the engineer's current location $\ell$. -/
  | maintain
  deriving DecidableEq

/-- Canonical equivalence between `MaintAction M` and `Option (Fin M)`. -/
def MaintAction.equivOption (M : ℕ) : MaintAction M ≃ Option (Fin M) where
  toFun | .travel m => some m | .maintain => none
  invFun | some m => .travel m | none => .maintain
  left_inv u := by cases u <;> rfl
  right_inv o := by cases o <;> rfl

/-- Finite action space instance for `MaintAction M`. -/
instance instFintypeMaintAction {M : ℕ} : Fintype (MaintAction M) :=
  Fintype.ofEquiv (Option (Fin M)) (MaintAction.equivOption M).symm

@[simp, grind =] lemma card_maintAction (M : ℕ) : Fintype.card (MaintAction M) = M + 1 := by
  simpa using Fintype.card_congr (MaintAction.equivOption M)

/-- Discrete measurable space (`⊤`) on `MaintAction M`. -/
instance instMeasurableSpaceMaintAction {M : ℕ} : MeasurableSpace (MaintAction M) := ⊤

/-- Discrete measurable singletons on `MaintAction M`. -/
instance instDiscreteMeasurableSpaceMaintAction {M : ℕ} :
    DiscreteMeasurableSpace (MaintAction M) := ⟨fun _ ↦ trivial⟩

section ActionsAndTransitions

variable {M : ℕ} {net : MaintenanceNetwork M}

/-- State-dependent admissible action set $\mathcal{U}(h)$. -/
def admissibleActions (h : HiddenState net) : Finset (MaintAction M) :=
  if h.remTime = 0 then Finset.univ else {MaintAction.travel h.loc}

lemma admissibleActions_def (h : HiddenState net) :
    admissibleActions h = if h.remTime = 0 then Finset.univ else {MaintAction.travel h.loc} := rfl
@[simp] lemma admissibleActions_of_remTime_eq_zero {h : HiddenState net} (hh : h.remTime = 0) :
    admissibleActions h = Finset.univ := ite_eq_left hh
@[simp] lemma admissibleActions_of_remTime_ne_zero {h : HiddenState net} (hh : h.remTime ≠ 0) :
    admissibleActions h = {MaintAction.travel h.loc} := ite_eq_right hh

/-- Membership characterization of `admissibleActions`. -/
@[simp, grind =] theorem mem_admissibleActions_iff {h : HiddenState net} {u : MaintAction M} :
    u ∈ admissibleActions h ↔ h.remTime = 0 ∨ u = MaintAction.travel h.loc := by
  rw [admissibleActions_def]; split_ifs with hh <;> simp [hh]

lemma travel_loc_mem_admissibleActions (h : HiddenState net) :
    MaintAction.travel h.loc ∈ admissibleActions h := mem_admissibleActions_iff.mpr (Or.inr rfl)

/-- Every hidden state admits at least one admissible action (`MaintAction.travel h.loc`). -/
theorem admissibleActions_nonempty (h : HiddenState net) : (admissibleActions h).Nonempty :=
  ⟨MaintAction.travel h.loc, travel_loc_mem_admissibleActions h⟩

/-- Observable-state admissible action set $\mathcal{U}(o)$, depending only on `(o.loc,
o.remTime)`. -/
def obsAdmissibleActions (o : ObsState M) : Finset (MaintAction M) :=
  if o.remTime = 0 then Finset.univ else {MaintAction.travel o.loc}

lemma obsAdmissibleActions_def (o : ObsState M) :
    obsAdmissibleActions o =
      if o.remTime = 0 then Finset.univ else {MaintAction.travel o.loc} := rfl

/-- Membership characterization of `obsAdmissibleActions`. -/
@[simp, grind =] theorem mem_obsAdmissibleActions_iff {o : ObsState M} {u : MaintAction M} :
    u ∈ obsAdmissibleActions o ↔ o.remTime = 0 ∨ u = MaintAction.travel o.loc := by
  rw [obsAdmissibleActions_def]; split_ifs with ho <;> simp [ho]

/-- Every observable state admits at least one admissible action (`MaintAction.travel o.loc`). -/
theorem obsAdmissibleActions_nonempty (o : ObsState M) : (obsAdmissibleActions o).Nonempty :=
  ⟨MaintAction.travel o.loc, mem_obsAdmissibleActions_iff.mpr (Or.inr rfl)⟩

/-- `obsAdmissibleActions` depends only on `(o.loc, o.remTime)`. -/
theorem obsAdmissibleActions_congr {o₁ o₂ : ObsState M}
    (hloc : o₁.loc = o₂.loc) (hrem : o₁.remTime = o₂.remTime) :
    obsAdmissibleActions o₁ = obsAdmissibleActions o₂ := by
  simp [obsAdmissibleActions_def, hloc, hrem]

/-- Agreement of `obsAdmissibleActions` and `admissibleActions` whenever `(loc, remTime)` match. -/
theorem obsAdmissibleActions_eq_admissibleActions {h : HiddenState net} {o : ObsState M}
    (hloc : o.loc = h.loc) (hrem : o.remTime = h.remTime) :
    obsAdmissibleActions o = admissibleActions h := by
  simp [obsAdmissibleActions_def, admissibleActions_def, hloc, hrem]

/-! ### Subsection 5: Action transition $h \xrightarrow{u} h^u$ and network transition `stepPMF` -/

/-- Deterministic post-action state update $h \xrightarrow{u} h^u$ covering continuation/idling,
travel initiation, preventive maintenance initiation, and corrective maintenance initiation. -/
def actionStep (h : HiddenState net) (u : MaintAction M) : HiddenState net :=
  match u with
  | .travel m =>
    if m = h.loc then h
    else { state := h.state, loc := m, maintaining := false,
           remTime := net.travelTime h.loc m, elapsed := h.elapsed }
  | .maintain =>
    if h.state h.loc = (net.assets h.loc).failedIdx then
      { state := h.state, loc := h.loc, maintaining := true,
        remTime := (net.assets h.loc).cmDuration, elapsed := h.elapsed }
    else
      { state := Function.update h.state h.loc (net.assets h.loc).failedIdx,
        loc := h.loc, maintaining := true, remTime := (net.assets h.loc).pmDuration,
        elapsed := Function.update h.elapsed h.loc 0 }

lemma actionStep_travel_def (h : HiddenState net) (m : Fin M) :
    actionStep h (.travel m) =
      if m = h.loc then h
      else { state := h.state, loc := m, maintaining := false,
             remTime := net.travelTime h.loc m, elapsed := h.elapsed } := rfl

/-- Case 1 of $h \xrightarrow{u} h^u$: continuing or idling at `h.loc` leaves `h` unchanged. -/
@[simp, grind =] theorem actionStep_travel_self (h : HiddenState net) :
    actionStep h (.travel h.loc) = h := by simp [actionStep]

/-- Case 2 of $h \xrightarrow{u} h^u$: initiating travel to $m \ne \ell$. -/
theorem actionStep_travel_of_ne (h : HiddenState net) {m : Fin M} (hm : m ≠ h.loc) :
    actionStep h (.travel m) =
      { state := h.state, loc := m, maintaining := false,
        remTime := net.travelTime h.loc m, elapsed := h.elapsed } := by simp [actionStep, hm]

/-- Case 3 of $h \xrightarrow{u} h^u$: initiating preventive maintenance at `h.loc`. -/
theorem actionStep_maintain_of_ne_failed (h : HiddenState net)
    (hpm : h.state h.loc ≠ (net.assets h.loc).failedIdx) :
    actionStep h .maintain =
      { state := Function.update h.state h.loc (net.assets h.loc).failedIdx,
        loc := h.loc, maintaining := true, remTime := (net.assets h.loc).pmDuration,
        elapsed := Function.update h.elapsed h.loc 0 } := by simp [actionStep, hpm]

/-- Case 4 of $h \xrightarrow{u} h^u$: initiating corrective maintenance at `h.loc`. -/
theorem actionStep_maintain_of_eq_failed (h : HiddenState net)
    (hcm : h.state h.loc = (net.assets h.loc).failedIdx) :
    actionStep h .maintain =
      { state := h.state, loc := h.loc, maintaining := true,
        remTime := (net.assets h.loc).cmDuration, elapsed := h.elapsed } := by
  simp [actionStep, hcm]

@[simp, grind =] lemma actionStep_travel_state (h : HiddenState net) (m : Fin M) :
    (actionStep h (.travel m)).state = h.state := by rw [actionStep_travel_def]; split_ifs <;> rfl
@[simp, grind =] lemma actionStep_travel_loc (h : HiddenState net) (m : Fin M) :
    (actionStep h (.travel m)).loc = m := by
  rw [actionStep_travel_def]; split_ifs with hm <;> simp [hm]
@[simp, grind =] lemma actionStep_travel_elapsed (h : HiddenState net) (m : Fin M) :
    (actionStep h (.travel m)).elapsed = h.elapsed := by
  rw [actionStep_travel_def]; split_ifs <;> rfl
@[simp, grind =] lemma actionStep_maintain_loc (h : HiddenState net) :
    (actionStep h .maintain).loc = h.loc := by simp only [actionStep]; split_ifs <;> rfl
@[simp, grind =] lemma actionStep_maintain_maintaining (h : HiddenState net) :
    (actionStep h .maintain).maintaining = true := by simp only [actionStep]; split_ifs <;> rfl
@[simp, grind =] lemma actionStep_maintain_state_loc (h : HiddenState net) :
    (actionStep h .maintain).state h.loc = (net.assets h.loc).failedIdx := by
  simp only [actionStep]; split_ifs with hcm; exacts [hcm, by simp]
lemma actionStep_maintain_state_of_ne (h : HiddenState net) {m : Fin M} (hm : m ≠ h.loc) :
    (actionStep h .maintain).state m = h.state m := by
  simp only [actionStep]; split_ifs; exacts [rfl, Function.update_of_ne hm _ _]
@[simp] lemma actionStep_state_of_ne_loc (h : HiddenState net) (u : MaintAction M) {m : Fin M}
    (hm : m ≠ h.loc) : (actionStep h u).state m = h.state m := by
  cases u with
  | travel k => simp
  | maintain => exact actionStep_maintain_state_of_ne h hm

/-- Initiating maintenance always sets a strictly positive remaining maintenance duration. -/
theorem actionStep_maintain_remTime_pos (h : HiddenState net) :
    0 < (actionStep h .maintain).remTime := by
  simp only [actionStep]; split_ifs
  · exact (net.assets h.loc).cmDuration.2
  · exact (net.assets h.loc).pmDuration.2

/-- Single-period stochastic evolution of machine $m$ from post-action state `h`: maintenance
completion `(0, 0)` when `(loc, maintaining, remTime) = (m, true, 1)`, failed absorption
`(failedIdx, elapsed + 1)` when failed, and Bernoulli step hazard transition otherwise. -/
noncomputable def machineStepPMF (h : HiddenState net) (m : Fin M) :
    PMF (Fin (net.assets m).numStates × ℕ) :=
  if h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1 then PMF.pure (0, 0)
  else if hfail : h.state m = (net.assets m).failedIdx then
    PMF.pure ((net.assets m).failedIdx, h.elapsed m + 1)
  else
    let x := (net.assets m).toNonFailed hfail
    bernoulliChoicePMF ((net.assets m).succState hfail, 0) (h.state m, h.elapsed m + 1)
      ((net.assets m).hazardProb x (h.elapsed m))
      ((net.assets m).hazardProb_nonneg x (h.elapsed m))
      ((net.assets m).hazardProb_le_one x (h.elapsed m))

lemma machineStepPMF_def (h : HiddenState net) (m : Fin M) :
    machineStepPMF h m =
      if h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1 then PMF.pure (0, 0)
      else if hfail : h.state m = (net.assets m).failedIdx then
        PMF.pure ((net.assets m).failedIdx, h.elapsed m + 1)
      else
        bernoulliChoicePMF ((net.assets m).succState hfail, 0) (h.state m, h.elapsed m + 1)
          ((net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m))
          ((net.assets m).hazardProb_nonneg _ _) ((net.assets m).hazardProb_le_one _ _) := rfl

/-- Branch 1 of `machineStepPMF`: maintenance completion resets machine $m$ to `(0, 0)`. -/
@[simp] theorem machineStepPMF_of_completing {h : HiddenState net} {m : Fin M}
    (hc : h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1) :
    machineStepPMF h m = PMF.pure (0, 0) := ite_eq_left hc

/-- Branch 2 of `machineStepPMF`: a failed machine not completing maintenance stays failed. -/
@[simp] theorem machineStepPMF_of_failed {h : HiddenState net} {m : Fin M}
    (hnc : ¬ (h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1))
    (hfail : h.state m = (net.assets m).failedIdx) :
    machineStepPMF h m = PMF.pure ((net.assets m).failedIdx, h.elapsed m + 1) := by
  rw [machineStepPMF_def, ite_eq_right hnc, dite_eq_left hfail]

/-- Branch 3 of `machineStepPMF`: Bernoulli hazard step on a non-failed machine. -/
theorem machineStepPMF_of_nonFailed {h : HiddenState net} {m : Fin M}
    (hnc : ¬ (h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1))
    (hfail : h.state m ≠ (net.assets m).failedIdx) :
    machineStepPMF h m =
      bernoulliChoicePMF ((net.assets m).succState hfail, 0) (h.state m, h.elapsed m + 1)
        ((net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m))
        ((net.assets m).hazardProb_nonneg _ _) ((net.assets m).hazardProb_le_one _ _) := by
  rw [machineStepPMF_def, ite_eq_right hnc, dite_eq_right hfail]

/-- In Branch 3, the transition probability to `(succState, 0)` equals `hazardProb`. -/
@[simp] theorem toReal_machineStepPMF_succState {h : HiddenState net} {m : Fin M}
    (hnc : ¬ (h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1))
    (hfail : h.state m ≠ (net.assets m).failedIdx) :
    (machineStepPMF h m ((net.assets m).succState hfail, 0)).toReal =
      (net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m) := by
  have hne : ((net.assets m).succState hfail, (0 : ℕ)) ≠ (h.state m, h.elapsed m + 1) :=
    fun heq ↦ Nat.succ_ne_zero (h.elapsed m) (congrArg Prod.snd heq).symm
  rw [machineStepPMF_of_nonFailed hnc hfail, bernoulliChoicePMF_apply_left hne,
    ENNReal.toReal_ofReal ((net.assets m).hazardProb_nonneg _ _)]

/-- In Branch 3, the retention probability at `(h.state m, h.elapsed m + 1)` equals
`1 - hazardProb`. -/
@[simp] theorem toReal_machineStepPMF_stay {h : HiddenState net} {m : Fin M}
    (hnc : ¬ (h.loc = m ∧ h.maintaining = true ∧ h.remTime = 1))
    (hfail : h.state m ≠ (net.assets m).failedIdx) :
    (machineStepPMF h m (h.state m, h.elapsed m + 1)).toReal =
      1 - (net.assets m).hazardProb ((net.assets m).toNonFailed hfail) (h.elapsed m) := by
  have hne : ((net.assets m).succState hfail, (0 : ℕ)) ≠ (h.state m, h.elapsed m + 1) :=
    fun heq ↦ Nat.succ_ne_zero (h.elapsed m) (congrArg Prod.snd heq).symm
  rw [machineStepPMF_of_nonFailed hnc hfail, bernoulliChoicePMF_apply_right hne,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((net.assets m).hazardProb_le_one _ _))]

/-- Assemble a hidden network state from per-machine `(state, elapsed)` pairs and engineer status
`(loc, maintaining, remTime)`. -/
def assembleHiddenState (loc : Fin M) (maintaining : Bool) (remTime : ℕ)
    (w : (m : Fin M) → Fin (net.assets m).numStates × ℕ) : HiddenState net :=
  ⟨fun m ↦ (w m).1, loc, maintaining, remTime, fun m ↦ (w m).2⟩

private lemma assembleHiddenState_injective (loc : Fin M) (maintaining : Bool) (remTime : ℕ) :
    Function.Injective (assembleHiddenState (net := net) loc maintaining remTime) :=
  fun _ _ h ↦ funext fun m ↦ Prod.ext (congr_fun (congrArg HiddenState.state h) m)
    (congr_fun (congrArg HiddenState.elapsed h) m)

/-- Full one-step DTMPA Markov transition kernel `stepPMF h u : PMF (HiddenState net)`, built from
`hu = actionStep h u`, independent product `PMF` across `Fin M` of `machineStepPMF hu m`, and
updated engineer triple `(hu.loc, hu.maintaining, hu.remTime - 1)`. -/
noncomputable def stepPMF (h : HiddenState net) (u : MaintAction M) : PMF (HiddenState net) :=
  let hu := actionStep h u
  (finProdPMF fun m ↦ machineStepPMF hu m).map
    (assembleHiddenState hu.loc hu.maintaining (hu.remTime - 1))

lemma stepPMF_def (h : HiddenState net) (u : MaintAction M) :
    stepPMF h u = (finProdPMF fun m ↦ machineStepPMF (actionStep h u) m).map
      (assembleHiddenState (actionStep h u).loc (actionStep h u).maintaining
        ((actionStep h u).remTime - 1)) := rfl

/-- Explicit product factorization of `stepPMF h u h'` across all machines $m \in
\mathrm{Fin}\,M$. -/
@[simp, grind =] theorem stepPMF_apply (h : HiddenState net) (u : MaintAction M)
    (h' : HiddenState net) :
    stepPMF h u h' =
      if h'.loc = (actionStep h u).loc ∧ h'.maintaining = (actionStep h u).maintaining ∧
          h'.remTime = (actionStep h u).remTime - 1 then
        ∏ m : Fin M, machineStepPMF (actionStep h u) m (h'.state m, h'.elapsed m)
      else 0 := by
  rw [stepPMF_def]; set hu := actionStep h u
  split_ifs with heng
  · rcases heng with ⟨hloc, hmaint, hrem⟩
    let w : (m : Fin M) → Fin (net.assets m).numStates × ℕ := fun m ↦ (h'.state m, h'.elapsed m)
    have hh' : h' = assembleHiddenState hu.loc hu.maintaining (hu.remTime - 1) w := by
      ext m <;> simp [assembleHiddenState, w, hloc, hmaint, hrem]
    conv_lhs => rw [hh']
    rw [pmf_map_injective_apply (assembleHiddenState_injective _ _ _), finProdPMF_apply]
  · refine pmf_map_apply_of_forall_ne _ _ fun w hw ↦ heng ?_
    subst hw; exact ⟨rfl, rfl, rfl⟩

/-- Real-valued transition probability factorization of `(stepPMF h u h').toReal`. -/
theorem toReal_stepPMF_apply (h : HiddenState net) (u : MaintAction M) (h' : HiddenState net) :
    (stepPMF h u h').toReal =
      if h'.loc = (actionStep h u).loc ∧ h'.maintaining = (actionStep h u).maintaining ∧
          h'.remTime = (actionStep h u).remTime - 1 then
        ∏ m : Fin M, (machineStepPMF (actionStep h u) m (h'.state m, h'.elapsed m)).toReal
      else 0 := by
  rw [stepPMF_apply]; split_ifs
  · exact ENNReal.toReal_prod Finset.univ _
  · exact ENNReal.toReal_zero

/-- Marginal transition distribution of machine $m$'s `(state, elapsed)` pair under `stepPMF`. -/
@[simp] theorem map_machine_stepPMF (h : HiddenState net) (u : MaintAction M) (m : Fin M) :
    (stepPMF h u).map (fun h' ↦ (h'.state m, h'.elapsed m)) =
      machineStepPMF (actionStep h u) m := by
  rw [stepPMF_def, PMF.map_comp]
  exact map_eval_finProdPMF (fun k ↦ machineStepPMF (actionStep h u) k) m

/-- Deterministic engineer-status update `(loc, maintaining, remTime - 1)` under `stepPMF`. -/
@[simp] theorem map_engineer_stepPMF (h : HiddenState net) (u : MaintAction M) :
    (stepPMF h u).map (fun h' ↦ (h'.loc, h'.maintaining, h'.remTime)) =
      PMF.pure ((actionStep h u).loc, (actionStep h u).maintaining,
        (actionStep h u).remTime - 1) := by
  have hconst : ((fun h' : HiddenState net ↦ (h'.loc, h'.maintaining, h'.remTime)) ∘
      assembleHiddenState (net := net) (actionStep h u).loc (actionStep h u).maintaining
        ((actionStep h u).remTime - 1)) =
      Function.const _ ((actionStep h u).loc, (actionStep h u).maintaining,
        (actionStep h u).remTime - 1) := rfl
  rw [stepPMF_def, PMF.map_comp, hconst, PMF.map_const]

end ActionsAndTransitions

/-! ### Subsection 6: Immediate network cost functions and PM downtime comparison -/

section Costs

variable {M : ℕ} (net : MaintenanceNetwork M)

/-- Immediate maintenance-initiation cost incurred at `(h, u)`. -/
def maintInitCost (h : HiddenState net) (u : MaintAction M) : ℝ :=
  match u with
  | .travel _ => 0
  | .maintain =>
    if h.state h.loc = (net.assets h.loc).failedIdx then ((net.assets h.loc).cmCost : ℝ)
    else ((net.assets h.loc).pmCost : ℝ)

lemma maintInitCost_nonneg (h : HiddenState net) (u : MaintAction M) :
    0 ≤ maintInitCost net h u := by
  cases u with
  | travel _ => exact le_rfl
  | maintain => simp only [maintInitCost]; split_ifs <;> exact NNReal.coe_nonneg _

/-- Pre-action immediate network cost $C_{\mathrm{lit}}(h, u)$, summing downtime indicators over
pre-action states `h.state m = failedIdx`. -/
def stepCostLiteral (h : HiddenState net) (u : MaintAction M) : ℝ :=
  maintInitCost net h u +
    ∑ m : Fin M, if h.state m = (net.assets m).failedIdx then ((net.assets m).dtCost : ℝ) else 0

lemma stepCostLiteral_def (h : HiddenState net) (u : MaintAction M) :
    stepCostLiteral net h u = maintInitCost net h u +
      ∑ m : Fin M,
        if h.state m = (net.assets m).failedIdx then ((net.assets m).dtCost : ℝ) else 0 := rfl

/-- Post-action network cost $C(h, u)$ evaluating downtime on `(actionStep h u).state m =
failedIdx`, counting an asset under preventive maintenance as down throughout repair. -/
def stepCost (h : HiddenState net) (u : MaintAction M) : ℝ :=
  maintInitCost net h u +
    ∑ m : Fin M,
      if (actionStep h u).state m = (net.assets m).failedIdx then ((net.assets m).dtCost : ℝ)
      else 0

lemma stepCost_def (h : HiddenState net) (u : MaintAction M) :
    stepCost net h u = maintInitCost net h u +
      ∑ m : Fin M,
        if (actionStep h u).state m = (net.assets m).failedIdx then ((net.assets m).dtCost : ℝ)
        else 0 := rfl

/-- Uniform upper bound $\max_m \max(c_m^{\mathrm{CM}}, c_m^{\mathrm{PM}}) +
\sum_m c_m^{\mathrm{DT}}$ on one-step network cost. -/
def networkCostBound : ℝ :=
  ((Finset.univ.sup fun m : Fin M ↦ max (net.assets m).cmCost (net.assets m).pmCost : NNReal) :
      ℝ) + ∑ m : Fin M, ((net.assets m).dtCost : ℝ)

lemma networkCostBound_def :
    networkCostBound net =
      ((Finset.univ.sup fun m : Fin M ↦
          max (net.assets m).cmCost (net.assets m).pmCost : NNReal) : ℝ) +
        ∑ m : Fin M, ((net.assets m).dtCost : ℝ) := rfl

/-- Nonnegativity of `stepCostLiteral`. -/
theorem stepCostLiteral_nonneg (h : HiddenState net) (u : MaintAction M) :
    0 ≤ stepCostLiteral net h u := by
  refine add_nonneg (maintInitCost_nonneg net h u) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs; exacts [NNReal.coe_nonneg _, le_rfl]

/-- Nonnegativity of the one-step network cost `stepCost`. -/
theorem stepCost_nonneg (h : HiddenState net) (u : MaintAction M) :
    0 ≤ stepCost net h u := by
  refine add_nonneg (maintInitCost_nonneg net h u) (Finset.sum_nonneg fun m _ ↦ ?_)
  split_ifs; exacts [NNReal.coe_nonneg _, le_rfl]

private lemma maintInitCost_le_sup (h : HiddenState net) (u : MaintAction M) :
    maintInitCost net h u ≤
      ((Finset.univ.sup fun m : Fin M ↦
          max (net.assets m).cmCost (net.assets m).pmCost : NNReal) : ℝ) := by
  cases u with
  | travel _ => exact NNReal.coe_nonneg _
  | maintain =>
    have hsup : max (net.assets h.loc).cmCost (net.assets h.loc).pmCost ≤
        Finset.univ.sup fun m : Fin M ↦ max (net.assets m).cmCost (net.assets m).pmCost :=
      Finset.le_sup (f := fun m : Fin M ↦ max (net.assets m).cmCost (net.assets m).pmCost)
        (Finset.mem_univ h.loc)
    simp only [maintInitCost]; split_ifs
    · exact_mod_cast (le_max_left _ _).trans hsup
    · exact_mod_cast (le_max_right _ _).trans hsup

/-- Uniform upper bound `stepCost net h u ≤ networkCostBound net`. -/
theorem stepCost_le_bound (h : HiddenState net) (u : MaintAction M) :
    stepCost net h u ≤ networkCostBound net := by
  refine add_le_add (maintInitCost_le_sup net h u) (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs; exacts [le_rfl, NNReal.coe_nonneg _]

/-- Uniform upper bound `stepCostLiteral net h u ≤ networkCostBound net`. -/
theorem stepCostLiteral_le_bound (h : HiddenState net) (u : MaintAction M) :
    stepCostLiteral net h u ≤ networkCostBound net := by
  refine add_le_add (maintInitCost_le_sup net h u) (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs; exacts [le_rfl, NNReal.coe_nonneg _]

/-- Outside preventive maintenance initiation, `stepCost` and `stepCostLiteral` coincide. -/
theorem stepCost_eq_stepCostLiteral_of_not_pm (h : HiddenState net) (u : MaintAction M)
    (hnpm : ¬ (u = .maintain ∧ h.state h.loc ≠ (net.assets h.loc).failedIdx)) :
    stepCost net h u = stepCostLiteral net h u := by
  have hstate : (actionStep h u).state = h.state := by
    cases u with
    | travel m => exact actionStep_travel_state h m
    | maintain =>
      rw [actionStep_maintain_of_eq_failed h (Classical.not_not.mp fun hne ↦ hnpm ⟨rfl, hne⟩)]
  rw [stepCost_def, stepCostLiteral_def, hstate]

/-- At preventive maintenance initiation, `stepCost` exceeds `stepCostLiteral` by `dtCost`. -/
theorem stepCost_pm_sub_stepCostLiteral (h : HiddenState net)
    (hpm : h.state h.loc ≠ (net.assets h.loc).failedIdx) :
    stepCost net h .maintain - stepCostLiteral net h .maintain =
      ((net.assets h.loc).dtCost : ℝ) := by
  rw [stepCost_def, stepCostLiteral_def, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single h.loc]
  · simp [hpm]
  · intro m _ hm; rw [actionStep_maintain_state_of_ne h hm, sub_self]
  · intro hmem; exact (hmem (Finset.mem_univ h.loc)).elim

/-- Observable-state formulation $C(o, u)$ of `stepCost`. -/
def obsStepCost (o : ObsState M) (u : MaintAction M) : ℝ :=
  (match u with
    | .travel _ => 0
    | .maintain =>
      if o.phase o.loc = .failed then ((net.assets o.loc).cmCost : ℝ)
      else ((net.assets o.loc).pmCost : ℝ)) +
    ∑ m : Fin M,
      if o.phase m = .failed ∨ (u = .maintain ∧ m = o.loc) then ((net.assets m).dtCost : ℝ) else 0

lemma obsStepCost_def (o : ObsState M) (u : MaintAction M) :
    obsStepCost net o u =
      (match u with
        | .travel _ => 0
        | .maintain =>
          if o.phase o.loc = .failed then ((net.assets o.loc).cmCost : ℝ)
          else ((net.assets o.loc).pmCost : ℝ)) +
        ∑ m : Fin M,
          if o.phase m = .failed ∨ (u = .maintain ∧ m = o.loc) then ((net.assets m).dtCost : ℝ)
          else 0 := rfl

/-- Observable sufficiency: `obsStepCost net o u = stepCost net h u` whenever phases and `loc`
agree. -/
theorem obsStepCost_eq_stepCost {h : HiddenState net} {o : ObsState M} (u : MaintAction M)
    (hphase : ∀ m, o.phase m = (net.assets m).phaseOf (h.state m)) (hloc : o.loc = h.loc) :
    obsStepCost net o u = stepCost net h u := by
  rw [obsStepCost_def, stepCost_def, hloc]
  congr 1
  · cases u with | travel _ => rfl | maintain => simp [maintInitCost, hphase h.loc]
  · refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hiff : (o.phase m = .failed ∨ u = .maintain ∧ m = h.loc) ↔
        (actionStep h u).state m = (net.assets m).failedIdx := by
      rw [hphase m, AssetDegradation.phaseOf_eq_failed_iff]
      cases u with
      | travel k => simp
      | maintain =>
        rcases eq_or_ne m h.loc with rfl | hm
        · simp
        · simp [hm]
    simp [hiff]

end Costs

/-! ### Subsection 7: Geometric sojourn laws and concrete two-asset network witness -/

private def pnatSuccEquiv : ℕ ≃ ℕ+ where
  toFun n := ⟨n + 1, Nat.succ_pos n⟩
  invFun k := k.1 - 1
  left_inv n := Nat.add_sub_cancel n 1
  right_inv k := Subtype.ext (Nat.sub_add_cancel k.2)

/-- Positive-integer geometric sojourn law $\mathrm{Geo}(p)$ on $\mathbb{N}^+$ assigning mass
$p(1 - p)^{k - 1}$ to $k \ge 1$ for $p \in (0, 1)$. -/
noncomputable def geometricPNatPMF {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : PMF ℕ+ :=
  ⟨fun k ↦ ENNReal.ofReal (shiftedGeometricSeq p k.1), by
    have hker := isProperDiscreteRenewalKernel_shiftedGeometricSeq hp
    have hsum_succ : Summable (fun n : ℕ ↦ shiftedGeometricSeq p (n + 1)) :=
      (_root_.summable_nat_add_iff 1).mpr hker.summable
    have htsum_real : (∑' n : ℕ, shiftedGeometricSeq p (n + 1)) = 1 := by
      have hsplit := hker.summable.tsum_eq_zero_add
      rw [hker.tsum_eq_one, hker.zero_eq, zero_add] at hsplit; exact hsplit.symm
    have htsum_enn : (∑' n : ℕ, ENNReal.ofReal (shiftedGeometricSeq p (n + 1))) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ hker.nonneg (n + 1)) hsum_succ,
        htsum_real, ENNReal.ofReal_one]
    have htsum_pnat : (∑' k : ℕ+, ENNReal.ofReal (shiftedGeometricSeq p k.1)) = 1 := by
      rw [← pnatSuccEquiv.tsum_eq]; exact htsum_enn
    exact CompleteLattice.summable.hasSum_iff.mpr htsum_pnat⟩

@[simp, grind =] lemma geometricPNatPMF_apply {p : ℝ} (hp : p ∈ Set.Ioo 0 1) (k : ℕ+) :
    geometricPNatPMF hp k = ENNReal.ofReal (p * (1 - p) ^ (k.1 - 1)) := by
  obtain ⟨n, rfl⟩ := pnatSuccEquiv.surjective k
  change ENNReal.ofReal (shiftedGeometricSeq p (n + 1)) = ENNReal.ofReal (p * (1 - p) ^ n)
  rw [shiftedGeometricSeq_succ]

/-- Under `geometricPNatPMF hp`, `hazardProb` is constant (`= p`) at every elapsed time `t : ℕ`. -/
theorem AssetDegradation.hazardProb_eq_of_stepLaw_geometric (a : AssetDegradation)
    (x : Fin (a.healthyStates + a.alertStates)) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hstep : a.stepLaw x = geometricPNatPMF hp) (t : ℕ) :
    a.hazardProb x t = p := by
  have hseq : a.stepKernelSeq x = shiftedGeometricSeq p := by
    funext n; cases n with
    | zero => simp
    | succ k =>
      have hk : ((⟨k + 1, Nat.succ_pos k⟩ : ℕ+).1 - 1) = k := Nat.add_sub_cancel k 1
      rw [a.stepKernelSeq_succ, hstep, geometricPNatPMF_apply hp ⟨k + 1, Nat.succ_pos k⟩, hk,
        shiftedGeometricSeq_succ,
        ENNReal.toReal_ofReal (mul_nonneg hp.1.le (pow_nonneg (by linarith [hp.2]) k))]
  have hsurv : discreteRenewalSurvival (a.stepKernelSeq x) t ≠ 0 := by
    rw [hseq, discreteRenewalSurvival_shiftedGeometricSeq hp]
    exact pow_ne_zero t (by linarith [hp.2])
  rw [a.hazardProb_of_survival_ne_zero x hsurv, hseq,
    discreteRenewalHazard_shiftedGeometricSeq hp (Nat.le_add_left 1 t)]

/-- Concrete non-degenerate two-asset maintenance network witness (`M2-Q2Q3` with cost structure
`C3` and positive inter-location travel times $\theta_{0,1} = \theta_{1,0} = 2$): both assets have
`healthyStates = 1` and `alertStates = 3 ≥ 2` (`numStates = 5`). -/
noncomputable def twoAssetWitness : MaintenanceNetwork 2 where
  assets m :=
    if m = 0 then
      { healthyStates := 1, alertStates := 3,
        stepLaw := fun x ↦
          if x.1 = 0 then geometricPNatPMF (p := 1 / 5) ⟨by norm_num, by norm_num⟩
          else geometricPNatPMF (p := 3 / 10) ⟨by norm_num, by norm_num⟩,
        pmDuration := 1, cmDuration := 2, pmCost := 1, cmCost := 4, dtCost := 1 }
    else
      { healthyStates := 1, alertStates := 3,
        stepLaw := fun x ↦
          if x.1 = 0 then geometricPNatPMF (p := 1 / 5) ⟨by norm_num, by norm_num⟩
          else geometricPNatPMF (p := 7 / 10) ⟨by norm_num, by norm_num⟩,
        pmDuration := 1, cmDuration := 2, pmCost := 1, cmCost := 4, dtCost := 1 }
  travelTime i j := if i = j then 0 else 2

/-- Both assets in `twoAssetWitness` satisfy `IsCostOrdered`, have
`alertStates = 3 ≥ 2`, and have positive travel times `travelTime 0 1 = travelTime 1 0 = 2`. -/
theorem twoAssetWitness_intended_domain :
    twoAssetWitness.IsCostOrdered ∧
      (∀ m : Fin 2, 2 ≤ ((twoAssetWitness.assets m).alertStates : ℕ)) ∧
      twoAssetWitness.travelTime 0 1 = 2 ∧ twoAssetWitness.travelTime 1 0 = 2 := by
  rw [MaintenanceNetwork.isCostOrdered_iff]
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, rfl, rfl⟩ <;> fin_cases m <;> norm_num [twoAssetWitness]

/-- Concrete hidden state of `twoAssetWitness` with asset `0` at `alertIdx`,
asset `1` healthy (`0`), and an idle engineer at location `0`. -/
noncomputable def twoAssetAlertState : HiddenState twoAssetWitness where
  state m := if m = 0 then (twoAssetWitness.assets m).alertIdx else 0
  loc := 0
  maintaining := false
  remTime := 0
  elapsed _ := 0

/-- Explicit evaluation of `stepCost` and `stepCostLiteral` on `twoAssetWitness` at
`twoAssetAlertState`: initiating PM at location `0` incurs `stepCost = 2` vs.
`stepCostLiteral = 1`, while traveling to asset `1` incurs cost `0` and sets `remTime = 2`. -/
theorem stepCost_twoAssetWitness_eval :
    stepCost twoAssetWitness twoAssetAlertState .maintain = 2 ∧
      stepCostLiteral twoAssetWitness twoAssetAlertState .maintain = 1 ∧
      stepCost twoAssetWitness twoAssetAlertState (.travel 1) = 0 ∧
      (actionStep twoAssetAlertState (.travel 1)).remTime = 2 := by
  have hloc : twoAssetAlertState.loc = 0 := rfl
  have h0ne : twoAssetAlertState.state 0 ≠ (twoAssetWitness.assets 0).failedIdx :=
    (twoAssetWitness.assets 0).alertIdx_lt_failedIdx.ne
  have h1ne : twoAssetAlertState.state 1 ≠ (twoAssetWitness.assets 1).failedIdx :=
    (twoAssetWitness.assets 1).healthyIdx_lt_failedIdx.ne
  have hlit : stepCostLiteral twoAssetWitness twoAssetAlertState .maintain = 1 := by
    rw [stepCostLiteral_def, Fin.sum_univ_two, maintInitCost, hloc,
      ite_eq_right h0ne, ite_eq_right h0ne, ite_eq_right h1ne]
    norm_num [twoAssetWitness]
  have hpm : stepCost twoAssetWitness twoAssetAlertState .maintain = 2 := by
    have hgap := stepCost_pm_sub_stepCostLiteral twoAssetWitness twoAssetAlertState (by rwa [hloc])
    rw [hlit, hloc] at hgap
    have hdt : ((twoAssetWitness.assets 0).dtCost : ℝ) = 1 := by norm_num [twoAssetWitness]
    linarith
  have htr : stepCost twoAssetWitness twoAssetAlertState (.travel 1) = 0 := by
    rw [stepCost_eq_stepCostLiteral_of_not_pm _ _ _ (by simp), stepCostLiteral_def,
      Fin.sum_univ_two, ite_eq_right h0ne, ite_eq_right h1ne]
    norm_num [maintInitCost]
  exact ⟨hpm, hlit, htr, rfl⟩

end Papers.arxiv_2105_15119
end
