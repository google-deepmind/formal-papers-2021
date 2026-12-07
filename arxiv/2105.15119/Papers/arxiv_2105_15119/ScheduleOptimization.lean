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

public import Papers.arxiv_2105_15119.Model

/-!
# Deterministic TMP Schedule Feasibility, Tight Initialization, and Backward Slack Optimization

Formalization of combined preventive/corrective maintenance cycle costs, deterministic maintenance
deadlines, single-route schedule feasibility and discounted cost, Algorithm 1 (`Construct initial
schedule`), and Algorithm 2 (`Optimize a schedule`, both literal and slack-repaired forms) from
Section 5.2 and Appendix B of da Costa et al. (`arXiv:2105.15119v2`), proved under standard Lean
axioms.

## Main declarations

- `combinedPMCost`, `combinedCMCost`, `combinedPMCost_eq_div`, `combinedCMCost_eq_div`,
  `tmhDeadline`: combined discounted PM/CM cycle costs and deterministic TMH maintenance deadline
  $t_m = \max\{t, t_a + \tau^* + 1\}$.
- `maintDuration`, `IsFeasibleSchedule`, `IsDeadlineRespecting`, `tmpMachineCost`,
  `tmpScheduleCost`, `tmpMachineCost_eq_step_sum`: deterministic TMP schedule feasibility, deadline
  satisfaction, discounted per-machine and total route costs, and step-by-step cost equivalence.
- `tmhInitialStarts`, `tmhInitialArray`, `isFeasibleSchedule_tmhInitialStarts`,
  `tmhInitialStarts_le_of_feasible`: tight initial schedule of Algorithm 1 and its coordinatewise
  minimality among feasible schedules when $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$.
- `tmhLiteralDelta`, `tmhLiteralOptimize`, `tmhSlackCap`, `tmhDelay`, `tmhOptimizeStarts`,
  `isFeasibleSchedule_tmhOptimizeStarts`, `isDeadlineRespecting_tmhOptimizeStarts`: literal printed
  backward pass vs. repaired backward slack-assignment pass of Algorithm 2.

## Source correspondence

In `solutions.tex` and `appendix.tex` (`arXiv:2105.15119v2`):

- Section 5.2 (``): `combinedPMCost`, `combinedCMCost`, `tmhDeadline`,
  `IsFeasibleSchedule`, `IsDeadlineRespecting`, `tmpMachineCost`, `tmpScheduleCost`.
- Appendix B (``): `tmhInitialStarts`, `tmhInitialArray`,
  `isFeasibleSchedule_tmhInitialStarts`, `tmhInitialStarts_le_of_feasible`.
- Appendix B (``): `tmhLiteralOptimize`, `tmhOptimizeStarts`,
  `isFeasibleSchedule_tmhOptimizeStarts`, `isDeadlineRespecting_tmhOptimizeStarts`.

## Formalization Notes

In `appendix.tex` (`arXiv:2105.15119v2`, dated 2021-05-31),
Algorithm 2 (``, lines 68–75) sets $\delta = t^\sigma_{\mathrm{opt}}(2i) -
\tilde{T}^{\mathrm{f}}_{\sigma(i)}$, reversing the slack sign and omitting the $-1$ preventive
margin (`tmhLiteralOptimize_eq_self_of_lt`, `tmhLiteralOptimize_last_gt_of_lt`). Both the literal
pass `tmhLiteralOptimize` and the slack-repaired pass `tmhOptimizeStarts` are formalized here;
counterexamples and optimality theorems are proved in
`Papers.arxiv_2105_15119.TravelingMaintainer`.
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace Papers.arxiv_2105_15119

open ProbabilityTheory

/-! ### Subsection 1: Combined cycle costs and deterministic TMH deadlines -/

/-- Combined discounted preventive maintenance cycle cost
$\bar{c}^{\mathrm{PM}} = c^{\mathrm{PM}} + c^{\mathrm{DT}} \sum_{i=0}^{t^{\mathrm{PM}}-1}
\gamma^i$. -/
def combinedPMCost (a : AssetDegradation) (γ : ℝ) : ℝ :=
  (a.pmCost : ℝ) + (a.dtCost : ℝ) * ∑ i ∈ Finset.range (a.pmDuration : ℕ), γ ^ i
lemma combinedPMCost_def (a : AssetDegradation) (γ : ℝ) :
    combinedPMCost a γ =
      (a.pmCost : ℝ) + (a.dtCost : ℝ) * ∑ i ∈ Finset.range (a.pmDuration : ℕ), γ ^ i := rfl

/-- Combined discounted corrective maintenance cycle cost
$\bar{c}^{\mathrm{CM}} = c^{\mathrm{CM}} + c^{\mathrm{DT}} \sum_{i=0}^{t^{\mathrm{CM}}-1}
\gamma^i$. -/
def combinedCMCost (a : AssetDegradation) (γ : ℝ) : ℝ :=
  (a.cmCost : ℝ) + (a.dtCost : ℝ) * ∑ i ∈ Finset.range (a.cmDuration : ℕ), γ ^ i
lemma combinedCMCost_def (a : AssetDegradation) (γ : ℝ) :
    combinedCMCost a γ =
      (a.cmCost : ℝ) + (a.dtCost : ℝ) * ∑ i ∈ Finset.range (a.cmDuration : ℕ), γ ^ i := rfl

/-- Closed-form geometric ratio formula for `combinedPMCost` when $\gamma \ne 1$. -/
theorem combinedPMCost_eq_div (a : AssetDegradation) {γ : ℝ} (hγ : γ ≠ 1) :
    combinedPMCost a γ =
      (a.pmCost : ℝ) + (a.dtCost : ℝ) * ((γ ^ (a.pmDuration : ℕ) - 1) / (γ - 1)) := by
  rw [combinedPMCost_def, geom_sum_eq hγ]

/-- Closed-form geometric ratio formula for `combinedCMCost` when $\gamma \ne 1$. -/
theorem combinedCMCost_eq_div (a : AssetDegradation) {γ : ℝ} (hγ : γ ≠ 1) :
    combinedCMCost a γ =
      (a.cmCost : ℝ) + (a.dtCost : ℝ) * ((γ ^ (a.cmDuration : ℕ) - 1) / (γ - 1)) := by
  rw [combinedCMCost_def, geom_sum_eq hγ]

@[simp] lemma combinedPMCost_one (a : AssetDegradation) :
    combinedPMCost a 1 = (a.pmCost : ℝ) + (a.dtCost : ℝ) * (a.pmDuration : ℕ) := by
  simp [combinedPMCost_def]
@[simp] lemma combinedCMCost_one (a : AssetDegradation) :
    combinedCMCost a 1 = (a.cmCost : ℝ) + (a.dtCost : ℝ) * (a.cmDuration : ℕ) := by
  simp [combinedCMCost_def]

/-- Nonnegativity of `combinedPMCost` for $\gamma \ge 0$. -/
theorem combinedPMCost_nonneg (a : AssetDegradation) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ combinedPMCost a γ :=
  add_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hγ _))

/-- Nonnegativity of `combinedCMCost` for $\gamma \ge 0$. -/
theorem combinedCMCost_nonneg (a : AssetDegradation) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ combinedCMCost a γ :=
  add_nonneg (NNReal.coe_nonneg _)
    (mul_nonneg (NNReal.coe_nonneg _) (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hγ _))

/-- Monotonicity of `combinedPMCost` in the discount factor $\gamma \ge 0$. -/
theorem combinedPMCost_mono (a : AssetDegradation) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    combinedPMCost a γ₁ ≤ combinedPMCost a γ₂ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hγ₁ hγ i) (NNReal.coe_nonneg _))

/-- Monotonicity of `combinedCMCost` in the discount factor $\gamma \ge 0$. -/
theorem combinedCMCost_mono (a : AssetDegradation) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    combinedCMCost a γ₁ ≤ combinedCMCost a γ₂ :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hγ₁ hγ i) (NNReal.coe_nonneg _))

/-- Under `a.IsCostOrdered` and $t^{\mathrm{PM}} \le t^{\mathrm{CM}}$, `combinedPMCost a γ ≤
combinedCMCost a γ` for all $\gamma \ge 0$. -/
theorem combinedPMCost_le_combinedCMCost (a : AssetDegradation) (hord : a.IsCostOrdered)
    (hdur : (a.pmDuration : ℕ) ≤ (a.cmDuration : ℕ)) {γ : ℝ} (hγ : 0 ≤ γ) :
    combinedPMCost a γ ≤ combinedCMCost a γ := by
  have hcost : (a.pmCost : ℝ) ≤ (a.cmCost : ℝ) := by exact_mod_cast (a.isCostOrdered_iff.mp hord)
  refine add_le_add hcost (mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hdur) fun i _ _ ↦ pow_nonneg hγ i

/-- Deterministic TMH maintenance deadline $t_m = \max\{t, t_a + \tau^* + 1\}$. -/
def tmhDeadline (t tAlert tauStar : ℕ) : ℕ := max t (tAlert + tauStar + 1)
lemma tmhDeadline_def (t tAlert tauStar : ℕ) :
    tmhDeadline t tAlert tauStar = max t (tAlert + tauStar + 1) := rfl
lemma le_tmhDeadline (t tAlert tauStar : ℕ) : t ≤ tmhDeadline t tAlert tauStar := le_max_left _ _
lemma alert_add_le_tmhDeadline (t tAlert tauStar : ℕ) :
    tAlert + tauStar + 1 ≤ tmhDeadline t tAlert tauStar := le_max_right _ _

/-- `tmhDeadline` is always strictly positive (`≥ 1`). -/
theorem tmhDeadline_pos (t tAlert tauStar : ℕ) : 0 < tmhDeadline t tAlert tauStar :=
  lt_of_lt_of_le (Nat.succ_pos _) (alert_add_le_tmhDeadline t tAlert tauStar)

/-! ### Subsection 2: Deterministic TMP route schedules, feasibility, and discounted cost -/

/-- Maintenance duration ($t^{\mathrm{PM}}$ if $s < d$, else $t^{\mathrm{CM}}$) for an asset at
start time $s$ relative to deadline $d$. -/
def maintDuration (a : AssetDegradation) (d s : ℕ) : ℕ :=
  if s < d then (a.pmDuration : ℕ) else (a.cmDuration : ℕ)
lemma maintDuration_def (a : AssetDegradation) (d s : ℕ) :
    maintDuration a d s = if s < d then (a.pmDuration : ℕ) else (a.cmDuration : ℕ) := rfl
@[simp] lemma maintDuration_of_lt (a : AssetDegradation) {d s : ℕ} (h : s < d) :
    maintDuration a d s = (a.pmDuration : ℕ) := ite_eq_left h
@[simp] lemma maintDuration_of_le (a : AssetDegradation) {d s : ℕ} (h : d ≤ s) :
    maintDuration a d s = (a.cmDuration : ℕ) := ite_eq_right (not_lt.mpr h)

/-- Strict positivity of `maintDuration`. -/
theorem maintDuration_pos (a : AssetDegradation) (d s : ℕ) : 0 < maintDuration a d s := by
  unfold maintDuration; split_ifs; exacts [a.pmDuration.2, a.cmDuration.2]

/-- Monotonicity of `maintDuration` in the start time when $t^{\mathrm{PM}} \le t^{\mathrm{CM}}$. -/
theorem maintDuration_le_of_le {a : AssetDegradation}
    (hdur : (a.pmDuration : ℕ) ≤ (a.cmDuration : ℕ)) (d : ℕ) {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    maintDuration a d s₁ ≤ maintDuration a d s₂ := by
  unfold maintDuration; split_ifs with h1 h2 h2
  exacts [le_rfl, hdur, absurd (lt_of_le_of_lt hs h2) h1, le_rfl]

/-- Schedule feasibility on a $k$-asset route with initial arrival lower bound $\theta_0$ and
inter-asset travel times $\theta : \mathrm{Fin}\,(k - 1) \to \mathbb{N}$. -/
def IsFeasibleSchedule {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d s : Fin k → ℕ) : Prop :=
  (∀ hk : 0 < k, θ₀ ≤ s ⟨0, hk⟩) ∧
    ∀ (i : ℕ) (hi : i + 1 < k),
      s ⟨i, Nat.lt_of_succ_lt hi⟩ +
        (if s ⟨i, Nat.lt_of_succ_lt hi⟩ < d ⟨i, Nat.lt_of_succ_lt hi⟩ then
          ((a ⟨i, Nat.lt_of_succ_lt hi⟩).pmDuration : ℕ)
        else ((a ⟨i, Nat.lt_of_succ_lt hi⟩).cmDuration : ℕ)) +
        θ ⟨i, Nat.lt_sub_of_add_lt hi⟩ ≤ s ⟨i + 1, hi⟩
lemma isFeasibleSchedule_def {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d s : Fin k → ℕ) :
    IsFeasibleSchedule θ₀ θ a d s =
      ((∀ hk : 0 < k, θ₀ ≤ s ⟨0, hk⟩) ∧
        ∀ (i : ℕ) (hi : i + 1 < k),
          s ⟨i, Nat.lt_of_succ_lt hi⟩ +
            maintDuration (a ⟨i, Nat.lt_of_succ_lt hi⟩)
              (d ⟨i, Nat.lt_of_succ_lt hi⟩) (s ⟨i, Nat.lt_of_succ_lt hi⟩) +
            θ ⟨i, Nat.lt_sub_of_add_lt hi⟩ ≤ s ⟨i + 1, hi⟩) := rfl

/-- In any feasible schedule, later stops start strictly later than earlier stops. -/
theorem IsFeasibleSchedule.lt_of_lt {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ} (hs : IsFeasibleSchedule θ₀ θ a d s)
    {i j : Fin k} (hij : i < j) : s i < s j := by
  have hstep : ∀ (n : ℕ) (hn : n + 1 < k), s ⟨n, Nat.lt_of_succ_lt hn⟩ < s ⟨n + 1, hn⟩ := by
    intro n hn
    have hdur := maintDuration_pos (a ⟨n, Nat.lt_of_succ_lt hn⟩)
      (d ⟨n, Nat.lt_of_succ_lt hn⟩) (s ⟨n, Nat.lt_of_succ_lt hn⟩)
    have hle := hs.2 n hn
    change s ⟨n, _⟩ + maintDuration _ _ _ + _ ≤ s ⟨n + 1, hn⟩ at hle; omega
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from hij)
  induction m generalizing j with
  | zero => rw [show j = ⟨i.1 + 1, by omega⟩ from Fin.ext hm]; exact hstep i.1 (by omega)
  | succ m ih =>
    have hm1 : i.1 + m + 1 < k := by omega
    have hlt1 : s i < s ⟨i.1 + m + 1, hm1⟩ := ih (Fin.mk_lt_mk.mpr (by omega)) rfl
    rw [show j = ⟨i.1 + m + 1 + 1, by omega⟩ from Fin.ext (by omega)]
    exact lt_trans hlt1 (hstep (i.1 + m + 1) (by omega))

/-- Deadline-respecting predicate: maintenance on every asset on the route is initiated strictly
before its deterministic failure deadline (`s i < d i`). -/
def IsDeadlineRespecting {k : ℕ} (d s : Fin k → ℕ) : Prop := ∀ i : Fin k, s i < d i
lemma isDeadlineRespecting_def {k : ℕ} (d s : Fin k → ℕ) :
    IsDeadlineRespecting d s = (∀ i : Fin k, s i < d i) := rfl
@[simp, grind =] lemma isDeadlineRespecting_iff {k : ℕ} (d s : Fin k → ℕ) :
    IsDeadlineRespecting d s ↔ ∀ i : Fin k, s i < d i := Iff.rfl

/-- Discounted TMP cost for a single asset with deadline `d` and maintenance start `s`: PM cycle
cost $\gamma^s \bar{c}^{\mathrm{PM}}$ when $s < d$, or pre-maintenance failure downtime
$\sum_{u=d}^{s-1} \gamma^u c^{\mathrm{DT}}$ plus CM cycle cost $\gamma^s \bar{c}^{\mathrm{CM}}$
when $d \le s$. -/
def tmpMachineCost (a : AssetDegradation) (γ : ℝ) (d s : ℕ) : ℝ :=
  if s < d then γ ^ s * combinedPMCost a γ
  else (∑ u ∈ Finset.Ico d s, γ ^ u * (a.dtCost : ℝ)) + γ ^ s * combinedCMCost a γ
lemma tmpMachineCost_def (a : AssetDegradation) (γ : ℝ) (d s : ℕ) :
    tmpMachineCost a γ d s =
      if s < d then γ ^ s * combinedPMCost a γ
      else (∑ u ∈ Finset.Ico d s, γ ^ u * (a.dtCost : ℝ)) + γ ^ s * combinedCMCost a γ := rfl
@[simp] lemma tmpMachineCost_of_lt (a : AssetDegradation) (γ : ℝ) {d s : ℕ} (h : s < d) :
    tmpMachineCost a γ d s = γ ^ s * combinedPMCost a γ := ite_eq_left h
@[simp] lemma tmpMachineCost_of_le (a : AssetDegradation) (γ : ℝ) {d s : ℕ} (h : d ≤ s) :
    tmpMachineCost a γ d s =
      (∑ u ∈ Finset.Ico d s, γ ^ u * (a.dtCost : ℝ)) + γ ^ s * combinedCMCost a γ :=
  ite_eq_right (not_lt.mpr h)

/-- Nonnegativity of `tmpMachineCost` for $\gamma \ge 0$. -/
theorem tmpMachineCost_nonneg (a : AssetDegradation) {γ : ℝ} (hγ : 0 ≤ γ) (d s : ℕ) :
    0 ≤ tmpMachineCost a γ d s := by
  rw [tmpMachineCost_def]; split_ifs
  · exact mul_nonneg (pow_nonneg hγ s) (combinedPMCost_nonneg a hγ)
  · exact add_nonneg (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (pow_nonneg hγ _) (NNReal.coe_nonneg _))
      (mul_nonneg (pow_nonneg hγ s) (combinedCMCost_nonneg a hγ))

private lemma sum_Ico_pow_mul_eq (c γ : ℝ) (s t : ℕ) :
    γ ^ s * (c * ∑ i ∈ Finset.range t, γ ^ i) = ∑ u ∈ Finset.Ico s (s + t), γ ^ u * c := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Nat.Ico_zero_eq_range,
    show Finset.Ico s (s + t) = Finset.Ico (0 + s) (t + s) from by rw [Nat.zero_add, Nat.add_comm],
    ← Finset.sum_Ico_add (fun u ↦ γ ^ u * c) 0 t s]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring

/-- Equivalence between `tmpMachineCost` and the step-by-step discounted initiation plus
post-action downtime cost sum over $[\min(d, s), s + t_{\mathrm{maint}})$. -/
theorem tmpMachineCost_eq_step_sum (a : AssetDegradation) (γ : ℝ) (d s : ℕ) :
    tmpMachineCost a γ d s =
      γ ^ s * (if s < d then (a.pmCost : ℝ) else (a.cmCost : ℝ)) +
        ∑ u ∈ Finset.Ico (min d s)
            (s + (if s < d then (a.pmDuration : ℕ) else (a.cmDuration : ℕ))),
          γ ^ u * (a.dtCost : ℝ) := by
  rw [tmpMachineCost_def]; split_ifs with hlt
  · rw [min_eq_right hlt.le, combinedPMCost_def, mul_add,
      sum_Ico_pow_mul_eq (a.dtCost : ℝ) γ s a.pmDuration]
  · have hle : d ≤ s := not_lt.mp hlt
    rw [min_eq_left hle, combinedCMCost_def, mul_add,
      sum_Ico_pow_mul_eq (a.dtCost : ℝ) γ s a.cmDuration,
      ← Finset.sum_Ico_consecutive (fun u ↦ γ ^ u * (a.dtCost : ℝ)) hle (Nat.le_add_right s _)]
    ring

/-- Antitonicity of `tmpMachineCost` on the PM region $s < d$ for $0 \le \gamma \le 1$. -/
theorem tmpMachineCost_antitone_lt (a : AssetDegradation) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {d s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (h2 : s₂ < d) :
    tmpMachineCost a γ d s₂ ≤ tmpMachineCost a γ d s₁ := by
  rw [tmpMachineCost_of_lt a γ (lt_of_le_of_lt hs h2), tmpMachineCost_of_lt a γ h2]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hγ₀ hγ₁ hs) (combinedPMCost_nonneg a hγ₀)

lemma tmpMachineCost_sub_succ_of_lt (a : AssetDegradation) (γ : ℝ) {d s : ℕ} (hs : s + 1 < d) :
    tmpMachineCost a γ d s - tmpMachineCost a γ d (s + 1) =
      γ ^ s * (1 - γ) * combinedPMCost a γ := by
  rw [tmpMachineCost_of_lt a γ (Nat.lt_of_succ_lt hs), tmpMachineCost_of_lt a γ hs, pow_succ]; ring
lemma tmpMachineCost_succ_sub_at_deadline (a : AssetDegradation) (γ : ℝ) {d : ℕ} (hd : 0 < d) :
    tmpMachineCost a γ d d - tmpMachineCost a γ d (d - 1) =
      γ ^ (d - 1) * (γ * combinedCMCost a γ - combinedPMCost a γ) := by
  rw [tmpMachineCost_of_le a γ le_rfl,
    tmpMachineCost_of_lt a γ (Nat.sub_lt hd Nat.zero_lt_one), Finset.Ico_self,
    Finset.sum_empty, zero_add]
  conv_lhs => lhs; rw [show d = (d - 1) + 1 from (Nat.sub_add_cancel hd).symm, pow_succ']
  ring
lemma tmpMachineCost_succ_sub_of_le (a : AssetDegradation) (γ : ℝ) {d s : ℕ} (hs : d ≤ s) :
    tmpMachineCost a γ d (s + 1) - tmpMachineCost a γ d s =
      γ ^ s * ((a.dtCost : ℝ) + (γ - 1) * combinedCMCost a γ) := by
  rw [tmpMachineCost_of_le a γ (Nat.le_succ_of_le hs), tmpMachineCost_of_le a γ hs,
    Finset.sum_Ico_succ_top hs, pow_succ']
  ring

/-- Monotonicity of `tmpMachineCost` in the corrective maintenance region $d \le s$ when delaying
repair by one step increases discounted cost (`c^{\mathrm{DT}} + \gamma \bar{c}^{\mathrm{CM}} >
\bar{c}^{\mathrm{CM}}`). -/
theorem tmpMachineCost_cm_mono {a : AssetDegradation} {γ : ℝ} (hγ₀ : 0 < γ)
    (hii : (a.dtCost : ℝ) + γ * combinedCMCost a γ > combinedCMCost a γ)
    {d s₁ s₂ : ℕ} (hd : d ≤ s₁) (hs : s₁ ≤ s₂) :
    tmpMachineCost a γ d s₁ ≤ tmpMachineCost a γ d s₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep := tmpMachineCost_succ_sub_of_le a γ (Nat.le_trans hd (Nat.le_add_right s₁ m))
    have hpos : 0 < γ ^ (s₁ + m) * ((a.dtCost : ℝ) + (γ - 1) * combinedCMCost a γ) :=
      mul_pos (pow_pos hγ₀ _) (by linarith)
    rw [← add_assoc]; linarith [ih (Nat.le_add_right s₁ m)]

/-- Strict monotonicity of `tmpMachineCost` in the corrective maintenance region $d \le s$ when
delaying repair by one step increases discounted cost (`c^{\mathrm{DT}} +
\gamma \bar{c}^{\mathrm{CM}} > \bar{c}^{\mathrm{CM}}`). -/
theorem tmpMachineCost_cm_lt_of_lt {a : AssetDegradation} {γ : ℝ} (hγ₀ : 0 < γ)
    (hii : (a.dtCost : ℝ) + γ * combinedCMCost a γ > combinedCMCost a γ)
    {d s₁ s₂ : ℕ} (hd : d ≤ s₁) (hs : s₁ < s₂) :
    tmpMachineCost a γ d s₁ < tmpMachineCost a γ d s₂ := by
  have h1 := tmpMachineCost_succ_sub_of_le a γ hd
  have hpos : 0 < γ ^ s₁ * ((a.dtCost : ℝ) + (γ - 1) * combinedCMCost a γ) :=
    mul_pos (pow_pos hγ₀ _) (by linarith)
  have hle := tmpMachineCost_cm_mono hγ₀ hii (Nat.le_succ_of_le hd) (Nat.succ_le_of_lt hs)
  linarith

/-- Total discounted TMP schedule cost across all $k$ assets in a route. -/
def tmpScheduleCost {k : ℕ} (a : Fin k → AssetDegradation) (γ : ℝ) (d s : Fin k → ℕ) : ℝ :=
  ∑ i : Fin k, tmpMachineCost (a i) γ (d i) (s i)
lemma tmpScheduleCost_def {k : ℕ} (a : Fin k → AssetDegradation) (γ : ℝ) (d s : Fin k → ℕ) :
    tmpScheduleCost a γ d s = ∑ i : Fin k, tmpMachineCost (a i) γ (d i) (s i) := rfl

/-- Nonnegativity of `tmpScheduleCost` for $\gamma \ge 0$. -/
theorem tmpScheduleCost_nonneg {k : ℕ} (a : Fin k → AssetDegradation) {γ : ℝ} (hγ : 0 ≤ γ)
    (d s : Fin k → ℕ) : 0 ≤ tmpScheduleCost a γ d s :=
  Finset.sum_nonneg fun i _ ↦ tmpMachineCost_nonneg (a i) hγ (d i) (s i)

/-! ### Subsection 3: Tight initial schedule -/

/-- Recursive natural-number generator for the tight back-to-back initial route schedule. -/
def tmhInitialStartNat (k : ℕ) (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) : ℕ → ℕ
  | 0 => θ₀
  | i + 1 =>
    if hi : i + 1 < k then
      let si := tmhInitialStartNat k θ₀ θ a d i
      si + maintDuration (a ⟨i, Nat.lt_of_succ_lt hi⟩) (d ⟨i, Nat.lt_of_succ_lt hi⟩) si +
        θ ⟨i, Nat.lt_sub_of_add_lt hi⟩
    else 0

/-- Tight initial maintenance start times scheduling travel and maintenance back-to-back without
intermediate slack. -/
def tmhInitialStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) : ℕ :=
  tmhInitialStartNat k θ₀ θ a d i.1

lemma tmhInitialStarts_def {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhInitialStarts θ₀ θ a d i = tmhInitialStartNat k θ₀ θ a d i.1 := rfl

@[simp] lemma tmhInitialStarts_zero {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (hk : 0 < k) :
    tmhInitialStarts θ₀ θ a d ⟨0, hk⟩ = θ₀ := rfl

lemma tmhInitialStarts_succ {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) {i : ℕ} (hi : i + 1 < k) :
    tmhInitialStarts θ₀ θ a d ⟨i + 1, hi⟩ =
      let si := tmhInitialStarts θ₀ θ a d ⟨i, Nat.lt_of_succ_lt hi⟩
      si +
        (if si < d ⟨i, Nat.lt_of_succ_lt hi⟩ then ((a ⟨i, Nat.lt_of_succ_lt hi⟩).pmDuration : ℕ)
        else ((a ⟨i, Nat.lt_of_succ_lt hi⟩).cmDuration : ℕ)) +
        θ ⟨i, Nat.lt_sub_of_add_lt hi⟩ := by
  rw [tmhInitialStarts_def, tmhInitialStartNat, dite_eq_left hi]; rfl

/-- Full $(2k + 1)$-entry tight schedule event array: entry `0` is the current time `t₀`, `2i + 1`
is the maintenance start on asset `i`, and `2i + 2` is the maintenance completion time on asset
`i`. -/
def tmhInitialArray {k : ℕ} (t₀ travel₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (j : Fin (2 * k + 1)) : ℕ :=
  if j.1 = 0 then t₀
  else
    let i := (j.1 - 1) / 2
    if hi : i < k then
      let si := tmhInitialStarts (t₀ + travel₀) θ a d ⟨i, hi⟩
      if (j.1 - 1) % 2 = 0 then si
      else si + maintDuration (a ⟨i, hi⟩) (d ⟨i, hi⟩) si
    else 0

@[simp] lemma tmhInitialArray_zero {k : ℕ} (t₀ travel₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) :
    tmhInitialArray t₀ travel₀ θ a d 0 = t₀ := rfl

lemma tmhInitialArray_start {k : ℕ} (t₀ travel₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhInitialArray t₀ travel₀ θ a d ⟨2 * i.1 + 1, by omega⟩ =
      tmhInitialStarts (t₀ + travel₀) θ a d i := by
  have hnz : (⟨2 * i.1 + 1, by omega⟩ : Fin (2 * k + 1)).1 ≠ 0 := by simp
  have hdiv : (2 * i.1 + 1 - 1) / 2 = i.1 := by omega
  have hmod : (2 * i.1 + 1 - 1) % 2 = 0 := by omega
  rw [tmhInitialArray, ite_eq_right hnz]; dsimp only
  rw [hdiv, dite_eq_left i.2, ite_eq_left hmod]

lemma tmhInitialArray_end {k : ℕ} (t₀ travel₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhInitialArray t₀ travel₀ θ a d ⟨2 * i.1 + 2, by omega⟩ =
      tmhInitialStarts (t₀ + travel₀) θ a d i +
        (if tmhInitialStarts (t₀ + travel₀) θ a d i < d i then ((a i).pmDuration : ℕ)
        else ((a i).cmDuration : ℕ)) := by
  have hnz : (⟨2 * i.1 + 2, by omega⟩ : Fin (2 * k + 1)).1 ≠ 0 := by simp
  have hdiv : (2 * i.1 + 2 - 1) / 2 = i.1 := by omega
  have hmod : (2 * i.1 + 2 - 1) % 2 ≠ 0 := by omega
  rw [tmhInitialArray, ite_eq_right hnz]; dsimp only
  rw [hdiv, dite_eq_left i.2, ite_eq_right hmod, maintDuration]

/-- The tight initial schedule `tmhInitialStarts` is always feasible. -/
theorem isFeasibleSchedule_tmhInitialStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) :
    IsFeasibleSchedule θ₀ θ a d (tmhInitialStarts θ₀ θ a d) :=
  ⟨fun hk ↦ by rw [tmhInitialStarts_zero], fun i hi ↦ by rw [tmhInitialStarts_succ θ₀ θ a d hi]⟩

/-- Whenever $t_m^{\mathrm{PM}} \le t_m^{\mathrm{CM}}$ for all assets, `tmhInitialStarts` is
coordinatewise at most every feasible schedule. -/
theorem tmhInitialStarts_le_of_feasible {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ}
    (hdur : ∀ i : Fin k, (a i).pmDuration ≤ (a i).cmDuration)
    (hs : IsFeasibleSchedule θ₀ θ a d s) (i : Fin k) :
    tmhInitialStarts θ₀ θ a d i ≤ s i := by
  obtain ⟨idx, hi⟩ := i
  induction idx with
  | zero => rw [tmhInitialStarts_zero]; exact hs.1 hi
  | succ idx ih =>
    have hidx : idx < k := Nat.lt_of_succ_lt hi
    have hle := ih hidx
    have hdur_le := maintDuration_le_of_le (hdur ⟨idx, hidx⟩) (d ⟨idx, hidx⟩) hle
    rw [tmhInitialStarts_succ θ₀ θ a d hi]; dsimp only
    have hfeas := hs.2 idx hi
    change s ⟨idx, hidx⟩ + maintDuration _ _ _ + θ ⟨idx, Nat.lt_sub_of_add_lt hi⟩ ≤ s ⟨idx + 1, hi⟩
      at hfeas
    change tmhInitialStarts θ₀ θ a d ⟨idx, hidx⟩ + maintDuration _ _ _ +
        θ ⟨idx, Nat.lt_sub_of_add_lt hi⟩ ≤ s ⟨idx + 1, hi⟩
    omega

/-- Without `pmDuration ≤ cmDuration`, `tmhInitialStarts` is coordinatewise at most every
feasible schedule whenever both schedules respect all deadlines. -/
theorem tmhInitialStarts_le_of_deadlineRespecting {k : ℕ} {θ₀ : ℕ} {θ : Fin (k - 1) → ℕ}
    {a : Fin k → AssetDegradation} {d s : Fin k → ℕ}
    (hinit : IsDeadlineRespecting d (tmhInitialStarts θ₀ θ a d))
    (hs : IsFeasibleSchedule θ₀ θ a d s) (hsd : IsDeadlineRespecting d s) (i : Fin k) :
    tmhInitialStarts θ₀ θ a d i ≤ s i := by
  obtain ⟨idx, hi⟩ := i
  induction idx with
  | zero => rw [tmhInitialStarts_zero]; exact hs.1 hi
  | succ idx ih =>
    have hidx : idx < k := Nat.lt_of_succ_lt hi
    have hle := ih hidx
    have hfeas := hs.2 idx hi
    rw [ite_eq_left (hsd ⟨idx, hidx⟩)] at hfeas
    rw [tmhInitialStarts_succ θ₀ θ a d hi]; dsimp only
    rw [ite_eq_left (hinit ⟨idx, hidx⟩)]
    omega

/-! ### Subsection 4: Backward slack optimization -/

/-- Backward suffix minimum of `f` over `r` steps ending at `k - 1`. -/
def suffixMin {α : Type*} [Min α] (f : ℕ → α) (k : ℕ) : ℕ → α
  | 0 => f (k - 1)
  | r + 1 => min (f (k - 1 - (r + 1))) (suffixMin f k r)

/-- Signed suffix-minimum increment $\delta_i = \min_{j \ge i} (s_j - d_j)$ in `ℤ` from the
unadjusted difference `s j - d j`. -/
def tmhLiteralDelta {k : ℕ} (s d : Fin k → ℕ) (i : Fin k) : ℤ :=
  suffixMin (fun j ↦ if hj : j < k then (s ⟨j, hj⟩ : ℤ) - (d ⟨j, hj⟩ : ℤ) else 0) k
    (k - 1 - i.1)

lemma tmhLiteralDelta_last {k : ℕ} (s d : Fin k → ℕ) (hk : 0 < k) :
    tmhLiteralDelta s d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
      (s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℤ) -
        (d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ : ℤ) := by
  have hsub : k - 1 - (k - 1) = 0 := Nat.sub_self _
  have hlt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  rw [tmhLiteralDelta]; dsimp only; rw [hsub, suffixMin, dite_eq_left hlt]

lemma tmhLiteralDelta_succ {k : ℕ} (s d : Fin k → ℕ) {i : ℕ} (hi : i + 1 < k) :
    tmhLiteralDelta s d ⟨i, Nat.lt_of_succ_lt hi⟩ =
      min ((s ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ) - (d ⟨i, Nat.lt_of_succ_lt hi⟩ : ℤ))
        (tmhLiteralDelta s d ⟨i + 1, hi⟩) := by
  have hr : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
  have heq : k - 1 - ((k - 1 - (i + 1)) + 1) = i := by omega
  rw [tmhLiteralDelta]; dsimp only
  rw [hr, suffixMin, heq, dite_eq_left (Nat.lt_of_succ_lt hi)]; rfl
lemma tmhLiteralDelta_mono {k : ℕ} (s d : Fin k → ℕ) {i j : Fin k} (hij : i ≤ j) :
    tmhLiteralDelta s d i ≤ tmhLiteralDelta s d j := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show i.1 ≤ j.1 from hij)
  induction m generalizing j with
  | zero => exact (Fin.ext hm ▸ le_rfl)
  | succ m ih =>
    have hm1 : i.1 + m < k := by omega
    have hj_lt : i.1 + m + 1 < k := by omega
    have hstep : tmhLiteralDelta s d ⟨i.1 + m, hm1⟩ ≤ tmhLiteralDelta s d ⟨i.1 + m + 1, hj_lt⟩ := by
      rw [tmhLiteralDelta_succ s d hj_lt]; exact min_le_right _ _
    rw [show j = ⟨i.1 + m + 1, hj_lt⟩ from Fin.ext (by omega)]
    exact le_trans (ih (Fin.mk_le_mk.mpr (by omega)) rfl) hstep

/-- Start-time transformation adding the positive part of the signed suffix minimum
`tmhLiteralDelta s d` (`s i + max 0 (min_{j ≥ i} (s j - d j))`). -/
def tmhLiteralOptimize {k : ℕ} (s d : Fin k → ℕ) (i : Fin k) : ℕ :=
  s i + (tmhLiteralDelta s d i).toNat
lemma tmhLiteralOptimize_def {k : ℕ} (s d : Fin k → ℕ) (i : Fin k) :
    tmhLiteralOptimize s d i = s i + (tmhLiteralDelta s d i).toNat := rfl
lemma self_le_tmhLiteralOptimize {k : ℕ} (s d : Fin k → ℕ) (i : Fin k) :
    s i ≤ tmhLiteralOptimize s d i := Nat.le_add_right _ _

/-- `tmhLiteralOptimize` leaves any schedule unchanged whenever the final asset starts strictly
before its deadline (`s (k - 1) < d (k - 1)`). -/
theorem tmhLiteralOptimize_eq_self_of_lt {k : ℕ} (hk : 0 < k) {s d : Fin k → ℕ}
    (hlt : s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    tmhLiteralOptimize s d = s := by
  funext i
  have hle := tmhLiteralDelta_mono s d (show i ≤ ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ by
    simp [Fin.le_def]; omega)
  rw [tmhLiteralDelta_last s d hk] at hle
  rw [tmhLiteralOptimize_def, Int.toNat_of_nonpos (by omega), add_zero]

/-- `tmhLiteralOptimize` strictly delays the final repair whenever `d (k - 1) < s (k - 1)`. -/
theorem tmhLiteralOptimize_last_gt_of_lt {k : ℕ} (hk : 0 < k) {s d : Fin k → ℕ}
    (hlt : d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ < s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩) :
    s ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ <
      tmhLiteralOptimize s d ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  rw [tmhLiteralOptimize_def, tmhLiteralDelta_last s d hk]; omega

/-- Maximum safe PM slack $(d_i - 1) - s_{\mathrm{init}, i}$ available at asset $i$ (clamped to $0$
when $s_{\mathrm{init}, i} \ge d_i$). -/
def tmhSlackCap {k : ℕ} (d sInit : Fin k → ℕ) (i : Fin k) : ℕ :=
  if sInit i < d i then d i - 1 - sInit i else 0
lemma tmhSlackCap_def {k : ℕ} (d sInit : Fin k → ℕ) (i : Fin k) :
    tmhSlackCap d sInit i = if sInit i < d i then d i - 1 - sInit i else 0 := rfl

/-- Backward-pass preventive slack $\delta_i = \min_{j \ge i} \mathrm{tmhSlackCap}(j)$ equal to the
suffix minimum of $(d_j - 1) - s_{\mathrm{init}, j}$ clamped at $0$. -/
def tmhDelay {k : ℕ} (d sInit : Fin k → ℕ) (i : Fin k) : ℕ :=
  suffixMin (fun j ↦ if hj : j < k then tmhSlackCap d sInit ⟨j, hj⟩ else 0) k (k - 1 - i.1)
lemma tmhDelay_last {k : ℕ} (d sInit : Fin k → ℕ) (hk : 0 < k) :
    tmhDelay d sInit ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ =
      tmhSlackCap d sInit ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := by
  have hsub : k - 1 - (k - 1) = 0 := Nat.sub_self _
  have hlt : k - 1 < k := Nat.sub_lt hk Nat.zero_lt_one
  rw [tmhDelay]; dsimp only; rw [hsub, suffixMin, dite_eq_left hlt]
lemma tmhDelay_succ {k : ℕ} (d sInit : Fin k → ℕ) {i : ℕ} (hi : i + 1 < k) :
    tmhDelay d sInit ⟨i, Nat.lt_of_succ_lt hi⟩ =
      min (tmhSlackCap d sInit ⟨i, Nat.lt_of_succ_lt hi⟩) (tmhDelay d sInit ⟨i + 1, hi⟩) := by
  have hr : k - 1 - i = (k - 1 - (i + 1)) + 1 := by omega
  have heq : k - 1 - ((k - 1 - (i + 1)) + 1) = i := by omega
  rw [tmhDelay]; dsimp only
  rw [hr, suffixMin, heq, dite_eq_left (Nat.lt_of_succ_lt hi)]; rfl
lemma tmhDelay_le_slackCap {k : ℕ} (d sInit : Fin k → ℕ) (i : Fin k) :
    tmhDelay d sInit i ≤ tmhSlackCap d sInit i := by
  have hi_lt := i.2; have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
  by_cases hi : i.1 + 1 < k
  · rw [show i = ⟨i.1, Nat.lt_of_succ_lt hi⟩ from rfl, tmhDelay_succ d sInit hi]
    exact min_le_left _ _
  · rw [show i = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from Fin.ext (by simp; omega),
      tmhDelay_last d sInit hk]
lemma tmhDelay_step_le {k : ℕ} (d sInit : Fin k → ℕ) {i : ℕ} (hi : i + 1 < k) :
    tmhDelay d sInit ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ tmhDelay d sInit ⟨i + 1, hi⟩ := by
  rw [tmhDelay_succ d sInit hi]; exact min_le_right _ _

/-- Every backward suffix slack `tmhDelay d sInit i` is attained at some bottleneck index
$j \ge i$. -/
theorem exists_slackCap_eq_tmhDelay {k : ℕ} (d sInit : Fin k → ℕ) (i : Fin k) :
    ∃ j : Fin k, i ≤ j ∧ tmhDelay d sInit i = tmhSlackCap d sInit j := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hrec : ∀ (r : ℕ) (x : Fin k), k - 1 - x.1 = r →
      ∃ j : Fin k, x ≤ j ∧ tmhDelay d sInit x = tmhSlackCap d sInit j := by
    intro r; induction r with
    | zero =>
      intro x hx; have hx_lt := x.2
      have hlast : x = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ := Fin.ext (by simp; omega)
      exact ⟨x, le_rfl, by rw [hlast, tmhDelay_last d sInit hk]⟩
    | succ r ih =>
      intro x hx; have hx_lt := x.2; have hx1 : x.1 + 1 < k := by omega
      have hstep := tmhDelay_succ d sInit hx1
      rw [show (⟨x.1, Nat.lt_of_succ_lt hx1⟩ : Fin k) = x from rfl] at hstep
      rcases min_cases (tmhSlackCap d sInit x) (tmhDelay d sInit ⟨x.1 + 1, hx1⟩) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · exact ⟨x, le_rfl, by rw [hstep, hmin]⟩
      · obtain ⟨j, hjle, hjeq⟩ := ih ⟨x.1 + 1, hx1⟩ (by simp; omega)
        exact ⟨j, le_trans (Fin.mk_le_mk.mpr (by omega)) hjle, by rw [hstep, hmin, hjeq]⟩
  exact hrec (k - 1 - i.1) i rfl

lemma le_tmhDelay_of_mono_le {k : ℕ} {d sInit δ : Fin k → ℕ}
    (hcap : ∀ i, δ i ≤ tmhSlackCap d sInit i)
    (hmono : ∀ (i : ℕ) (hi : i + 1 < k), δ ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ δ ⟨i + 1, hi⟩)
    (i : Fin k) : δ i ≤ tmhDelay d sInit i := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hrec : ∀ (r : ℕ) (j : Fin k), k - 1 - j.1 = r → δ j ≤ tmhDelay d sInit j := by
    intro r; induction r with
    | zero =>
      intro j hj; have hj_lt := j.2
      rw [show j = ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ from Fin.ext (by simp; omega),
        tmhDelay_last d sInit hk]; exact hcap _
    | succ r ih =>
      intro j hj; have hj_lt := j.2; have hj1 : j.1 + 1 < k := by omega
      rw [show j = ⟨j.1, Nat.lt_of_succ_lt hj1⟩ from rfl, tmhDelay_succ d sInit hj1]
      exact le_min (hcap _) (le_trans (hmono j.1 hj1) (ih ⟨j.1 + 1, hj1⟩ (by simp; omega)))
  exact hrec (k - 1 - i.1) i rfl

/-- Backward-slack-optimized schedule adding the nondecreasing preventive slack `tmhDelay` to
`tmhInitialStarts`. -/
def tmhOptimizeStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) : ℕ :=
  let sInit := tmhInitialStarts θ₀ θ a d
  sInit i + tmhDelay d sInit i
lemma tmhOptimizeStarts_def {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhOptimizeStarts θ₀ θ a d i =
      tmhInitialStarts θ₀ θ a d i + tmhDelay d (tmhInitialStarts θ₀ θ a d) i := rfl
lemma tmhInitialStarts_le_tmhOptimizeStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhInitialStarts θ₀ θ a d i ≤ tmhOptimizeStarts θ₀ θ a d i := Nat.le_add_right _ _

/-- `tmhOptimizeStarts` preserves strict deadline satisfaction coordinatewise: `s_opt i < d i`
if and only if `s_init i < d i`. -/
@[simp, grind =] theorem tmhOptimizeStarts_lt_iff {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) (i : Fin k) :
    tmhOptimizeStarts θ₀ θ a d i < d i ↔ tmhInitialStarts θ₀ θ a d i < d i := by
  let sInit := tmhInitialStarts θ₀ θ a d
  have hle := tmhDelay_le_slackCap d sInit i
  refine ⟨lt_of_le_of_lt (tmhInitialStarts_le_tmhOptimizeStarts θ₀ θ a d i), fun hinit ↦ ?_⟩
  dsimp only [sInit] at hle; rw [tmhOptimizeStarts_def]
  rw [tmhSlackCap_def, ite_eq_left hinit] at hle; omega

/-- The backward-slack-optimized schedule `tmhOptimizeStarts` is always feasible. -/
theorem isFeasibleSchedule_tmhOptimizeStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ) :
    IsFeasibleSchedule θ₀ θ a d (tmhOptimizeStarts θ₀ θ a d) := by
  have hinit := isFeasibleSchedule_tmhInitialStarts θ₀ θ a d
  refine ⟨fun hk ↦ le_trans (hinit.1 hk) (tmhInitialStarts_le_tmhOptimizeStarts _ _ _ _ _),
    fun i hi ↦ ?_⟩
  have hstep := hinit.2 i hi
  have hmono := tmhDelay_step_le d (tmhInitialStarts θ₀ θ a d) hi
  rw [if_congr (tmhOptimizeStarts_lt_iff θ₀ θ a d ⟨i, Nat.lt_of_succ_lt hi⟩) rfl rfl,
    tmhOptimizeStarts_def, tmhOptimizeStarts_def]
  omega

/-- Whenever `tmhInitialStarts` meets all deadlines, `tmhOptimizeStarts` also meets all
deadlines. -/
theorem isDeadlineRespecting_tmhOptimizeStarts {k : ℕ} (θ₀ : ℕ) (θ : Fin (k - 1) → ℕ)
    (a : Fin k → AssetDegradation) (d : Fin k → ℕ)
    (hinit : IsDeadlineRespecting d (tmhInitialStarts θ₀ θ a d)) :
    IsDeadlineRespecting d (tmhOptimizeStarts θ₀ θ a d) := fun i ↦
  (tmhOptimizeStarts_lt_iff θ₀ θ a d i).mpr (hinit i)

end Papers.arxiv_2105_15119
end
