module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Hao Wang, Jianwei Huang,
   Xiaojun Lin, "Time-of-use Pricing for Energy Storage Investment", arXiv:2112.06358 (v3),
   https://arxiv.org/abs/2112.06358. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Max

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Stage-II Storage Investment Characterization

Formalization under standard Lean axioms of the sorted-outcome discrete Stage-II storage capacity
characterization from Section V-A2, Equation (11), and Appendix A of Dongwei Zhao, Hao Wang,
Jianwei Huang, and Xiaojun Lin, *"Time-of-use Pricing for Energy Storage Investment"*
(`arXiv:2112.06358v3`):

1. **Discrete Stage-II reduced objective and tail probabilities**:
   `discreteStage2ReducedCost`, `tailProb`, `discreteThreshold`, and `discreteThresholdFinset`,
   with positivity, strict antitonicity of upper tail probabilities, strict monotonicity of
   threshold prices, and the cardinality bound `(discreteThresholdFinset θ ρ).card ≤ M + 1`.
2. **Discrete Stage-II optimality characterization**:
   - Zero capacity optimality when `pDelta < θ` (`isMinOn_discreteStage2_of_lt`, with strict
     suboptimality of every `c > 0`).
   - Exhaustive regime dichotomy when `θ ≤ pDelta` (`exists_discrete_regime_of_le`): either
     `pDelta` lies strictly between consecutive tail-weighted thresholds or equals a threshold
     `discreteThreshold θ ρ m`.
   - Unique optimality of `d m` in the strict interior regime
     (`isMinOn_discreteStage2_of_strict_between`, `eq_of_isMinOn_discreteStage2_of_strict_between`).
   - Full interval optimality `[d_{m-1}, d_m]` (with `d_{-1} := 0`) at each threshold price
     (`isMinOn_discreteStage2_of_eq_threshold`, `isMinOn_discreteStage2_iff_of_eq_threshold`),
     together with nondegeneracy under strictly increasing positive demand outcomes.
3. **Canonical Stage-II capacity response and piecewise constancy**:
   `optCapTable`, proven optimal on `Set.Ici 0` for all price spreads
   (`isMinOn_discreteStage2_optCapTable`) and constant on each half-open threshold interval
   (`optCapTable_eq_zero_of_le`, `optCapTable_eq_of_Ioc`, `optCapTable_eq_last_of_gt`).

## Main declarations

* `discreteStage2ReducedCost`, `tailProb`, `tailProb_zero`, `tailProb_self`, `tailProb_pos`,
  `tailProb_strictAnti`, `discreteThreshold`, `discreteThreshold_zero`,
  `discreteThreshold_strictMono`, `discreteThresholdFinset`, `card_discreteThresholdFinset_le`,
  `card_discreteThresholdFinset_eq`: discrete objective and threshold price set.
* `isMinOn_discreteStage2_of_lt`, `lt_discreteStage2_of_lt_of_pos`,
  `eq_zero_of_isMinOn_discreteStage2_of_lt`, `exists_discrete_regime_of_le`,
  `isMinOn_discreteStage2_of_strict_between`, `eq_of_isMinOn_discreteStage2_of_strict_between`,
  `isMinOn_discreteStage2_iff_of_strict_between`, `isMinOn_discreteStage2_of_eq_threshold`,
  `isMinOn_discreteStage2_iff_of_eq_threshold`,
  `threshold_interval_nondegenerate_of_strictMono`: Proposition 2 optimality characterization.
* `optCapTable`, `optCapTable_nonneg`, `optCapTable_eq_zero_of_le`, `optCapTable_eq_of_Ioc`,
  `optCapTable_eq_last_of_gt`, `optCapTable_const_on_Ioc`, `optCapTable_const_on_Ioi`,
  `isMinOn_discreteStage2_optCapTable`: canonical Stage-II capacity table and step-wise constancy.

## Source correspondence

* Section V-A2, Proposition 2 and Eq. (11), and Appendix A in `Appendix.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_06358

/-! ### 1. Discrete Stage-II reduced objective, tail probabilities, and thresholds -/

section DiscreteObjectiveAndThresholds

/-- Reduced Stage-II expected cost objective `c ↦ θ * c - pDelta * ∑ m, ρ m * min c (d m)`
for unit daily storage cost `θ`, peak/off-peak price difference `pDelta`, sorted peak demand
outcomes `d : Fin M → ℝ`, and outcome probabilities `ρ : Fin M → ℝ`. -/
noncomputable def discreteStage2ReducedCost {M : ℕ} (θ pDelta : ℝ)
    (d ρ : Fin M → ℝ) (c : ℝ) : ℝ :=
  θ * c - pDelta * ∑ m : Fin M, ρ m * min c (d m)

lemma discreteStage2ReducedCost_def {M : ℕ} (θ pDelta : ℝ) (d ρ : Fin M → ℝ) (c : ℝ) :
    discreteStage2ReducedCost θ pDelta d ρ c =
      θ * c - pDelta * ∑ m : Fin M, ρ m * min c (d m) := by rfl

@[simp, grind =] lemma discreteStage2ReducedCost_apply {M : ℕ} (θ pDelta : ℝ)
    (d ρ : Fin M → ℝ) (c : ℝ) :
    discreteStage2ReducedCost θ pDelta d ρ c =
      θ * c - pDelta * ∑ m : Fin M, ρ m * min c (d m) := by rfl

/-- Upper tail probability `∑ j : Fin M, if m ≤ j.val then ρ j else 0` starting from
0-based index `m : ℕ`. -/
def tailProb {M : ℕ} (ρ : Fin M → ℝ) (m : ℕ) : ℝ :=
  ∑ j : Fin M, if m ≤ j.val then ρ j else 0

lemma tailProb_def {M : ℕ} (ρ : Fin M → ℝ) (m : ℕ) :
    tailProb ρ m = ∑ j : Fin M, if m ≤ j.val then ρ j else 0 := by rfl

@[simp, grind =] lemma tailProb_apply {M : ℕ} (ρ : Fin M → ℝ) (m : ℕ) :
    tailProb ρ m = ∑ j : Fin M, if m ≤ j.val then ρ j else 0 := by rfl

/-- At index `0`, `tailProb ρ 0` equals the total mass `∑ m : Fin M, ρ m`. -/
theorem tailProb_zero_eq_sum {M : ℕ} (ρ : Fin M → ℝ) :
    tailProb ρ 0 = ∑ m : Fin M, ρ m := by
  simp [tailProb_apply]

/-- For normalized probability weights `∑ m, ρ m = 1`, `tailProb ρ 0 = 1`. -/
theorem tailProb_zero {M : ℕ} {ρ : Fin M → ℝ} (hSum : ∑ m : Fin M, ρ m = 1) :
    tailProb ρ 0 = 1 := by
  rw [tailProb_zero_eq_sum, hSum]

/-- For any index `m ≥ M`, the upper tail probability `tailProb ρ m` vanishes. -/
theorem tailProb_of_le {M : ℕ} (ρ : Fin M → ℝ) {m : ℕ} (hm : M ≤ m) :
    tailProb ρ m = 0 := by
  rw [tailProb_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hNot : ¬ m ≤ j.val := not_le_of_gt (lt_of_lt_of_le j.isLt hm)
  simp [hNot]

/-- At `m = M`, the upper tail probability `tailProb ρ M` vanishes. -/
theorem tailProb_self {M : ℕ} (ρ : Fin M → ℝ) : tailProb ρ M = 0 :=
  tailProb_of_le ρ le_rfl

/-- One-step tail recurrence `tailProb ρ m.val = ρ m + tailProb ρ (m.val + 1)` for `m : Fin M`. -/
theorem tailProb_eq_add_succ {M : ℕ} (ρ : Fin M → ℝ) (m : Fin M) :
    tailProb ρ m.val = ρ m + tailProb ρ (m.val + 1) := by
  rw [tailProb_apply, tailProb_apply,
    ← Finset.add_sum_erase Finset.univ (fun j : Fin M ↦ if m.val ≤ j.val then ρ j else 0)
      (Finset.mem_univ m),
    ← Finset.add_sum_erase Finset.univ (fun j : Fin M ↦ if m.val + 1 ≤ j.val then ρ j else 0)
      (Finset.mem_univ m)]
  have hm1 : (if m.val ≤ m.val then ρ m else 0) = ρ m := by simp
  have hm2 : (if m.val + 1 ≤ m.val then ρ m else 0) = 0 := by simp
  rw [hm1, hm2, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hNeVal : j.val ≠ m.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
  by_cases hle : m.val + 1 ≤ j.val
  · have h1 : m.val ≤ j.val := Nat.le_of_succ_le hle
    simp [h1, hle]
  · have h1 : ¬ m.val ≤ j.val := fun h ↦ hle (Nat.succ_le_of_lt (lt_of_le_of_ne h hNeVal.symm))
    simp [h1, hle]

/-- Upper tail probabilities are nonnegative whenever all weights `ρ j` are nonnegative. -/
theorem tailProb_nonneg {M : ℕ} {ρ : Fin M → ℝ} (hNonneg : ∀ m, 0 ≤ ρ m) (m : ℕ) :
    0 ≤ tailProb ρ m := by
  rw [tailProb_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs
  · exact hNonneg j
  · exact le_rfl

/-- Upper tail probabilities `tailProb ρ m.val` are strictly positive for all `m : Fin M` when
every weight `ρ j` is strictly positive. -/
theorem tailProb_pos {M : ℕ} {ρ : Fin M → ℝ} (hPos : ∀ m, 0 < ρ m) (m : Fin M) :
    0 < tailProb ρ m.val := by
  rw [tailProb_eq_add_succ]
  exact add_pos_of_pos_of_nonneg (hPos m)
    (tailProb_nonneg (fun j ↦ (hPos j).le) (m.val + 1))

/-- Upper tail probabilities `tailProb ρ` are strictly antitone on `{0, ..., M}` when all
weights `ρ j` are strictly positive. -/
theorem tailProb_strictAntiOn {M : ℕ} {ρ : Fin M → ℝ} (hPos : ∀ m, 0 < ρ m) :
    StrictAntiOn (tailProb ρ) (Set.Iic M) := by
  intro a _ b hb hab
  have hSucc : a + 1 ≤ b := Nat.succ_le_of_lt hab
  induction b, hSucc using Nat.le_induction with
  | base =>
    have haLt : a < M := Nat.lt_of_succ_le hb
    rw [tailProb_eq_add_succ ρ ⟨a, haLt⟩]
    linarith [hPos ⟨a, haLt⟩]
  | succ k hk ih =>
    have hkLe : k ≤ M := Nat.le_of_succ_le hb
    have hkLt : k < M := Nat.lt_of_succ_le hb
    have hStep : tailProb ρ (k + 1) < tailProb ρ k := by
      rw [tailProb_eq_add_succ ρ ⟨k, hkLt⟩]
      linarith [hPos ⟨k, hkLt⟩]
    exact hStep.trans (ih hkLe (Nat.lt_of_succ_le hk))

/-- Upper tail probabilities `m ↦ tailProb ρ m.val` are strictly antitone on `Fin M` when all
weights `ρ j` are strictly positive. -/
theorem tailProb_strictAnti {M : ℕ} {ρ : Fin M → ℝ} (hPos : ∀ m, 0 < ρ m) :
    StrictAnti (fun m : Fin M ↦ tailProb ρ m.val) :=
  fun a b hab ↦ tailProb_strictAntiOn hPos a.isLt.le b.isLt.le hab

/-- Threshold price spread `θ / tailProb ρ m.val` at which investment becomes profitable up to
outcome `m : Fin M`. -/
noncomputable def discreteThreshold {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) (m : Fin M) : ℝ :=
  θ / tailProb ρ m.val

lemma discreteThreshold_def {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) (m : Fin M) :
    discreteThreshold θ ρ m = θ / tailProb ρ m.val := by rfl

@[simp, grind =] lemma discreteThreshold_apply {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ)
    (m : Fin M) :
    discreteThreshold θ ρ m = θ / tailProb ρ m.val := by rfl

/-- When `∑ m, ρ m = 1`, the first threshold price `discreteThreshold θ ρ ⟨0, hM⟩` equals `θ`. -/
theorem discreteThreshold_zero {M : ℕ} (hM : 0 < M) (θ : ℝ) {ρ : Fin M → ℝ}
    (hSum : ∑ m : Fin M, ρ m = 1) :
    discreteThreshold θ ρ ⟨0, hM⟩ = θ := by
  rw [discreteThreshold_apply, tailProb_zero hSum, div_one]

/-- Every threshold price `discreteThreshold θ ρ m` is strictly positive when `0 < θ` and all
outcome weights `ρ j` are strictly positive. -/
theorem discreteThreshold_pos {M : ℕ} {θ : ℝ} (hθ : 0 < θ) {ρ : Fin M → ℝ}
    (hPos : ∀ m, 0 < ρ m) (m : Fin M) :
    0 < discreteThreshold θ ρ m :=
  div_pos hθ (tailProb_pos hPos m)

/-- Threshold prices `discreteThreshold θ ρ : Fin M → ℝ` are strictly increasing in `m` when
`0 < θ` and all outcome weights `ρ j` are strictly positive. -/
theorem discreteThreshold_strictMono {M : ℕ} {θ : ℝ} (hθ : 0 < θ) {ρ : Fin M → ℝ}
    (hPos : ∀ m, 0 < ρ m) :
    StrictMono (discreteThreshold θ ρ) := by
  intro a b hab
  rw [discreteThreshold_apply, discreteThreshold_apply]
  exact div_lt_div_of_pos_left hθ (tailProb_pos hPos b) (tailProb_strictAnti hPos hab)

/-- Finite set of threshold price spreads `{0} ∪ {discreteThreshold θ ρ m | m : Fin M}`. -/
noncomputable def discreteThresholdFinset {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) : Finset ℝ :=
  insert 0 (Finset.univ.image (discreteThreshold θ ρ))

lemma discreteThresholdFinset_def {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) :
    discreteThresholdFinset θ ρ = insert 0 (Finset.univ.image (discreteThreshold θ ρ)) := by rfl

@[simp, grind =] lemma discreteThresholdFinset_apply {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) :
    discreteThresholdFinset θ ρ = insert 0 (Finset.univ.image (discreteThreshold θ ρ)) := by rfl

/-- The threshold price finset `discreteThresholdFinset θ ρ` has cardinality at most `M + 1`. -/
theorem card_discreteThresholdFinset_le {M : ℕ} (θ : ℝ) (ρ : Fin M → ℝ) :
    (discreteThresholdFinset θ ρ).card ≤ M + 1 := by
  rw [discreteThresholdFinset_apply]
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact Finset.card_image_le.trans (by simp)

/-- When `0 < θ` and all outcome weights `ρ j` are strictly positive, `discreteThresholdFinset θ ρ`
has exact cardinality `M + 1`. -/
theorem card_discreteThresholdFinset_eq {M : ℕ} {θ : ℝ} (hθ : 0 < θ) {ρ : Fin M → ℝ}
    (hPos : ∀ m, 0 < ρ m) :
    (discreteThresholdFinset θ ρ).card = M + 1 := by
  rw [discreteThresholdFinset_apply]
  have hNotMem : (0 : ℝ) ∉ Finset.univ.image (discreteThreshold θ ρ) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro m hm
    exact (discreteThreshold_pos hθ hPos m).ne' hm
  rw [Finset.card_insert_of_notMem hNotMem,
    Finset.card_image_of_injective _ (discreteThreshold_strictMono hθ hPos).injective,
    Finset.card_univ, Fintype.card_fin]

end DiscreteObjectiveAndThresholds

/-! ### 2. Discrete Stage-II optimality characterization -/

section DiscreteStage2Optimality

private def prevPeak {M : ℕ} (d : Fin M → ℝ) (m : Fin M) : ℝ :=
  if m.val = 0 then 0 else d ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩

private lemma prevPeak_nonneg {M : ℕ} {d : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d) :
    0 ≤ prevPeak d m := by
  by_cases hm : m.val = 0
  · simp [prevPeak, hm]
  · simp only [prevPeak, hm, ↓reduceIte]
    exact hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le _)))

private lemma prevPeak_le {M : ℕ} {d : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d) :
    prevPeak d m ≤ d m := by
  by_cases hm : m.val = 0
  · simp only [prevPeak, hm, ↓reduceIte]
    have hm0 : m = ⟨0, Nat.zero_lt_of_lt m.isLt⟩ := Fin.ext hm
    exact hm0 ▸ hd0
  · simp only [prevPeak, hm, ↓reduceIte]
    exact hdMono (Fin.mk_le_mk.mpr (Nat.pred_le _))

private lemma le_prevPeak_of_lt {M : ℕ} {d : Fin M → ℝ} (hdMono : Monotone d)
    {j m : Fin M} (hjm : j < m) :
    d j ≤ prevPeak d m := by
  have hm : m.val ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt hjm)
  simp only [prevPeak, hm, ↓reduceIte]
  exact hdMono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt hjm))

private lemma tailProb_mul_eq_sum {M : ℕ} (ρ : Fin M → ℝ) (k : ℕ) (x : ℝ) :
    tailProb ρ k * x = ∑ j : Fin M, if k ≤ j.val then ρ j * x else 0 := by
  rw [tailProb_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> simp

private lemma discreteStage2ReducedCost_sub_eq_of_mem_Icc {M : ℕ} (θ pDelta : ℝ)
    {d : Fin M → ℝ} (ρ : Fin M → ℝ) (hdMono : Monotone d) (m : Fin M)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ∈ Set.Icc (prevPeak d m) (d m))
    (hc₂ : c₂ ∈ Set.Icc (prevPeak d m) (d m)) :
    discreteStage2ReducedCost θ pDelta d ρ c₁ - discreteStage2ReducedCost θ pDelta d ρ c₂ =
      (θ - tailProb ρ m.val * pDelta) * (c₁ - c₂) := by
  simp only [discreteStage2ReducedCost_apply]
  have hSum : ∑ j : Fin M, ρ j * (min c₁ (d j) - min c₂ (d j)) =
      tailProb ρ m.val * (c₁ - c₂) := by
    rw [tailProb_mul_eq_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hmj : m.val ≤ j.val
    · have hmj' : m ≤ j := Fin.mk_le_mk.mpr hmj
      have h1 : min c₁ (d j) = c₁ := min_eq_left (hc₁.2.trans (hdMono hmj'))
      have h2 : min c₂ (d j) = c₂ := min_eq_left (hc₂.2.trans (hdMono hmj'))
      simp [hmj, h1, h2]
    · have hjm : j < m := Fin.mk_lt_mk.mpr (lt_of_not_ge hmj)
      have hjPrev : d j ≤ prevPeak d m := le_prevPeak_of_lt hdMono hjm
      have h1 : min c₁ (d j) = d j := min_eq_right (hjPrev.trans hc₁.1)
      have h2 : min c₂ (d j) = d j := min_eq_right (hjPrev.trans hc₂.1)
      simp [hmj, h1, h2]
  have hSub : (∑ j : Fin M, ρ j * min c₁ (d j)) - (∑ j : Fin M, ρ j * min c₂ (d j)) =
      ∑ j : Fin M, ρ j * (min c₁ (d j) - min c₂ (d j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  calc
    θ * c₁ - pDelta * ∑ j : Fin M, ρ j * min c₁ (d j) -
        (θ * c₂ - pDelta * ∑ j : Fin M, ρ j * min c₂ (d j))
      = θ * (c₁ - c₂) -
          pDelta * ((∑ j : Fin M, ρ j * min c₁ (d j)) - (∑ j : Fin M, ρ j * min c₂ (d j))) := by
        ring
    _ = θ * (c₁ - c₂) - pDelta * (tailProb ρ m.val * (c₁ - c₂)) := by
        rw [hSub, hSum]
    _ = (θ - tailProb ρ m.val * pDelta) * (c₁ - c₂) := by ring

private lemma sum_min_sub_prevPeak_le {M : ℕ} {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hNonneg : ∀ j, 0 ≤ ρ j) {c : ℝ} (hc : c ≤ prevPeak d m) :
    ∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j)) ≤
      tailProb ρ m.val * (c - prevPeak d m) := by
  rw [tailProb_mul_eq_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hmj : m.val ≤ j.val
  · have hmj' : m ≤ j := Fin.mk_le_mk.mpr hmj
    have hPrev : prevPeak d m ≤ d j := (prevPeak_le m hd0 hdMono).trans (hdMono hmj')
    have h1 : min c (d j) = c := min_eq_left (hc.trans hPrev)
    have h2 : min (prevPeak d m) (d j) = prevPeak d m := min_eq_left hPrev
    simp [hmj, h1, h2]
  · have hjm : j < m := Fin.mk_lt_mk.mpr (lt_of_not_ge hmj)
    have h2 : min (prevPeak d m) (d j) = d j := min_eq_right (le_prevPeak_of_lt hdMono hjm)
    simp only [hmj, ↓reduceIte, h2]
    exact mul_nonpos_of_nonneg_of_nonpos (hNonneg j) (sub_nonpos.mpr (min_le_right c (d j)))

private lemma sum_min_sub_prevPeak_lt {M : ℕ} {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < prevPeak d m) :
    ∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j)) <
      tailProb ρ m.val * (c - prevPeak d m) := by
  have hmNe : m.val ≠ 0 := by
    intro hm0
    have hPrev0 : prevPeak d m = 0 := by simp [prevPeak, hm0]
    linarith
  let j₀ : Fin M := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩
  have hj₀Lt : j₀ < m := Fin.mk_lt_mk.mpr (Nat.pred_lt hmNe)
  have hj₀NotLe : ¬ m.val ≤ j₀.val := not_le_of_gt hj₀Lt
  have hj₀Val : d j₀ = prevPeak d m := by simp [prevPeak, hmNe, j₀]
  rw [tailProb_mul_eq_sum]
  refine Finset.sum_lt_sum ?_ ⟨j₀, Finset.mem_univ j₀, ?_⟩
  · intro j _
    by_cases hmj : m.val ≤ j.val
    · have hmj' : m ≤ j := Fin.mk_le_mk.mpr hmj
      have hPrev : prevPeak d m ≤ d j := (prevPeak_le m hd0 hdMono).trans (hdMono hmj')
      have h1 : min c (d j) = c := min_eq_left (hc.le.trans hPrev)
      have h2 : min (prevPeak d m) (d j) = prevPeak d m := min_eq_left hPrev
      simp [hmj, h1, h2]
    · have hjm : j < m := Fin.mk_lt_mk.mpr (lt_of_not_ge hmj)
      have h2 : min (prevPeak d m) (d j) = d j := min_eq_right (le_prevPeak_of_lt hdMono hjm)
      simp only [hmj, ↓reduceIte, h2]
      exact mul_nonpos_of_nonneg_of_nonpos (hPos j).le (sub_nonpos.mpr (min_le_right c (d j)))
  · have h1 : min c (d j₀) = c := min_eq_left (hj₀Val ▸ hc.le)
    have h2 : min (prevPeak d m) (d j₀) = prevPeak d m := min_eq_left (hj₀Val ▸ le_rfl)
    simp only [hj₀NotLe, ↓reduceIte, h1, h2]
    exact mul_neg_of_pos_of_neg (hPos j₀) (sub_neg.mpr hc)

private lemma discreteStage2ReducedCost_sub_prevPeak_of_le {M : ℕ} (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (m : Fin M) (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩)
    (hdMono : Monotone d) (hNonneg : ∀ j, 0 ≤ ρ j) (hp : 0 ≤ pDelta)
    {c : ℝ} (hc : c ≤ prevPeak d m) :
    (tailProb ρ m.val * pDelta - θ) * (prevPeak d m - c) ≤
      discreteStage2ReducedCost θ pDelta d ρ c -
        discreteStage2ReducedCost θ pDelta d ρ (prevPeak d m) := by
  simp only [discreteStage2ReducedCost_apply]
  have hSub : (∑ j : Fin M, ρ j * min c (d j)) -
      (∑ j : Fin M, ρ j * min (prevPeak d m) (d j)) =
      ∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hSum := sum_min_sub_prevPeak_le m hd0 hdMono hNonneg hc
  have hMul : pDelta * (∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j))) ≤
      pDelta * (tailProb ρ m.val * (c - prevPeak d m)) :=
    mul_le_mul_of_nonneg_left hSum hp
  nlinarith

private lemma discreteStage2ReducedCost_sub_prevPeak_of_lt {M : ℕ} (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (m : Fin M) (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩)
    (hdMono : Monotone d) (hPos : ∀ j, 0 < ρ j) (hp : 0 < pDelta)
    {c : ℝ} (hc0 : 0 ≤ c) (hc : c < prevPeak d m) :
    (tailProb ρ m.val * pDelta - θ) * (prevPeak d m - c) <
      discreteStage2ReducedCost θ pDelta d ρ c -
        discreteStage2ReducedCost θ pDelta d ρ (prevPeak d m) := by
  simp only [discreteStage2ReducedCost_apply]
  have hSub : (∑ j : Fin M, ρ j * min c (d j)) -
      (∑ j : Fin M, ρ j * min (prevPeak d m) (d j)) =
      ∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hSum := sum_min_sub_prevPeak_lt m hd0 hdMono hPos hc0 hc
  have hMul : pDelta * (∑ j : Fin M, ρ j * (min c (d j) - min (prevPeak d m) (d j))) <
      pDelta * (tailProb ρ m.val * (c - prevPeak d m)) :=
    mul_lt_mul_of_pos_left hSum hp
  nlinarith

private lemma discreteStage2ReducedCost_sub_peak_of_ge {M : ℕ} (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (hdMono : Monotone d) (hNonneg : ∀ j, 0 ≤ ρ j)
    (hp : 0 ≤ pDelta) (m : Fin M) {c : ℝ} (hc : d m ≤ c) :
    (θ - tailProb ρ (m.val + 1) * pDelta) * (c - d m) ≤
      discreteStage2ReducedCost θ pDelta d ρ c -
        discreteStage2ReducedCost θ pDelta d ρ (d m) := by
  simp only [discreteStage2ReducedCost_apply]
  have hSum : ∑ j : Fin M, ρ j * (min c (d j) - min (d m) (d j)) ≤
      tailProb ρ (m.val + 1) * (c - d m) := by
    rw [tailProb_mul_eq_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hmj : m.val + 1 ≤ j.val
    · have hmj' : m ≤ j := Fin.mk_le_mk.mpr (Nat.le_of_succ_le hmj)
      have h2 : min (d m) (d j) = d m := min_eq_left (hdMono hmj')
      simp only [hmj, ↓reduceIte, h2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left c (d j)) (d m)) (hNonneg j)
    · have hjm : j ≤ m := Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp (lt_of_not_ge hmj))
      have hdm : d j ≤ d m := hdMono hjm
      have h1 : min c (d j) = d j := min_eq_right (hdm.trans hc)
      have h2 : min (d m) (d j) = d j := min_eq_right hdm
      simp [hmj, h1, h2]
  have hSub : (∑ j : Fin M, ρ j * min c (d j)) - (∑ j : Fin M, ρ j * min (d m) (d j)) =
      ∑ j : Fin M, ρ j * (min c (d j) - min (d m) (d j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hMul : pDelta * (∑ j : Fin M, ρ j * (min c (d j) - min (d m) (d j))) ≤
      pDelta * (tailProb ρ (m.val + 1) * (c - d m)) :=
    mul_le_mul_of_nonneg_left hSum hp
  nlinarith

private lemma pos_of_strict_between {M : ℕ} {θ pDelta : ℝ} {ρ : Fin M → ℝ}
    (m : Fin M) (hPos : ∀ j, 0 < ρ j)
    (hLo : tailProb ρ m.val * pDelta > θ) (hHi : tailProb ρ (m.val + 1) * pDelta < θ) :
    0 < pDelta ∧ 0 < θ := by
  have hDiff : tailProb ρ m.val * pDelta - tailProb ρ (m.val + 1) * pDelta = ρ m * pDelta := by
    rw [tailProb_eq_add_succ]
    ring
  have hProdPos : 0 < ρ m * pDelta := by linarith
  have hpPos : 0 < pDelta := (mul_pos_iff_of_pos_left (hPos m)).mp hProdPos
  have hTailNonneg : 0 ≤ tailProb ρ (m.val + 1) :=
    tailProb_nonneg (fun j ↦ (hPos j).le) (m.val + 1)
  have hθPos : 0 < θ := lt_of_le_of_lt (mul_nonneg hTailNonneg hpPos.le) hHi
  exact ⟨hpPos, hθPos⟩

private lemma discreteStage2ReducedCost_zero_eq {M : ℕ} (hM : 0 < M) (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d) :
    discreteStage2ReducedCost θ pDelta d ρ 0 = 0 := by
  simp only [discreteStage2ReducedCost_apply, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hdj : 0 ≤ d j := hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le j.val)))
  rw [min_eq_left hdj, mul_zero]

private lemma discreteStage2ReducedCost_zero_lt_of_lt {M : ℕ} (hM : 0 < M) (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d)
    (hPos : ∀ m, 0 < ρ m) (hSum : ∑ m : Fin M, ρ m = 1) {c : ℝ} (hc : 0 ≤ c) :
    (θ - max pDelta 0) * c ≤
      discreteStage2ReducedCost θ pDelta d ρ c - discreteStage2ReducedCost θ pDelta d ρ 0 := by
  rw [discreteStage2ReducedCost_zero_eq hM θ pDelta hd0 hdMono, sub_zero,
    discreteStage2ReducedCost_apply]
  by_cases hp0 : 0 ≤ pDelta
  · rw [max_eq_left hp0]
    have hSumLe : ∑ m : Fin M, ρ m * min c (d m) ≤ c := by
      calc
        ∑ m : Fin M, ρ m * min c (d m) ≤ ∑ m : Fin M, ρ m * c :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (min_le_left c (d m)) (hPos m).le
        _ = (∑ m : Fin M, ρ m) * c := (Finset.sum_mul Finset.univ ρ c).symm
        _ = c := by rw [hSum, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hSumLe hp0]
  · have hpNeg : pDelta < 0 := not_le.mp hp0
    rw [max_eq_right hpNeg.le, sub_zero]
    have hSumNonneg : 0 ≤ ∑ m : Fin M, ρ m * min c (d m) := by
      refine Finset.sum_nonneg fun m _ ↦ ?_
      have hdm : 0 ≤ d m := hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le m.val)))
      exact mul_nonneg (hPos m).le (le_min hc hdm)
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hpNeg.le hSumNonneg]

/-- When `pDelta < θ` (with `0 < θ`), zero storage capacity `c = 0` minimizes
`discreteStage2ReducedCost θ pDelta d ρ` over `Set.Ici 0`. -/
theorem isMinOn_discreteStage2_of_lt {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (hθ : 0 < θ) (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d)
    (hPos : ∀ m, 0 < ρ m) (hSum : ∑ m : Fin M, ρ m = 1) (hp : pDelta < θ) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) 0 := by
  rw [isMinOn_iff]
  intro c hc
  have hBound := discreteStage2ReducedCost_zero_lt_of_lt hM θ pDelta hd0 hdMono hPos hSum hc
  have hSlope : 0 ≤ θ - max pDelta 0 := sub_nonneg.mpr (max_le hp.le hθ.le)
  have hProd : 0 ≤ (θ - max pDelta 0) * c := mul_nonneg hSlope hc
  linarith

/-- When `pDelta < θ` (with `0 < θ`), every strictly positive capacity `c > 0` incurs strictly
higher reduced Stage-II cost than `c = 0`. -/
theorem lt_discreteStage2_of_lt_of_pos {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (hθ : 0 < θ) (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d)
    (hPos : ∀ m, 0 < ρ m) (hSum : ∑ m : Fin M, ρ m = 1) (hp : pDelta < θ)
    {c : ℝ} (hc : 0 < c) :
    discreteStage2ReducedCost θ pDelta d ρ 0 < discreteStage2ReducedCost θ pDelta d ρ c := by
  have hBound := discreteStage2ReducedCost_zero_lt_of_lt hM θ pDelta hd0 hdMono hPos hSum hc.le
  have hSlope : 0 < θ - max pDelta 0 := sub_pos.mpr (max_lt hp hθ)
  have hProd : 0 < (θ - max pDelta 0) * c := mul_pos hSlope hc
  linarith

/-- When `pDelta < θ` (with `0 < θ`), `0` is the unique minimizer of
`discreteStage2ReducedCost θ pDelta d ρ` on `Set.Ici 0`. -/
theorem eq_zero_of_isMinOn_discreteStage2_of_lt {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (hθ : 0 < θ) (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d)
    (hPos : ∀ m, 0 < ρ m) (hSum : ∑ m : Fin M, ρ m = 1) (hp : pDelta < θ)
    {c : ℝ} (hc : c ∈ Set.Ici 0)
    (hMin : IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) c) :
    c = 0 := by
  by_contra hne
  have hcPos : 0 < c := lt_of_le_of_ne hc (Ne.symm hne)
  have hLt := lt_discreteStage2_of_lt_of_pos hM hθ hd0 hdMono hPos hSum hp hcPos
  have hLe := (isMinOn_iff.mp hMin) 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
  linarith

/-- Whenever `θ ≤ pDelta` (`0 < θ`), there exists an outcome index `m : Fin M` such that either
`pDelta` lies strictly between consecutive tail-weighted thresholds or
`pDelta = discreteThreshold θ ρ m`. -/
theorem exists_discrete_regime_of_le {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ m, 0 < ρ m) (hSum : ∑ m : Fin M, ρ m = 1)
    (hp : θ ≤ pDelta) :
    ∃ m : Fin M,
      (tailProb ρ m.val * pDelta > θ ∧ tailProb ρ (m.val + 1) * pDelta < θ) ∨
        pDelta = discreteThreshold θ ρ m := by
  classical
  let s : Finset (Fin M) :=
    Finset.univ.filter (fun m : Fin M ↦ tailProb ρ (m.val + 1) * pDelta ≤ θ)
  let last : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
  have hLastMem : last ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have hLastVal : last.val + 1 = M := Nat.sub_add_cancel hM
    rw [hLastVal, tailProb_self, zero_mul]
    exact hθ.le
  let m : Fin M := s.min' ⟨last, hLastMem⟩
  have hmMem : m ∈ s := Finset.min'_mem s ⟨last, hLastMem⟩
  have hmHi : tailProb ρ (m.val + 1) * pDelta ≤ θ := (Finset.mem_filter.mp hmMem).2
  have hmLo : θ ≤ tailProb ρ m.val * pDelta := by
    by_cases hm0 : m.val = 0
    · rw [hm0, tailProb_zero hSum, one_mul]
      exact hp
    · let mPrev : Fin M := ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩
      have hmPrevLt : mPrev < m := Fin.mk_lt_mk.mpr (Nat.pred_lt hm0)
      have hmPrevNotMem : mPrev ∉ s := fun h ↦ not_le_of_gt hmPrevLt (Finset.min'_le s mPrev h)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hmPrevNotMem
      have hmPrevSucc : mPrev.val + 1 = m.val := Nat.sub_add_cancel (Nat.pos_of_ne_zero hm0)
      rw [hmPrevSucc] at hmPrevNotMem
      exact hmPrevNotMem.le
  rcases eq_or_lt_of_le hmLo with hEqLo | hGtLo
  · refine ⟨m, Or.inr ?_⟩
    rw [discreteThreshold_apply, eq_div_iff (tailProb_pos hPos m).ne', mul_comm]
    exact hEqLo.symm
  · rcases eq_or_lt_of_le hmHi with hEqHi | hLtHi
    · have hmSuccLt : m.val + 1 < M := by
        by_contra hGe
        have hEqM : m.val + 1 = M := le_antisymm m.isLt (not_lt.mp hGe)
        rw [hEqM, tailProb_self, zero_mul] at hEqHi
        linarith
      let mSucc : Fin M := ⟨m.val + 1, hmSuccLt⟩
      refine ⟨mSucc, Or.inr ?_⟩
      rw [discreteThreshold_apply, eq_div_iff (tailProb_pos hPos mSucc).ne']
      dsimp only [mSucc]
      rw [mul_comm]
      exact hEqHi
    · exact ⟨m, Or.inl ⟨hGtLo, hLtHi⟩⟩

/-- When `tailProb ρ m.val * pDelta > θ` and `tailProb ρ (m.val + 1) * pDelta < θ`, the
demand level `d m` minimizes `discreteStage2ReducedCost θ pDelta d ρ` over `Set.Ici 0`. -/
theorem isMinOn_discreteStage2_of_strict_between {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j)
    (hLo : tailProb ρ m.val * pDelta > θ) (hHi : tailProb ρ (m.val + 1) * pDelta < θ) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) (d m) := by
  obtain ⟨hpPos, _⟩ := pos_of_strict_between m hPos hLo hHi
  have hNonneg : ∀ j, 0 ≤ ρ j := fun j ↦ (hPos j).le
  have hPrevLe : prevPeak d m ≤ d m := prevPeak_le m hd0 hdMono
  have hPrevEq := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
    ⟨le_rfl, hPrevLe⟩ ⟨hPrevLe, le_rfl⟩
  have hDmLePrev : discreteStage2ReducedCost θ pDelta d ρ (d m) ≤
      discreteStage2ReducedCost θ pDelta d ρ (prevPeak d m) := by
    nlinarith
  rw [isMinOn_iff]
  intro c _
  by_cases hcPrev : c ≤ prevPeak d m
  · have hSub := discreteStage2ReducedCost_sub_prevPeak_of_le θ pDelta m hd0 hdMono hNonneg
      hpPos.le hcPrev
    nlinarith
  · have hPrevLt : prevPeak d m < c := lt_of_not_ge hcPrev
    by_cases hcDm : c ≤ d m
    · have hSub := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
        ⟨hPrevLt.le, hcDm⟩ ⟨hPrevLe, le_rfl⟩
      nlinarith
    · have hSub := discreteStage2ReducedCost_sub_peak_of_ge θ pDelta hdMono hNonneg hpPos.le m
        (lt_of_not_ge hcDm).le
      nlinarith

/-- When `tailProb ρ m.val * pDelta > θ` and `tailProb ρ (m.val + 1) * pDelta < θ`, every
nonnegative `c ≠ d m` incurs strictly higher reduced Stage-II cost than `d m`. -/
theorem lt_discreteStage2_of_strict_between_of_ne {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j)
    (hLo : tailProb ρ m.val * pDelta > θ) (hHi : tailProb ρ (m.val + 1) * pDelta < θ)
    {c : ℝ} (hc0 : c ∈ Set.Ici 0) (hne : c ≠ d m) :
    discreteStage2ReducedCost θ pDelta d ρ (d m) < discreteStage2ReducedCost θ pDelta d ρ c := by
  obtain ⟨hpPos, _⟩ := pos_of_strict_between m hPos hLo hHi
  have hPrevLe : prevPeak d m ≤ d m := prevPeak_le m hd0 hdMono
  have hPrevEq := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
    ⟨le_rfl, hPrevLe⟩ ⟨hPrevLe, le_rfl⟩
  have hDmLePrev : discreteStage2ReducedCost θ pDelta d ρ (d m) ≤
      discreteStage2ReducedCost θ pDelta d ρ (prevPeak d m) := by
    nlinarith
  by_cases hcPrev : c < prevPeak d m
  · have hSub := discreteStage2ReducedCost_sub_prevPeak_of_lt θ pDelta m hd0 hdMono hPos hpPos hc0
      hcPrev
    nlinarith
  · have hPrevLeC : prevPeak d m ≤ c := le_of_not_gt hcPrev
    rcases lt_or_gt_of_ne hne with hcLt | hcGt
    · have hSub := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
        ⟨hPrevLeC, hcLt.le⟩ ⟨hPrevLe, le_rfl⟩
      nlinarith
    · have hSub := discreteStage2ReducedCost_sub_peak_of_ge θ pDelta hdMono
        (fun j ↦ (hPos j).le) hpPos.le m hcGt.le
      nlinarith

/-- When `tailProb ρ m.val * pDelta > θ` and `tailProb ρ (m.val + 1) * pDelta < θ`, `d m` is
the unique minimizer of `discreteStage2ReducedCost θ pDelta d ρ` on `Set.Ici 0`. -/
theorem eq_of_isMinOn_discreteStage2_of_strict_between {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j)
    (hLo : tailProb ρ m.val * pDelta > θ) (hHi : tailProb ρ (m.val + 1) * pDelta < θ)
    {c : ℝ} (hc0 : c ∈ Set.Ici 0)
    (hMin : IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) c) :
    c = d m := by
  by_contra hne
  have hLt := lt_discreteStage2_of_strict_between_of_ne m hd0 hdMono hPos hLo hHi hc0 hne
  have hDmNonneg : d m ∈ Set.Ici 0 := hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le m.val)))
  have hLe := (isMinOn_iff.mp hMin) (d m) hDmNonneg
  linarith

/-- Characterization of minimizers on `Set.Ici 0` in the strict interior regime: a nonnegative
capacity `c ∈ Set.Ici 0` minimizes `discreteStage2ReducedCost θ pDelta d ρ` on `Set.Ici 0` if and
only if `c = d m`. -/
theorem isMinOn_discreteStage2_iff_of_strict_between {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j)
    (hLo : tailProb ρ m.val * pDelta > θ) (hHi : tailProb ρ (m.val + 1) * pDelta < θ)
    {c : ℝ} (hc0 : c ∈ Set.Ici 0) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) c ↔ c = d m :=
  ⟨eq_of_isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos hLo hHi hc0,
    fun hEq ↦ hEq ▸ isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos hLo hHi⟩

private lemma threshold_tail_identities {M : ℕ} {θ pDelta : ℝ} {ρ : Fin M → ℝ}
    (m : Fin M) (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j) (hp : pDelta = discreteThreshold θ ρ m) :
    0 < pDelta ∧ tailProb ρ m.val * pDelta = θ ∧
      tailProb ρ (m.val + 1) * pDelta = θ - ρ m * pDelta := by
  have hTailPos : 0 < tailProb ρ m.val := tailProb_pos hPos m
  have hpPos : 0 < pDelta := hp ▸ div_pos hθ hTailPos
  have hMulEq : tailProb ρ m.val * pDelta = θ := by
    rw [hp, discreteThreshold_apply, mul_div_cancel₀ _ hTailPos.ne']
  have hSuccEq : tailProb ρ (m.val + 1) * pDelta = θ - ρ m * pDelta := by
    have hRec : tailProb ρ (m.val + 1) = tailProb ρ m.val - ρ m := by
      linarith [tailProb_eq_add_succ ρ m]
    rw [hRec, sub_mul, hMulEq]
  exact ⟨hpPos, hMulEq, hSuccEq⟩

/-- At the threshold price `pDelta = discreteThreshold θ ρ m`, every capacity `c` in the closed
interval `[prevPeak d m, d m]` minimizes `discreteStage2ReducedCost θ pDelta d ρ` over
`Set.Ici 0`. -/
theorem isMinOn_discreteStage2_of_eq_threshold {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M) (hθ : 0 < θ)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j) (hp : pDelta = discreteThreshold θ ρ m)
    {c : ℝ}
    (hc : c ∈ Set.Icc
      (if m.val = 0 then 0
        else d ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩)
      (d m)) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) c := by
  obtain ⟨hpPos, hMulEq, hSuccEq⟩ := threshold_tail_identities m hθ hPos hp
  have hNonneg : ∀ j, 0 ≤ ρ j := fun j ↦ (hPos j).le
  have hPrevLe : prevPeak d m ≤ d m := prevPeak_le m hd0 hdMono
  have hcMem : c ∈ Set.Icc (prevPeak d m) (d m) := hc
  have hEqDm : discreteStage2ReducedCost θ pDelta d ρ c =
      discreteStage2ReducedCost θ pDelta d ρ (d m) := by
    have hSub := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
      hcMem ⟨hPrevLe, le_rfl⟩
    rw [hMulEq, sub_self, zero_mul, sub_eq_zero] at hSub
    exact hSub
  have hEqPrev : discreteStage2ReducedCost θ pDelta d ρ (prevPeak d m) =
      discreteStage2ReducedCost θ pDelta d ρ (d m) := by
    have hSub := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
      ⟨le_rfl, hPrevLe⟩ ⟨hPrevLe, le_rfl⟩
    rw [hMulEq, sub_self, zero_mul, sub_eq_zero] at hSub
    exact hSub
  rw [isMinOn_iff]
  intro y _
  rw [hEqDm]
  by_cases hyPrev : y ≤ prevPeak d m
  · have hSub := discreteStage2ReducedCost_sub_prevPeak_of_le θ pDelta m hd0 hdMono hNonneg
      hpPos.le hyPrev
    rw [hEqPrev, hMulEq, sub_self, zero_mul] at hSub
    linarith
  · have hPrevLt : prevPeak d m < y := lt_of_not_ge hyPrev
    by_cases hyDm : y ≤ d m
    · have hSub := discreteStage2ReducedCost_sub_eq_of_mem_Icc θ pDelta ρ hdMono m
        ⟨hPrevLt.le, hyDm⟩ ⟨hPrevLe, le_rfl⟩
      rw [hMulEq, sub_self, zero_mul] at hSub
      linarith
    · have hSub := discreteStage2ReducedCost_sub_peak_of_ge θ pDelta hdMono hNonneg hpPos.le m
        (lt_of_not_ge hyDm).le
      have hSlope : 0 ≤ θ - tailProb ρ (m.val + 1) * pDelta := by
        rw [hSuccEq]
        nlinarith [hPos m]
      nlinarith

/-- At the threshold price `pDelta = discreteThreshold θ ρ m`, a nonnegative capacity
`c ∈ Set.Ici 0` minimizes `discreteStage2ReducedCost θ pDelta d ρ` over `Set.Ici 0` if and
only if `c` lies in the closed interval `[prevPeak d m, d m]`. -/
theorem isMinOn_discreteStage2_iff_of_eq_threshold {M : ℕ} {θ pDelta : ℝ}
    {d ρ : Fin M → ℝ} (m : Fin M) (hθ : 0 < θ)
    (hd0 : 0 ≤ d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j) (hp : pDelta = discreteThreshold θ ρ m)
    {c : ℝ} (hc0 : c ∈ Set.Ici 0) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0) c ↔
      c ∈ Set.Icc
        (if m.val = 0 then 0
          else d ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩)
        (d m) := by
  refine ⟨fun hMin ↦ ?_, isMinOn_discreteStage2_of_eq_threshold m hθ hd0 hdMono hPos hp⟩
  obtain ⟨hpPos, hMulEq, hSuccEq⟩ := threshold_tail_identities m hθ hPos hp
  by_contra hcNotMem
  change ¬ (prevPeak d m ≤ c ∧ c ≤ d m) at hcNotMem
  rw [not_and_or, not_le, not_le] at hcNotMem
  rcases hcNotMem with hcLt | hcGt
  · have hSub := discreteStage2ReducedCost_sub_prevPeak_of_lt θ pDelta m hd0 hdMono hPos hpPos hc0
      hcLt
    rw [hMulEq, sub_self, zero_mul] at hSub
    have hLe := (isMinOn_iff.mp hMin) (prevPeak d m) (prevPeak_nonneg m hd0 hdMono)
    linarith
  · have hSub := discreteStage2ReducedCost_sub_peak_of_ge θ pDelta hdMono
      (fun j ↦ (hPos j).le) hpPos.le m hcGt.le
    have hSlope : 0 < θ - tailProb ρ (m.val + 1) * pDelta := by
      rw [hSuccEq]
      nlinarith [hPos m]
    have hDmNonneg : d m ∈ Set.Ici 0 := hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le m.val)))
    have hLe := (isMinOn_iff.mp hMin) (d m) hDmNonneg
    nlinarith

/-- When peak demand outcomes are strictly positive (`0 < d 0`) and strictly increasing
(`StrictMono d`), the optimal capacity interval at every threshold `discreteThreshold θ ρ m` has
strictly positive length. -/
theorem threshold_interval_nondegenerate_of_strictMono {M : ℕ} {d : Fin M → ℝ} (m : Fin M)
    (hd0 : 0 < d ⟨0, Nat.zero_lt_of_lt m.isLt⟩) (hdStrict : StrictMono d) :
    (if m.val = 0 then 0
      else d ⟨m.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le _) m.isLt⟩) < d m := by
  by_cases hm : m.val = 0
  · simp only [hm, ↓reduceIte]
    have hm0 : m = ⟨0, Nat.zero_lt_of_lt m.isLt⟩ := Fin.ext hm
    exact hm0 ▸ hd0
  · simp only [hm, ↓reduceIte]
    exact hdStrict (Fin.mk_lt_mk.mpr (Nat.pred_lt hm))

end DiscreteStage2Optimality

/-! ### 3. Canonical Stage-II capacity response and piecewise constancy -/

section CanonicalStage2Response

/-- Canonical Stage-II optimal storage capacity response `c*(pDelta)` for sorted discrete peak
demands `d : Fin M → ℝ` and outcome probabilities `ρ : Fin M → ℝ`. Returns `0` for `pDelta ≤ θ`,
and otherwise `d m` for the largest index `m : Fin M` with `discreteThreshold θ ρ m < pDelta`. -/
noncomputable def optCapTable {M : ℕ} (θ pDelta : ℝ) (d ρ : Fin M → ℝ) : ℝ :=
  if pDelta ≤ θ then 0
  else
    let s := Finset.univ.filter (fun m : Fin M ↦ discreteThreshold θ ρ m < pDelta)
    if hs : s.Nonempty then d (s.max' hs) else 0

lemma optCapTable_def {M : ℕ} (θ pDelta : ℝ) (d ρ : Fin M → ℝ) :
    optCapTable θ pDelta d ρ =
      if pDelta ≤ θ then 0
      else
        let s := Finset.univ.filter (fun m : Fin M ↦ discreteThreshold θ ρ m < pDelta)
        if hs : s.Nonempty then d (s.max' hs) else 0 := by rfl

@[simp, grind =] lemma optCapTable_apply {M : ℕ} (θ pDelta : ℝ) (d ρ : Fin M → ℝ) :
    optCapTable θ pDelta d ρ =
      if pDelta ≤ θ then 0
      else
        let s := Finset.univ.filter (fun m : Fin M ↦ discreteThreshold θ ρ m < pDelta)
        if hs : s.Nonempty then d (s.max' hs) else 0 := by rfl

/-- When `pDelta ≤ θ`, `optCapTable θ pDelta d ρ` equals `0`. -/
theorem optCapTable_eq_zero_of_le {M : ℕ} {θ pDelta : ℝ} (d ρ : Fin M → ℝ)
    (hp : pDelta ≤ θ) :
    optCapTable θ pDelta d ρ = 0 := by
  rw [optCapTable_apply, ite_eq_left_iff]
  intro hNot
  exact absurd hp hNot

/-- For sorted nonnegative peak demand outcomes `d : Fin M → ℝ`, `optCapTable θ pDelta d ρ` is
always nonnegative. -/
theorem optCapTable_nonneg {M : ℕ} (hM : 0 < M) (θ pDelta : ℝ)
    {d : Fin M → ℝ} (ρ : Fin M → ℝ) (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d) :
    0 ≤ optCapTable θ pDelta d ρ := by
  rw [optCapTable_apply]
  by_cases hp : pDelta ≤ θ
  · simp [hp]
  · simp only [hp, ↓reduceIte]
    split_ifs
    · exact hd0.trans (hdMono (Fin.mk_le_mk.mpr (Nat.zero_le _)))
    · exact le_rfl

private theorem optCapTable_eq_of_lt_and_le {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    (d : Fin M → ℝ) {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j)
    (hSum : ∑ j : Fin M, ρ j = 1) (m : Fin M)
    (hLo : discreteThreshold θ ρ m < pDelta)
    (hHi : ∀ h : m.val + 1 < M, pDelta ≤ discreteThreshold θ ρ ⟨m.val + 1, h⟩) :
    optCapTable θ pDelta d ρ = d m := by
  have hθLe : θ ≤ discreteThreshold θ ρ m := calc
    θ = discreteThreshold θ ρ ⟨0, hM⟩ := (discreteThreshold_zero hM θ hSum).symm
    _ ≤ discreteThreshold θ ρ m :=
      (discreteThreshold_strictMono hθ hPos).monotone (Fin.mk_le_mk.mpr (Nat.zero_le m.val))
  have hNotLe : ¬ pDelta ≤ θ := not_le_of_gt (lt_of_le_of_lt hθLe hLo)
  rw [optCapTable_apply]
  simp only [hNotLe, ↓reduceIte]
  set s := Finset.univ.filter (fun k : Fin M ↦ discreteThreshold θ ρ k < pDelta)
  have hmMem : m ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hLo⟩
  split_ifs with hs
  · have hMaxEq : s.max' hs = m := by
      refine le_antisymm (Finset.max'_le s hs m fun k hk ↦ ?_) (Finset.le_max' s m hmMem)
      have hkLt : discreteThreshold θ ρ k < pDelta := (Finset.mem_filter.mp hk).2
      by_contra hNotLeKM
      have hmLtK : m.val + 1 ≤ k.val := Nat.succ_le_of_lt (lt_of_not_ge hNotLeKM)
      have hmSuccLt : m.val + 1 < M := lt_of_le_of_lt hmLtK k.isLt
      have hLeThresh : discreteThreshold θ ρ ⟨m.val + 1, hmSuccLt⟩ ≤ discreteThreshold θ ρ k :=
        (discreteThreshold_strictMono hθ hPos).monotone (Fin.mk_le_mk.mpr hmLtK)
      linarith [hHi hmSuccLt]
    rw [hMaxEq]
  · exact absurd ⟨m, hmMem⟩ hs

/-- On each half-open interval `(discreteThreshold θ ρ m, discreteThreshold θ ρ m']` where `m'`
is the successor of `m` (`m'.val = m.val + 1`), `optCapTable θ pDelta d ρ` equals `d m`. -/
theorem optCapTable_eq_of_Ioc {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    (d : Fin M → ℝ) {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j)
    (hSum : ∑ j : Fin M, ρ j = 1) (m m' : Fin M) (hm' : m'.val = m.val + 1)
    (hLo : discreteThreshold θ ρ m < pDelta) (hHi : pDelta ≤ discreteThreshold θ ρ m') :
    optCapTable θ pDelta d ρ = d m := by
  refine optCapTable_eq_of_lt_and_le hM d hθ hPos hSum m hLo fun h ↦ ?_
  have hmEq : (⟨m.val + 1, h⟩ : Fin M) = m' := Fin.ext hm'.symm
  exact hmEq ▸ hHi

/-- Above the top threshold `discreteThreshold θ ρ ⟨M - 1, _⟩`, `optCapTable θ pDelta d ρ` equals
the maximum peak demand outcome `d ⟨M - 1, _⟩`. -/
theorem optCapTable_eq_last_of_gt {M : ℕ} (hM : 0 < M) {θ pDelta : ℝ}
    (d : Fin M → ℝ) {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j)
    (hSum : ∑ j : Fin M, ρ j = 1)
    (hGt : discreteThreshold θ ρ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ < pDelta) :
    optCapTable θ pDelta d ρ = d ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
  refine optCapTable_eq_of_lt_and_le hM d hθ hPos hSum
    ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ hGt fun h ↦ ?_
  exfalso
  have hEq : (M - 1) + 1 = M := Nat.sub_add_cancel hM
  rw [hEq] at h
  exact lt_irrefl M h

/-- Piecewise constancy of `optCapTable` on each half-open threshold interval
`(discreteThreshold θ ρ m, discreteThreshold θ ρ m']` (`m'.val = m.val + 1`). -/
theorem optCapTable_const_on_Ioc {M : ℕ} (hM : 0 < M) (θ : ℝ) {p₁ p₂ : ℝ}
    (d : Fin M → ℝ) {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j)
    (hSum : ∑ j : Fin M, ρ j = 1) (m m' : Fin M) (hm' : m'.val = m.val + 1)
    (hp₁ : p₁ ∈ Set.Ioc (discreteThreshold θ ρ m) (discreteThreshold θ ρ m'))
    (hp₂ : p₂ ∈ Set.Ioc (discreteThreshold θ ρ m) (discreteThreshold θ ρ m')) :
    optCapTable θ p₁ d ρ = optCapTable θ p₂ d ρ :=
  (optCapTable_eq_of_Ioc hM d hθ hPos hSum m m' hm' hp₁.1 hp₁.2).trans
    (optCapTable_eq_of_Ioc hM d hθ hPos hSum m m' hm' hp₂.1 hp₂.2).symm

/-- Piecewise constancy of `optCapTable` on `(discreteThreshold θ ρ ⟨M - 1, _⟩, ∞)`. -/
theorem optCapTable_const_on_Ioi {M : ℕ} (hM : 0 < M) (θ : ℝ) {p₁ p₂ : ℝ}
    (d : Fin M → ℝ) {ρ : Fin M → ℝ} (hθ : 0 < θ) (hPos : ∀ j, 0 < ρ j)
    (hSum : ∑ j : Fin M, ρ j = 1)
    (hp₁ : discreteThreshold θ ρ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ < p₁)
    (hp₂ : discreteThreshold θ ρ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ < p₂) :
    optCapTable θ p₁ d ρ = optCapTable θ p₂ d ρ :=
  (optCapTable_eq_last_of_gt hM d hθ hPos hSum hp₁).trans
    (optCapTable_eq_last_of_gt hM d hθ hPos hSum hp₂).symm

/-- For every price spread `pDelta : ℝ`, `optCapTable θ pDelta d ρ` minimizes
`discreteStage2ReducedCost θ pDelta d ρ` over `Set.Ici 0`. -/
theorem isMinOn_discreteStage2_optCapTable {M : ℕ} (hM : 0 < M) (θ pDelta : ℝ)
    {d ρ : Fin M → ℝ} (hθ : 0 < θ) (hd0 : 0 ≤ d ⟨0, hM⟩) (hdMono : Monotone d)
    (hPos : ∀ j, 0 < ρ j) (hSum : ∑ j : Fin M, ρ j = 1) :
    IsMinOn (discreteStage2ReducedCost θ pDelta d ρ) (Set.Ici 0)
      (optCapTable θ pDelta d ρ) := by
  rcases lt_trichotomy pDelta θ with hLt | hEq | hGt
  · rw [optCapTable_eq_zero_of_le d ρ hLt.le]
    exact isMinOn_discreteStage2_of_lt hM hθ hd0 hdMono hPos hSum hLt
  · rw [optCapTable_eq_zero_of_le d ρ hEq.le]
    refine isMinOn_discreteStage2_of_eq_threshold ⟨0, hM⟩ hθ hd0 hdMono hPos
      (hEq.trans (discreteThreshold_zero hM θ hSum).symm) ?_
    simp [hd0]
  · set s := Finset.univ.filter (fun m : Fin M ↦ discreteThreshold θ ρ m < pDelta)
    have h0Mem : (⟨0, hM⟩ : Fin M) ∈ s := by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
      rwa [discreteThreshold_zero hM θ hSum]
    have hs : s.Nonempty := ⟨⟨0, hM⟩, h0Mem⟩
    let m : Fin M := s.max' hs
    have hmMem : m ∈ s := Finset.max'_mem s hs
    have hmLt : discreteThreshold θ ρ m < pDelta := (Finset.mem_filter.mp hmMem).2
    have hTailLo : tailProb ρ m.val * pDelta > θ := by
      rw [discreteThreshold_apply, div_lt_iff₀ (tailProb_pos hPos m), mul_comm] at hmLt
      exact hmLt
    by_cases hSucc : m.val + 1 < M
    · let m' : Fin M := ⟨m.val + 1, hSucc⟩
      have hmLtM' : m < m' := Fin.mk_lt_mk.mpr (Nat.lt_succ_self m.val)
      have hm'NotMem : m' ∉ s := fun h ↦ not_le_of_gt hmLtM' (Finset.le_max' s m' h)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hm'NotMem
      rw [optCapTable_eq_of_Ioc hM d hθ hPos hSum m m' rfl hmLt hm'NotMem]
      have hTailHiLe : tailProb ρ (m.val + 1) * pDelta ≤ θ := by
        rw [discreteThreshold_apply, le_div_iff₀ (tailProb_pos hPos m'), mul_comm] at hm'NotMem
        exact hm'NotMem
      rcases eq_or_lt_of_le hTailHiLe with hTailEq | hTailLt
      · refine isMinOn_discreteStage2_of_eq_threshold m' hθ hd0 hdMono hPos ?_ ?_
        · rw [discreteThreshold_apply, eq_div_iff (tailProb_pos hPos m').ne']
          dsimp only [m']
          rw [mul_comm]
          exact hTailEq
        · have hm'Ne : m'.val ≠ 0 := Nat.succ_ne_zero m.val
          have hmPredEq : (⟨m'.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le m'.val) m'.isLt⟩ :
              Fin M) = m := Fin.ext (Nat.pred_succ m.val)
          simp only [hm'Ne, ↓reduceIte, hmPredEq, Set.mem_Icc]
          exact ⟨le_rfl, hdMono hmLtM'.le⟩
      · exact isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos hTailLo hTailLt
    · have hmLast : m = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ := by
        ext
        have hEqM : m.val + 1 = M := le_antisymm m.isLt (not_lt.mp hSucc)
        exact Nat.eq_sub_of_add_eq hEqM
      have hGtLast : discreteThreshold θ ρ ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ < pDelta := by
        rw [← hmLast]
        exact hmLt
      rw [optCapTable_eq_last_of_gt hM d hθ hPos hSum hGtLast, ← hmLast]
      have hTailHiLt : tailProb ρ (m.val + 1) * pDelta < θ := by
        have hEqM : m.val + 1 = M := le_antisymm m.isLt (not_lt.mp hSucc)
        rw [hEqM, tailProb_self, zero_mul]
        exact hθ
      exact isMinOn_discreteStage2_of_strict_between m hd0 hdMono hPos hTailLo hTailHiLt

end CanonicalStage2Response


end Papers.arxiv_2112_06358
