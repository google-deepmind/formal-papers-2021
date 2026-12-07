module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guanlin Liu, Lifeng Lai, "Provably
   Efficient Black-Box Action Poisoning Attacks Against Reinforcement Learning",
   arXiv:2110.04471 (v2), https://arxiv.org/abs/2110.04471. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_04471.RolloutModel
public import Papers.arxiv_2110_04471.WeightedAzuma

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# UCB-H Weight Properties, Visit Indexing, and Azuma Concentration

Establishes the Jin et al. (2018) Lemma 4.1 properties of the UCB-H learning-rate weights
`ucbWeight0` and `ucbWeight`, visit-episode indexing `ucbVisitEp`, the closed-form UCB-H
$Q$-table expansion (`eq. (24)`), value table bounds, and the weighted Azuma concentration
events `ucbEventE1` and `ucbEventE2` for Guanlin Liu and Lifeng Lai, *Provably Efficient
Black-Box Action Poisoning Attacks Against Reinforcement Learning* (`arXiv:2110.04471v2`).

## Main declarations

- `Papers.arxiv_2110_04471.sum_ucbWeight_eq_one`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_div_sqrt_ge`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_div_sqrt_le`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_mul_ucbBonus_ge`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_mul_ucbBonus_le`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_sq_le`,
  `Papers.arxiv_2110_04471.sum_ucbWeight_ge_le`: Jin et al. (2018) Lemma 4.1 properties (1)-(5).
- `Papers.arxiv_2110_04471.ucbVisitEp`, `Papers.arxiv_2110_04471.ucbQTable_eq_expansion`,
  `Papers.arxiv_2110_04471.ucbVTable_of_le`, `Papers.arxiv_2110_04471.ucbVTable_nonneg`,
  `Papers.arxiv_2110_04471.ucbVTable_le_horizon`: visit indexing, eq. (24), and table bounds.
- `Papers.arxiv_2110_04471.ucbEventE1`, `Papers.arxiv_2110_04471.ucbEventE2`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.measureReal_compl_ucbEventE1_le`,
  `Papers.arxiv_2110_04471.IsPoisonedExecution.measureReal_compl_ucbEventE2_le`:
  UCB-H concentration events and high-probability bounds.

## Source correspondence

- `RL_action_attack_final.tex:774-787, 821-847` (Jin et al. Lemma 4.1, eq. (24), $\mathcal{E}_1$,
  $\mathcal{E}_2$).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2110_04471

/-! ### Jin et al. (2018) Lemma 4.1 Step-Size Weight Properties -/

section WeightProperties

lemma ucbStepRate_nonneg (H t : ℕ) : 0 ≤ ucbStepRate H t := by
  rw [ucbStepRate_def]
  positivity

lemma ucbStepRate_pos (H : ℕ) {t : ℕ} (ht : 1 ≤ t) : 0 < ucbStepRate H t := by
  rw [ucbStepRate_def]
  have hden : (0 : ℝ) < (H : ℝ) + (t : ℝ) := by positivity
  positivity

@[simp]
lemma ucbStepRate_one (H : ℕ) : ucbStepRate H 1 = 1 := by
  rw [ucbStepRate_def, Nat.cast_one, div_self (by positivity)]

lemma ucbStepRate_le_one (H : ℕ) {t : ℕ} (ht : 1 ≤ t) : ucbStepRate H t ≤ 1 := by
  rw [ucbStepRate_def, div_le_one (by positivity)]
  exact_mod_cast Nat.add_le_add_left ht H

lemma one_sub_ucbStepRate_nonneg (H : ℕ) {t : ℕ} (ht : 1 ≤ t) : 0 ≤ 1 - ucbStepRate H t :=
  sub_nonneg.mpr (ucbStepRate_le_one H ht)

private lemma one_sub_ucbStepRate_succ (H t : ℕ) :
    1 - ucbStepRate H (t + 1) = (t : ℝ) / ((H : ℝ) + (t : ℝ) + 1) := by
  rw [ucbStepRate_def, Nat.cast_succ]
  have hden : (H : ℝ) + ((t : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hden]
  ring

@[simp]
lemma ucbWeight0_zero (H : ℕ) : ucbWeight0 H 0 = 1 := by
  simp [ucbWeight0_def]

lemma ucbWeight0_of_pos (H : ℕ) {t : ℕ} (ht : 0 < t) : ucbWeight0 H t = 0 := by
  rw [ucbWeight0_def]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, ht⟩) (by simp)

lemma ucbWeight0_nonneg (H t : ℕ) : 0 ≤ ucbWeight0 H t := by
  cases t with
  | zero => simp
  | succ t => simp [ucbWeight0_of_pos H (Nat.succ_pos t)]

lemma ucbWeight0_succ (H t : ℕ) :
    ucbWeight0 H (t + 1) = (1 - ucbStepRate H (t + 1)) * ucbWeight0 H t := by
  cases t with
  | zero =>
    rw [ucbWeight0_of_pos H (Nat.succ_pos 0), ucbWeight0_zero, ucbStepRate_one, sub_self,
      zero_mul]
  | succ t =>
    rw [ucbWeight0_of_pos H (Nat.succ_pos _), ucbWeight0_of_pos H (Nat.succ_pos _), mul_zero]

lemma ucbWeight_nonneg (H t i : ℕ) : 0 ≤ ucbWeight H t i := by
  rw [ucbWeight_def]
  refine mul_nonneg (ucbStepRate_nonneg H i) (Finset.prod_nonneg fun j hj ↦ ?_)
  have hj1 : 1 ≤ j := Nat.succ_le_of_lt (Nat.zero_lt_of_lt (Finset.mem_Ioc.mp hj).1)
  exact one_sub_ucbStepRate_nonneg H hj1

@[simp]
lemma ucbWeight_self (H t : ℕ) : ucbWeight H t t = ucbStepRate H t := by
  simp [ucbWeight_def]

lemma ucbWeight_succ_self (H t : ℕ) : ucbWeight H (t + 1) (t + 1) = ucbStepRate H (t + 1) :=
  ucbWeight_self H (t + 1)

lemma ucbWeight_succ_of_le (H : ℕ) {t i : ℕ} (hit : i ≤ t) :
    ucbWeight H (t + 1) i = (1 - ucbStepRate H (t + 1)) * ucbWeight H t i := by
  rw [ucbWeight_def, ucbWeight_def, Finset.prod_Ioc_succ_top hit]
  ring

private lemma sum_ucbWeight_succ (H t : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), ucbWeight H (t + 1) i * f i =
      (1 - ucbStepRate H (t + 1)) * (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * f i) +
        ucbStepRate H (t + 1) * f (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), ucbWeight_succ_self, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [ucbWeight_succ_of_le H (Finset.mem_Icc.mp hi).2]
  ring

/-- Jin et al. (2018) Lemma 4.1(1): weights sum to `1` for every `1 ≤ t`. -/
theorem sum_ucbWeight_eq_one (H : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i = 1 := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hrec := sum_ucbWeight_succ H t (fun _ ↦ 1)
    simp only [mul_one] at hrec
    cases t with
    | zero => rw [hrec]; simp
    | succ t =>
      rw [hrec, ih (Nat.succ_pos t)]
      ring

/-- Jin et al. (2018) Lemma 4.1(3) lower bound:
`1 / √t ≤ ∑ i ∈ Icc 1 t, α_t^i / √i` for `1 ≤ t`. -/
theorem sum_ucbWeight_div_sqrt_ge (H : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    1 / Real.sqrt (t : ℝ) ≤ ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ) := by
  have hsq_pos : (0 : ℝ) < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr (by positivity)
  calc 1 / Real.sqrt (t : ℝ)
      = (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i) / Real.sqrt (t : ℝ) := by
        rw [sum_ucbWeight_eq_one H ht]
    _ = ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (t : ℝ) := Finset.sum_div _ _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        have hit : (i : ℝ) ≤ (t : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).2
        have hsqrt_pos : 0 < Real.sqrt (i : ℝ) := Real.sqrt_pos.mpr (by positivity)
        exact div_le_div_of_nonneg_left (ucbWeight_nonneg H t i) hsqrt_pos
          (Real.sqrt_le_sqrt hit)

/-- Jin et al. (2018) Lemma 4.1(3) upper bound:
`∑ i ∈ Icc 1 t, α_t^i / √i ≤ 2 / √t` for `1 ≤ t`. -/
theorem sum_ucbWeight_div_sqrt_le (H : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ) ≤ 2 / Real.sqrt (t : ℝ) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have hrec := sum_ucbWeight_succ H t (fun i ↦ 1 / Real.sqrt (i : ℝ))
    simp only [mul_one_div] at hrec
    rw [hrec]
    cases t with
    | zero => norm_num
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hn
      have hsub_nn : 0 ≤ 1 - ucbStepRate H (m + 1 + 1) :=
        one_sub_ucbStepRate_nonneg H (by omega)
      have hstep1 :
          (1 - ucbStepRate H (m + 1 + 1)) *
              (∑ i ∈ Finset.Icc 1 (m + 1), ucbWeight H (m + 1) i / Real.sqrt (i : ℝ)) +
            ucbStepRate H (m + 1 + 1) / Real.sqrt ((m + 1 + 1 : ℕ) : ℝ) ≤
          (1 - ucbStepRate H (m + 1 + 1)) * (2 / Real.sqrt ((m + 1 : ℕ) : ℝ)) +
            ucbStepRate H (m + 1 + 1) / Real.sqrt ((m + 1 + 1 : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hih hsub_nn) le_rfl
      refine hstep1.trans ?_
      rw [one_sub_ucbStepRate_succ, ucbStepRate_def]
      set a : ℝ := ((m + 1 : ℕ) : ℝ)
      have ha_pos : 0 < a := by positivity
      have hden_pos : 0 < (H : ℝ) + a + 1 := by positivity
      have hs1_pos : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr (by positivity)
      have ha_div : a / Real.sqrt a = Real.sqrt a := Real.div_sqrt
      have hcast1 : ((m + 1 + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
      rw [hcast1]
      have hrw :
          (a / ((H : ℝ) + a + 1)) * (2 / Real.sqrt a) +
              (((H : ℝ) + 1) / ((H : ℝ) + (a + 1))) / Real.sqrt (a + 1) =
            (2 * Real.sqrt (a * (a + 1)) + ((H : ℝ) + 1)) /
              (((H : ℝ) + a + 1) * Real.sqrt (a + 1)) := by
        rw [Real.sqrt_mul ha_pos.le]
        have hsq1_ne : Real.sqrt (a + 1) ≠ 0 := hs1_pos.ne'
        have hsqa_ne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
        have hden_ne : (H : ℝ) + a + 1 ≠ 0 := hden_pos.ne'
        have hsqa : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha_pos.le
        field_simp [hden_ne, hsq1_ne, hsqa_ne]
        calc a * 2 * ((H : ℝ) + (a + 1)) * Real.sqrt (a + 1) +
              ((H : ℝ) + a + 1) * Real.sqrt a * ((H : ℝ) + 1)
            = 2 * (Real.sqrt a * Real.sqrt a) * ((H : ℝ) + (a + 1)) * Real.sqrt (a + 1) +
                ((H : ℝ) + a + 1) * Real.sqrt a * ((H : ℝ) + 1) := by rw [hsqa]; ring
          _ = Real.sqrt a * ((H : ℝ) + (a + 1)) *
                (2 * Real.sqrt a * Real.sqrt (a + 1) + ((H : ℝ) + 1)) := by ring
      rw [hrw]
      have hsqrt_ineq : 2 * Real.sqrt (a * (a + 1)) ≤ 2 * a + 1 + (H : ℝ) := by
        have hsq : (Real.sqrt (a * (a + 1))) ^ 2 = a * (a + 1) := Real.sq_sqrt (by positivity)
        have hdiff : (2 * a + 1 + (H : ℝ)) ^ 2 - (2 * Real.sqrt (a * (a + 1))) ^ 2 ≥ 0 := by
          nlinarith [hsq]
        have hnn_rhs : 0 ≤ 2 * a + 1 + (H : ℝ) := by positivity
        have hnn_lhs : 0 ≤ 2 * Real.sqrt (a * (a + 1)) := by positivity
        nlinarith
      calc (2 * Real.sqrt (a * (a + 1)) + ((H : ℝ) + 1)) /
              (((H : ℝ) + a + 1) * Real.sqrt (a + 1))
          ≤ (2 * ((H : ℝ) + a + 1)) / (((H : ℝ) + a + 1) * Real.sqrt (a + 1)) := by
            gcongr; linarith
        _ = 2 / Real.sqrt (a + 1) := by field_simp [hden_pos.ne', hs1_pos.ne']

lemma ucbBonus_nonneg (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ) (t : ℕ) :
    0 ≤ ucbBonus H c ι t := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [ucbBonus_of_pos H c ι (Nat.pos_of_ne_zero ht)]
    exact mul_nonneg hc (Real.sqrt_nonneg _)

/-- Lower bound on weighted sum of UCB-H bonuses: `b_t ≤ ∑ i ∈ Icc 1 t, α_t^i b_i`. -/
theorem sum_ucbWeight_mul_ucbBonus_ge (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    ucbBonus H c ι t ≤ ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i := by
  by_cases hι : 0 ≤ ι
  · have hfactor : ∀ {j : ℕ}, 1 ≤ j →
        ucbBonus H c ι j = (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) * (1 / Real.sqrt (j : ℝ)) := by
      intro j hj
      rw [ucbBonus_of_pos H c ι hj, Real.sqrt_div (by positivity)]
      ring
    rw [hfactor ht]
    have hsum :
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i =
          (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) *
            (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hfactor (Finset.mem_Icc.mp hi).1]
      ring
    rw [hsum]
    exact mul_le_mul_of_nonneg_left (sum_ucbWeight_div_sqrt_ge H ht)
      (mul_nonneg hc (Real.sqrt_nonneg _))
  · have hle0 : ∀ j : ℕ, ucbBonus H c ι j = 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ucbBonus_of_pos H c ι (Nat.pos_of_ne_zero hj)]
        have hneg : (H : ℝ) ^ 3 * ι / (j : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (le_of_not_ge hι)) (Nat.cast_nonneg j)
        rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]
    simp [hle0]

/-- Upper bound on weighted sum of UCB-H bonuses: `∑ i ∈ Icc 1 t, α_t^i b_i ≤ 2 b_t`. -/
theorem sum_ucbWeight_mul_ucbBonus_le (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ)
    {t : ℕ} (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i ≤ 2 * ucbBonus H c ι t := by
  by_cases hι : 0 ≤ ι
  · have hfactor : ∀ {j : ℕ}, 1 ≤ j →
        ucbBonus H c ι j = (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) * (1 / Real.sqrt (j : ℝ)) := by
      intro j hj
      rw [ucbBonus_of_pos H c ι hj, Real.sqrt_div (by positivity)]
      ring
    have hsum :
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * ucbBonus H c ι i =
          (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) *
            (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hfactor (Finset.mem_Icc.mp hi).1]
      ring
    rw [hsum, hfactor ht]
    calc (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) *
            (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i / Real.sqrt (i : ℝ))
        ≤ (c * Real.sqrt ((H : ℝ) ^ 3 * ι)) * (2 / Real.sqrt (t : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_ucbWeight_div_sqrt_le H ht)
            (mul_nonneg hc (Real.sqrt_nonneg _))
      _ = 2 * ((c * Real.sqrt ((H : ℝ) ^ 3 * ι)) * (1 / Real.sqrt (t : ℝ))) := by ring
  · have hle0 : ∀ j : ℕ, ucbBonus H c ι j = 0 := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp
      · rw [ucbBonus_of_pos H c ι (Nat.pos_of_ne_zero hj)]
        have hneg : (H : ℝ) ^ 3 * ι / (j : ℝ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity)
            (le_of_not_ge hι)) (Nat.cast_nonneg j)
        rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]
    simp [hle0]

/-- Jin et al. (2018) Lemma 4.1(4): `∑ i ∈ Icc 1 t, (α_t^i)^2 ≤ 2 H / t` for `1 ≤ H`, `1 ≤ t`. -/
theorem sum_ucbWeight_sq_le {H t : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) :
    ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i ^ 2 ≤ 2 * (H : ℝ) / (t : ℝ) := by
  induction t with
  | zero => omega
  | succ t ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ t + 1), ucbWeight_succ_self]
    have hsplit :
        ∑ i ∈ Finset.Icc 1 t, ucbWeight H (t + 1) i ^ 2 =
          (1 - ucbStepRate H (t + 1)) ^ 2 * (∑ i ∈ Finset.Icc 1 t, ucbWeight H t i ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ucbWeight_succ_of_le H (Finset.mem_Icc.mp hi).2, mul_pow]
    rw [hsplit]
    cases t with
    | zero =>
      simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, mul_zero, zero_add,
        ucbStepRate_one, one_pow, zero_add, Nat.cast_one, div_one]
      norm_cast
      omega
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      have hih := ih hn
      have hstep :
          (1 - ucbStepRate H (m + 1 + 1)) ^ 2 *
              (∑ i ∈ Finset.Icc 1 (m + 1), ucbWeight H (m + 1) i ^ 2) +
              ucbStepRate H (m + 1 + 1) ^ 2 ≤
            (1 - ucbStepRate H (m + 1 + 1)) ^ 2 * (2 * (H : ℝ) / ((m + 1 : ℕ) : ℝ)) +
              ucbStepRate H (m + 1 + 1) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hih (sq_nonneg _)) le_rfl
      refine hstep.trans ?_
      rw [one_sub_ucbStepRate_succ, ucbStepRate_def]
      set a : ℝ := ((m + 1 : ℕ) : ℝ)
      have hH_ge : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
      have ha_pos : 0 < a := by positivity
      have ha1_pos : 0 < a + 1 := by positivity
      have hden_pos : 0 < (H : ℝ) + a + 1 := by positivity
      have hcast1 : ((m + 1 + 1 : ℕ) : ℝ) = a + 1 := by simp [a]
      rw [hcast1]
      have hrw :
          (a / ((H : ℝ) + a + 1)) ^ 2 * (2 * (H : ℝ) / a) +
              (((H : ℝ) + 1) / ((H : ℝ) + (a + 1))) ^ 2 =
            (2 * (H : ℝ) * a + ((H : ℝ) + 1) ^ 2) / ((H : ℝ) + a + 1) ^ 2 := by
        field_simp [hden_pos.ne', ha_pos.ne']
        ring
      rw [hrw, div_le_div_iff₀ (sq_pos_of_pos hden_pos) ha1_pos]
      have hid :
          2 * (H : ℝ) * ((H : ℝ) + a + 1) ^ 2 -
              (a + 1) * (2 * (H : ℝ) * a + ((H : ℝ) + 1) ^ 2) =
            a * (3 * (H : ℝ) ^ 2 - 1) + (2 * (H : ℝ) - 1) * ((H : ℝ) + 1) ^ 2 := by
        ring
      have hpoly : 0 ≤ a * (3 * (H : ℝ) ^ 2 - 1) + (2 * (H : ℝ) - 1) * ((H : ℝ) + 1) ^ 2 := by
        have h1 : 0 ≤ 3 * (H : ℝ) ^ 2 - 1 := by nlinarith
        have h2 : 0 ≤ 2 * (H : ℝ) - 1 := by linarith
        positivity
      linarith

/-- Jin et al. (2018) Lemma 4.1(5): `∑ t ∈ Icc i N, α_t^i ≤ 1 + 1 / H` for `1 ≤ H`, `1 ≤ i`. -/
theorem sum_ucbWeight_ge_le {H : ℕ} (hH : 1 ≤ H) {i : ℕ} (hi : 1 ≤ i) (N : ℕ) :
    ∑ t ∈ Finset.Icc i N, ucbWeight H t i ≤ 1 + 1 / (H : ℝ) := by
  have hH_pos : (0 : ℝ) < (H : ℝ) := by positivity
  by_cases hiN : i ≤ N
  · let f : ℕ → ℝ := fun t ↦ ((H : ℝ) + (t : ℝ)) * ucbWeight H t i
    have hterm : ∀ t ∈ Finset.Icc i N,
        (H : ℝ) * ucbWeight H t i = f t - f (t + 1) := by
      intro t ht
      have hit : i ≤ t := (Finset.mem_Icc.mp ht).1
      have hden_ne : (H : ℝ) + (t : ℝ) + 1 ≠ 0 := by positivity
      have hf1 : f (t + 1) = (t : ℝ) * ucbWeight H t i := by
        simp only [f, Nat.cast_succ, ucbWeight_succ_of_le H hit, one_sub_ucbStepRate_succ]
        field_simp [hden_ne]
        ring
      rw [hf1]
      simp only [f]
      ring
    have hIcc : Finset.Icc i N = Finset.Ico i (N + 1) := by ext x; simp
    have hsum_eq :
        (H : ℝ) * ∑ t ∈ Finset.Icc i N, ucbWeight H t i = f i - f (N + 1) := by
      rw [Finset.mul_sum, Finset.sum_congr rfl hterm, hIcc, Finset.sum_Ico_eq_sum_range]
      have hsub := Finset.sum_range_sub' (fun k ↦ f (i + k)) (N + 1 - i)
      simp only [add_zero] at hsub
      have hadd : i + (N + 1 - i) = N + 1 := by omega
      rw [hadd] at hsub
      convert hsub using 2 with k
    have hfi : f i = (H : ℝ) + 1 := by
      have hden_ne : (H : ℝ) + (i : ℝ) ≠ 0 := by positivity
      simp only [f, ucbWeight_self, ucbStepRate_def]
      field_simp [hden_ne]
    have hfN : 0 ≤ f (N + 1) :=
      mul_nonneg (by positivity) (ucbWeight_nonneg H (N + 1) i)
    have hle : (H : ℝ) * ∑ t ∈ Finset.Icc i N, ucbWeight H t i ≤ (H : ℝ) + 1 := by
      linarith [hsum_eq, hfi, hfN]
    have h1 : (1 : ℝ) + 1 / (H : ℝ) = ((H : ℝ) + 1) / (H : ℝ) := by
      field_simp [hH_pos.ne']
    rw [h1, le_div_iff₀' hH_pos]
    exact hle
  · rw [Finset.Icc_eq_empty hiN, Finset.sum_empty]
    positivity

end WeightProperties

/-! ### Visit-Episode Indexing and Closed-Form Online Q-Table Expansion -/

section VisitIndexing

/-- Episode index `k'` of the `i`-th visit (`1 ≤ i`) to `(s, a)` at step `h` on path `ω`. -/
def ucbVisitEp {Ω S A : Type*} (tr : EpisodicRollout Ω S A) (h : ℕ) (s : S) (a : A)
    (i : ℕ) (ω : Ω) : ℕ := by
  classical
  exact if hEx : ∃ k' : ℕ,
      tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧ ucbVisitCount tr k' h s a ω + 1 = i
    then Nat.find hEx else 0

lemma ucbVisitCount_mono {Ω S A : Type*} (tr : EpisodicRollout Ω S A) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : ℕ) (s : S) (a : A) (ω : Ω) :
    ucbVisitCount tr k₁ h s a ω ≤ ucbVisitCount tr k₂ h s a ω := by
  classical
  rw [ucbVisitCount_def, ucbVisitCount_def]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)

lemma ucbVisitCount_lt_of_visit {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k₁ k₂ h : ℕ} (hk : k₁ < k₂) {s : S} {a : A} {ω : Ω}
    (hs : tr.state k₁ h ω = s) (ha : tr.agentAct k₁ h ω = a) :
    ucbVisitCount tr k₁ h s a ω + 1 ≤ ucbVisitCount tr k₂ h s a ω := by
  classical
  have h1 : ucbVisitCount tr k₁ h s a ω + 1 = ucbVisitCount tr (k₁ + 1) h s a ω := by
    rw [ucbVisitCount_succ, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hs, ha⟩ hn)]
  rw [h1]
  exact ucbVisitCount_mono tr hk h s a ω

lemma ucbVisitEp_unique {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k₁ k₂ h : ℕ} {s : S} {a : A} {ω : Ω}
    (hs₁ : tr.state k₁ h ω = s) (ha₁ : tr.agentAct k₁ h ω = a)
    (hs₂ : tr.state k₂ h ω = s) (ha₂ : tr.agentAct k₂ h ω = a)
    (hcnt : ucbVisitCount tr k₁ h s a ω = ucbVisitCount tr k₂ h s a ω) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · have := ucbVisitCount_lt_of_visit tr hlt hs₁ ha₁
    omega
  · rfl
  · have := ucbVisitCount_lt_of_visit tr hgt hs₂ ha₂
    omega

lemma ucbVisitEp_eq_of {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k' h : ℕ} {s : S} {a : A} {i : ℕ} {ω : Ω}
    (hs : tr.state k' h ω = s) (ha : tr.agentAct k' h ω = a)
    (hcnt : ucbVisitCount tr k' h s a ω + 1 = i) :
    ucbVisitEp tr h s a i ω = k' := by
  classical
  have hEx : ∃ k'' : ℕ,
      tr.state k'' h ω = s ∧ tr.agentAct k'' h ω = a ∧ ucbVisitCount tr k'' h s a ω + 1 = i :=
    ⟨k', hs, ha, hcnt⟩
  have hspec := Nat.find_spec hEx
  have heq : ucbVisitEp tr h s a i ω = Nat.find hEx := by
    simp only [ucbVisitEp]
    split_ifs
    rfl
  rw [heq]
  exact ucbVisitEp_unique tr hspec.1 hspec.2.1 hs ha (by omega)

lemma ucbVisitEp_exists {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k h : ℕ} {s : S} {a : A} {i : ℕ} {ω : Ω}
    (hi : 1 ≤ i) (hik : i ≤ ucbVisitCount tr k h s a ω) :
    ∃ k' < k, tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧
      ucbVisitCount tr k' h s a ω + 1 = i := by
  classical
  induction k with
  | zero =>
    rw [ucbVisitCount_zero] at hik
    omega
  | succ k ih =>
    rw [ucbVisitCount_succ] at hik
    by_cases hhit : tr.state k h ω = s ∧ tr.agentAct k h ω = a
    · split_ifs at hik
      by_cases hle : i ≤ ucbVisitCount tr k h s a ω
      · obtain ⟨k', hk', hk's⟩ := ih hle
        exact ⟨k', Nat.lt_succ_of_lt hk', hk's⟩
      · exact ⟨k, Nat.lt_succ_self k, hhit.1, hhit.2, by omega⟩
    · split_ifs at hik
      obtain ⟨k', hk', hk's⟩ := ih hik
      exact ⟨k', Nat.lt_succ_of_lt hk', hk's⟩

lemma ucbVisitEp_spec {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k h : ℕ} {s : S} {a : A} {i : ℕ} {ω : Ω}
    (hi : 1 ≤ i) (hik : i ≤ ucbVisitCount tr k h s a ω) :
    tr.state (ucbVisitEp tr h s a i ω) h ω = s ∧
      tr.agentAct (ucbVisitEp tr h s a i ω) h ω = a ∧
      ucbVisitCount tr (ucbVisitEp tr h s a i ω) h s a ω + 1 = i := by
  obtain ⟨k', _, hs, ha, hcnt⟩ := ucbVisitEp_exists tr hi hik
  rw [ucbVisitEp_eq_of tr hs ha hcnt]
  exact ⟨hs, ha, hcnt⟩

lemma ucbVisitEp_lt {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k h : ℕ} {s : S} {a : A} {i : ℕ} {ω : Ω}
    (hi : 1 ≤ i) (hik : i ≤ ucbVisitCount tr k h s a ω) :
    ucbVisitEp tr h s a i ω < k := by
  obtain ⟨k', hk', hs, ha, hcnt⟩ := ucbVisitEp_exists tr hi hik
  rwa [ucbVisitEp_eq_of tr hs ha hcnt]

lemma ucbVisitEp_strictMono {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {k h : ℕ} {s : S} {a : A} {i j : ℕ} {ω : Ω}
    (hi : 1 ≤ i) (hij : i < j) (hjk : j ≤ ucbVisitCount tr k h s a ω) :
    ucbVisitEp tr h s a i ω < ucbVisitEp tr h s a j ω := by
  have hi_spec := ucbVisitEp_spec tr hi (hij.le.trans hjk)
  have hj_spec := ucbVisitEp_spec tr (hi.trans hij.le) hjk
  by_contra hle
  have hmono := ucbVisitCount_mono tr (Nat.le_of_not_lt hle) h s a ω
  omega

lemma sum_range_eq_sum_ucbVisitEp {Ω S A M : Type*} [DecidableEq S] [DecidableEq A]
    [AddCommMonoid M] (tr : EpisodicRollout Ω S A) (k h : ℕ) (s : S) (a : A) (ω : Ω)
    (f : ℕ → M) :
    ∑ k' ∈ Finset.range k,
        (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then f k' else 0) =
      ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k h s a ω), f (ucbVisitEp tr h s a i ω) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ucbVisitCount_succ]
    by_cases hhit : tr.state k h ω = s ∧ tr.agentAct k h ω = a
    · split_ifs
      rw [ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ ucbVisitCount tr k h s a ω + 1),
        ucbVisitEp_eq_of tr hhit.1 hhit.2 rfl]
    · split_ifs
      rw [add_zero, Nat.add_zero, ih]

/-- Equation (24) (`RL_action_attack_final.tex:785`): closed-form expansion of the online
UCB-H $Q$-table in terms of `ucbWeight0`, `ucbWeight`, and the visit episodes `ucbVisitEp`. -/
theorem ucbQTable_eq_expansion {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k : ℕ) {h : ℕ} (hh : h < H)
    (s : S) (a : A) (ω : Ω) :
    ucbQTable tr H c ι k h s a ω =
      ucbWeight0 H (ucbVisitCount tr k h s a ω) * (H : ℝ) +
        ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k h s a ω),
          ucbWeight H (ucbVisitCount tr k h s a ω) i *
            (tr.reward (ucbVisitEp tr h s a i ω) h ω +
              ucbVTable tr H c ι (ucbVisitEp tr h s a i ω) (h + 1)
                (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) ω +
              ucbBonus H c ι i) := by
  classical
  let g : ℕ → ℝ := fun i ↦
    tr.reward (ucbVisitEp tr h s a i ω) h ω +
      ucbVTable tr H c ι (ucbVisitEp tr h s a i ω) (h + 1)
        (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) ω +
      ucbBonus H c ι i
  change ucbQTable tr H c ι k h s a ω =
    ucbWeight0 H (ucbVisitCount tr k h s a ω) * (H : ℝ) +
      ∑ i ∈ Finset.Icc 1 (ucbVisitCount tr k h s a ω),
        ucbWeight H (ucbVisitCount tr k h s a ω) i * g i
  induction k with
  | zero => simp [hh]
  | succ k ih =>
    rw [ucbQTable_succ, ucbVisitCount_succ]
    by_cases hhit : tr.state k h ω = s ∧ tr.agentAct k h ω = a
    · have hcond : h < H ∧ tr.state k h ω = s ∧ tr.agentAct k h ω = a := ⟨hh, hhit⟩
      split_ifs
      rw [ih]
      set t : ℕ := ucbVisitCount tr k h s a ω
      have hep : ucbVisitEp tr h s a (t + 1) ω = k := ucbVisitEp_eq_of tr hhit.1 hhit.2 rfl
      have hg : tr.reward k h ω +
          ucbVTable tr H c ι k (h + 1) (tr.state k (h + 1) ω) ω + ucbBonus H c ι (t + 1) =
          g (t + 1) := by simp only [g, hep]
      have hsucc : (1 - ucbStepRate H (t + 1)) * (ucbWeight0 H t * (H : ℝ) +
          ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * g i) +
          ucbStepRate H (t + 1) * (tr.reward k h ω +
            ucbVTable tr H c ι k (h + 1) (tr.state k (h + 1) ω) ω + ucbBonus H c ι (t + 1)) =
          ucbWeight0 H (t + 1) * (H : ℝ) +
            ∑ i ∈ Finset.Icc 1 (t + 1), ucbWeight H (t + 1) i * g i := by
        rw [hg, ucbWeight0_succ, sum_ucbWeight_succ H t g]
        ring
      exact hsucc
    · have hcond : ¬ (h < H ∧ tr.state k h ω = s ∧ tr.agentAct k h ω = a) := fun hc ↦ hhit hc.2
      split_ifs
      rw [add_zero, ih]

@[simp]
lemma ucbQTable_of_le {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k : ℕ) {h : ℕ} (hh : H ≤ h)
    (s : S) (a : A) (ω : Ω) :
    ucbQTable tr H c ι k h s a ω = 0 := by
  classical
  have hnot : ¬ h < H := not_lt.mpr hh
  induction k with
  | zero => simp [hnot]
  | succ k ih =>
    rw [ucbQTable_succ]
    simp [hnot, ih]

@[simp]
lemma ucbVTable_of_le {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k : ℕ) {h : ℕ} (hh : H ≤ h)
    (s : S) (ω : Ω) :
    ucbVTable tr H c ι k h s ω = 0 := by
  classical
  have hnot : ¬ h < H := not_lt.mpr hh
  induction k with
  | zero => simp [hnot]
  | succ k ih =>
    rw [ucbVTable_succ]
    simp [hnot, ih]

lemma ucbVTable_le_horizon {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) (c ι : ℝ) (k h : ℕ) (s : S) (ω : Ω) :
    ucbVTable tr H c ι k h s ω ≤ (H : ℝ) := by
  classical
  induction k with
  | zero =>
    rw [ucbVTable_zero]
    split_ifs
    · exact le_rfl
    · exact Nat.cast_nonneg H
  | succ k ih =>
    rw [ucbVTable_succ]
    split_ifs
    · exact min_le_left _ _
    · exact ih

private lemma ucbTables_nonneg {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ) (ω : Ω) :
    ∀ k : ℕ, (∀ k' < k, ∀ h' < H, 0 ≤ tr.reward k' h' ω) →
      (∀ h s a, 0 ≤ ucbQTable tr H c ι k h s a ω) ∧
        (∀ h s, 0 ≤ ucbVTable tr H c ι k h s ω) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun h s a ↦ ?_, fun h s ↦ ?_⟩
    · rw [ucbQTable_zero]; split_ifs <;> positivity
    · rw [ucbVTable_zero]; split_ifs <;> positivity
  | succ k ih =>
    intro hr
    obtain ⟨ihQ, ihV⟩ := ih (fun k' hk' h' hh' ↦ hr k' (Nat.lt_succ_of_lt hk') h' hh')
    have hQ : ∀ h s a, 0 ≤ ucbQTable tr H c ι (k + 1) h s a ω := fun h s a ↦ by
      rw [ucbQTable_succ]
      split_ifs with hcond
      · have h1 : 0 ≤ 1 - ucbStepRate H (ucbVisitCount tr k h s a ω + 1) :=
          one_sub_ucbStepRate_nonneg H (Nat.succ_pos _)
        have h2 : 0 ≤ ucbStepRate H (ucbVisitCount tr k h s a ω + 1) :=
          ucbStepRate_nonneg H _
        have hrk : 0 ≤ tr.reward k h ω := hr k (Nat.lt_succ_self k) h hcond.1
        have hVk : 0 ≤ ucbVTable tr H c ι k (h + 1) (tr.state k (h + 1) ω) ω :=
          ihV (h + 1) (tr.state k (h + 1) ω)
        have hbk : 0 ≤ ucbBonus H c ι (ucbVisitCount tr k h s a ω + 1) :=
          ucbBonus_nonneg H hc ι _
        exact add_nonneg (mul_nonneg h1 (ihQ h s a))
          (mul_nonneg h2 (add_nonneg (add_nonneg hrk hVk) hbk))
      · exact ihQ h s a
    refine ⟨hQ, fun h s ↦ ?_⟩
    rw [ucbVTable_succ]
    split_ifs
    · refine le_min (Nat.cast_nonneg H) ?_
      obtain ⟨a₀⟩ := ‹Nonempty A›
      exact (hQ h s a₀).trans (Finset.le_sup' (fun a' ↦ ucbQTable tr H c ι (k + 1) h s a' ω)
        (Finset.mem_univ a₀))
    · exact ihV h s

lemma ucbQTable_nonneg {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ)
    {k : ℕ} {ω : Ω} (hr : ∀ k' < k, ∀ h' < H, 0 ≤ tr.reward k' h' ω)
    (h : ℕ) (s : S) (a : A) :
    0 ≤ ucbQTable tr H c ι k h s a ω :=
  (ucbTables_nonneg tr H hc ι ω k hr).1 h s a

lemma ucbVTable_nonneg {Ω S A : Type*} [Fintype A] [Nonempty A]
    (tr : EpisodicRollout Ω S A) (H : ℕ) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ)
    {k : ℕ} {ω : Ω} (hr : ∀ k' < k, ∀ h' < H, 0 ≤ tr.reward k' h' ω)
    (h : ℕ) (s : S) :
    0 ≤ ucbVTable tr H c ι k h s ω :=
  (ucbTables_nonneg tr H hc ι ω k hr).2 h s

lemma IsPoisonedExecution.ae_ucbVTable_nonneg {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty A] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A} {μ : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    (hM : IsPoisonedExecution M μ ℱ K tr) {c : ℝ} (hc : 0 ≤ c) (ι : ℝ) :
    ∀ᵐ ω ∂μ, ∀ k ≤ K, ∀ h : ℕ, ∀ s : S, 0 ≤ ucbVTable tr M.horizon c ι k h s ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ k' ∈ Finset.range K, ∀ h' ∈ Finset.range M.horizon,
      tr.reward k' h' ω ∈ Set.Icc 0 1 :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k' hk' ↦
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun h' hh' ↦
        hM.reward_mem_Icc k' (Finset.mem_range.mp hk') h' (Finset.mem_range.mp hh')
  filter_upwards [hall] with ω hω k hk h s
  exact ucbVTable_nonneg tr M.horizon hc ι
    (fun k' hk' h' hh' ↦
      (hω k' (Finset.mem_range.mpr (hk'.trans_le hk)) h' (Finset.mem_range.mpr hh')).1) h s

end VisitIndexing

/-! ### Azuma Concentration Events `ucbEventE1` and `ucbEventE2` -/

section ConcentrationEvents

/-- Good event $\mathcal{E}_1$ (`RL_action_attack_final.tex:828-834`): weighted continuation-value
martingale differences concentrated for all `(k, h, s, a)`. -/
def ucbEventE1 {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
    let t := ucbVisitCount tr k h s a ω
    0 < t →
      |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
          (detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) -
            expectedNextVal M (detValue M πDag (h + 1)) h s
              (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
        ((M.horizon - 1 - h : ℕ) : ℝ) *
          Real.sqrt (4 * (M.horizon : ℝ) *
            lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ))}

lemma ucbEventE1_def {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A) (πDag : DetPolicy S A)
    (p : ℝ) (K : ℕ) :
    ucbEventE1 M tr πDag p K =
      {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        let t := ucbVisitCount tr k h s a ω
        0 < t →
          |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
              (detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) -
                expectedNextVal M (detValue M πDag (h + 1)) h s
                  (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
            ((M.horizon - 1 - h : ℕ) : ℝ) *
              Real.sqrt (4 * (M.horizon : ℝ) *
                lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ))} := by rfl

@[simp]
lemma mem_ucbEventE1_iff {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} {tr : EpisodicRollout Ω S A} {πDag : DetPolicy S A}
    {p : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ ucbEventE1 M tr πDag p K ↔
      ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        let t := ucbVisitCount tr k h s a ω
        0 < t →
          |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
              (detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) -
                expectedNextVal M (detValue M πDag (h + 1)) h s
                  (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
            ((M.horizon - 1 - h : ℕ) : ℝ) *
              Real.sqrt (4 * (M.horizon : ℝ) *
                lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ)) := by rfl

/-- Good event $\mathcal{E}_2$ (`RL_action_attack_final.tex:836-839`): weighted reward
martingale differences concentrated for all `(k, h, s, a)`. -/
def ucbEventE2 {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (p : ℝ) (K : ℕ) : Set Ω :=
  {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
    let t := ucbVisitCount tr k h s a ω
    0 < t →
      |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
          (tr.reward (ucbVisitEp tr h s a i ω) h ω -
            M.rewardMean h s (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
        Real.sqrt (4 * (M.horizon : ℝ) *
          lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ))}

lemma ucbEventE2_def {Ω S A : Type*} [Fintype S] [Fintype A]
    (M : EpisodicMDP S A) (tr : EpisodicRollout Ω S A)
    (p : ℝ) (K : ℕ) :
    ucbEventE2 M tr p K =
      {ω | ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        let t := ucbVisitCount tr k h s a ω
        0 < t →
          |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
              (tr.reward (ucbVisitEp tr h s a i ω) h ω -
                M.rewardMean h s (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
            Real.sqrt (4 * (M.horizon : ℝ) *
              lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ))} := by rfl

@[simp]
lemma mem_ucbEventE2_iff {Ω S A : Type*} [Fintype S] [Fintype A]
    {M : EpisodicMDP S A} {tr : EpisodicRollout Ω S A}
    {p : ℝ} {K : ℕ} {ω : Ω} :
    ω ∈ ucbEventE2 M tr p K ↔
      ∀ k ≤ K, ∀ h < M.horizon, ∀ s : S, ∀ a : A,
        let t := ucbVisitCount tr k h s a ω
        0 < t →
          |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
              (tr.reward (ucbVisitEp tr h s a i ω) h ω -
                M.rewardMean h s (tr.envAct (ucbVisitEp tr h s a i ω) h ω))| ≤
            Real.sqrt (4 * (M.horizon : ℝ) *
              lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p / (t : ℝ)) := by rfl

private lemma lcbIota_pos {S_card A_card K H : ℕ} (hS : 0 < S_card) (hA : 0 < A_card)
    (hK : 0 < K) (hH : 0 < H) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    0 < lcbIota S_card A_card K H p := by
  rw [lcbIota_def]
  apply Real.log_pos
  have hN : (1 : ℝ) ≤ (S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ) := by
    have h1 : 1 ≤ S_card * A_card * (K * H) :=
      Nat.mul_pos (Nat.mul_pos hS hA) (Nat.mul_pos hK hH)
    exact_mod_cast h1
  rw [lt_div_iff₀ hp.1, one_mul]
  linarith [hp.2]

private lemma two_mul_exp_neg_four_lcbIota_le {S_card A_card K H : ℕ} (hS : 0 < S_card)
    (hA : 0 < A_card) (hK : 0 < K) (hH : 0 < H) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    2 * Real.exp (-4 * lcbIota S_card A_card K H p) ≤
      p / ((S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ)) := by
  have hι : 0 < lcbIota S_card A_card K H p := lcbIota_pos hS hA hK hH hp
  have hle : -4 * lcbIota S_card A_card K H p ≤ -lcbIota S_card A_card K H p := by linarith
  have hexp : Real.exp (-4 * lcbIota S_card A_card K H p) ≤
      Real.exp (-lcbIota S_card A_card K H p) := Real.exp_le_exp.mpr hle
  have hN_pos : (0 : ℝ) < (S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ) := by
    have : 0 < S_card * A_card * (K * H) := Nat.mul_pos (Nat.mul_pos hS hA) (Nat.mul_pos hK hH)
    exact_mod_cast this
  have harg_pos : 0 < 2 * (S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ) / p :=
    div_pos (by positivity) hp.1
  have hexp_eq : Real.exp (-lcbIota S_card A_card K H p) =
      p / (2 * ((S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ))) := by
    rw [Real.exp_neg, lcbIota_def, Real.exp_log harg_pos]
    field_simp [hp.1.ne', hN_pos.ne']
  calc 2 * Real.exp (-4 * lcbIota S_card A_card K H p)
      ≤ 2 * Real.exp (-lcbIota S_card A_card K H p) := by linarith
    _ = p / ((S_card : ℝ) * (A_card : ℝ) * ((K * H : ℕ) : ℝ)) := by
        rw [hexp_eq]
        field_simp [hN_pos.ne']

private lemma measureReal_biUnion_finset_le {Ω α : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} (s : Finset α) (E : α → Set Ω) :
    μ.real (⋃ x ∈ s, E x) ≤ ∑ x ∈ s, μ.real (E x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

private lemma ucbWeight_le_one (H : ℕ) {t i : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) :
    ucbWeight H t i ≤ 1 := by
  have ht : 1 ≤ t := hi.trans hit
  calc ucbWeight H t i
      ≤ ∑ j ∈ Finset.Icc 1 t, ucbWeight H t j :=
        Finset.single_le_sum (fun j _ ↦ ucbWeight_nonneg H t j) (Finset.mem_Icc.mpr ⟨hi, hit⟩)
    _ = 1 := sum_ucbWeight_eq_one H ht

private lemma sum_ucbWeight_active_sq_le {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {H K t h : ℕ} (hH : 1 ≤ H) (ht : 1 ≤ t) (s : S) (a : A) (ω : Ω) :
    ∑ k' ∈ Finset.range K,
        (by classical
          exact if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧
            ucbVisitCount tr k' h s a ω < t
          then ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) else 0) ^ 2 ≤
      2 * (H : ℝ) / (t : ℝ) := by
  classical
  let P : ℕ → Prop := fun k' ↦
    tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧ ucbVisitCount tr k' h s a ω < t
  have hrw :
      ∑ k' ∈ Finset.range K,
          (if P k' then ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) else 0) ^ 2 =
        ∑ k' ∈ (Finset.range K).filter P,
          ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    split_ifs <;> simp
  rw [hrw]
  refine (Finset.sum_le_sum_of_injOn (fun k' ↦ ucbVisitCount tr k' h s a ω + 1) ?_ ?_
    (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ sq_nonneg _)).trans (sum_ucbWeight_sq_le hH ht)
  · intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
    exact ucbVisitEp_unique tr hp₁.1 hp₁.2.1 hp₂.1 hp₂.2.1 (by omega)
  · intro i hi
    rcases Finset.mem_image.mp hi with ⟨k', hk', rfl⟩
    have hlt := (Finset.mem_filter.mp hk').2.2.2
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt hlt⟩

private lemma sum_range_active_eq_sum_Icc {Ω S A : Type*} (tr : EpisodicRollout Ω S A)
    {H K t h : ℕ} (s : S) (a : A) (ω : Ω)
    (htK : t ≤ ucbVisitCount tr K h s a ω) (f : ℕ → ℝ) :
    ∑ k' ∈ Finset.range K,
        (by classical
          exact if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧
            ucbVisitCount tr k' h s a ω < t
          then ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) else 0) * f k' =
      ∑ i ∈ Finset.Icc 1 t, ucbWeight H t i * f (ucbVisitEp tr h s a i ω) := by
  classical
  let P : ℕ → Prop := fun k' ↦
    tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧ ucbVisitCount tr k' h s a ω < t
  have hrw :
      ∑ k' ∈ Finset.range K,
          (if P k' then ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) else 0) * f k' =
        ∑ k' ∈ (Finset.range K).filter P,
          ucbWeight H t (ucbVisitCount tr k' h s a ω + 1) * f k' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    split_ifs <;> simp
  rw [hrw]
  refine Finset.sum_nbij' (fun k' ↦ ucbVisitCount tr k' h s a ω + 1)
    (fun i ↦ ucbVisitEp tr h s a i ω) ?_ ?_ ?_ ?_ ?_
  · intro k' hk'
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, (Finset.mem_filter.mp hk').2.2.2⟩
  · intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hit : i ≤ t := (Finset.mem_Icc.mp hi).2
    have hik := hit.trans htK
    have hsp := ucbVisitEp_spec tr hi1 hik
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ucbVisitEp_lt tr hi1 hik),
      hsp.1, hsp.2.1, by omega⟩
  · intro k' hk'
    have hp := (Finset.mem_filter.mp hk').2
    exact ucbVisitEp_eq_of tr hp.1 hp.2.1 rfl
  · intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hik := (Finset.mem_Icc.mp hi).2.trans htK
    exact (ucbVisitEp_spec tr hi1 hik).2.2
  · intro k' hk'
    have hp := (Finset.mem_filter.mp hk').2
    rw [ucbVisitEp_eq_of tr hp.1 hp.2.1 rfl]

private lemma measureReal_ucbWeighted_martingale_le {Ω S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω} {M : EpisodicMDP S A}
    {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ} {tr : EpisodicRollout Ω S A}
    [IsProbabilityMeasure μ] (hM : IsPoisonedExecution M μ ℱ K tr)
    (hH : 0 < M.horizon) (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {h : ℕ} (hh : h < M.horizon) (s : S) (a : A) {t : ℕ} (ht1 : 1 ≤ t)
    {L : ℝ} (hL : 0 < L) (Y mY : ℕ → Ω → ℝ)
    (hmY_meas : ∀ k' < K, StronglyMeasurable[ℱ (actIdx M.horizon k' h)] (mY k'))
    (hmY_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k' < K, ∀ ω, |mY k' ω| ≤ B)
    (hY_meas : ∀ k' < K, StronglyMeasurable[ℱ (epStartIdx M.horizon (k' + 1))] (Y k'))
    (hY_int : ∀ k' < K, Integrable (Y k') μ)
    (hY_Icc : ∀ k' < K, ∀ᵐ ω ∂μ, Y k' ω ∈ Set.Icc 0 L)
    (hY_ce : ∀ k' < K,
      {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) *
          μ[Y k' | ℱ (actIdx M.horizon k' h)] =ᵐ[μ]
        {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) * mY k') :
    let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
    μ.real {ω | t ≤ ucbVisitCount tr K h s a ω ∧
        L * Real.sqrt (4 * (M.horizon : ℝ) * ι / (t : ℝ)) <
          |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
            (Y (ucbVisitEp tr h s a i ω) ω - mY (ucbVisitEp tr h s a i ω) ω)|} ≤
      p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)) := by
  classical
  intro ι
  let ℱ' : Filtration ℕ mΩ := epFiltration ℱ M.horizon
  let 𝒢' : ℕ → MeasurableSpace Ω := fun k' ↦ ℱ (actIdx M.horizon k' h)
  have hFG : ∀ k', ℱ' k' ≤ 𝒢' k' := fun k' ↦ by
    simp only [ℱ', 𝒢', epFiltration_apply]
    exact ℱ.mono (epStartIdx_le_actIdx M.horizon k' h)
  have hGF : ∀ k', 𝒢' k' ≤ ℱ' (k' + 1) := fun k' ↦ by
    simp only [ℱ', 𝒢', epFiltration_apply]
    exact ℱ.mono ((actIdx_le_nextIdx M.horizon k' h).trans
      (nextIdx_le_epStartIdx_succ M.horizon k' hh))
  let cCoef : ℕ → Ω → ℝ := fun k' ω ↦
    if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧ ucbVisitCount tr k' h s a ω < t then
      ucbWeight M.horizon t (ucbVisitCount tr k' h s a ω + 1)
    else 0
  let w : ℕ → Ω → ℝ := fun k' ω ↦ cCoef k' ω * L
  let aFn : ℕ → Ω → ℝ := fun k' ω ↦ cCoef k' ω * (0 - mY k' ω)
  let bFn : ℕ → Ω → ℝ := fun k' ω ↦ cCoef k' ω * (L - mY k' ω)
  let D : ℕ → Ω → ℝ := fun k' ω ↦ cCoef k' ω * (Y k' ω - mY k' ω)
  have hc_meas : ∀ k' < K, StronglyMeasurable[𝒢' k'] (cCoef k') := by
    intro k' hk'
    have hs_m : MeasurableSet[𝒢' k'] {ω | tr.state k' h ω = s} :=
      ℱ.mono ((stateIdx_le_agentIdx M.horizon k' h).trans (agentIdx_le_actIdx M.horizon k' h)) _
        (hM.state_meas k' hk' h hh s)
    have ha_m : MeasurableSet[𝒢' k'] {ω | tr.agentAct k' h ω = a} :=
      ℱ.mono (agentIdx_le_actIdx M.horizon k' h) _ (hM.agentAct_meas k' hk' h hh a)
    have heq : cCoef k' = ∑ m ∈ Finset.range t,
        ({ω | tr.state k' h ω = s} ∩ {ω | tr.agentAct k' h ω = a} ∩
          {ω | ucbVisitCount tr k' h s a ω = m}).indicator
          (fun _ ↦ ucbWeight M.horizon t (m + 1)) := by
      ext ω
      simp only [cCoef, Finset.sum_apply, Set.indicator_apply, Set.mem_inter_iff,
        Set.mem_ofPred_eq]
      by_cases hp : tr.state k' h ω = s ∧ tr.agentAct k' h ω = a ∧ ucbVisitCount tr k' h s a ω < t
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hp hn)]
        symm
        rw [Finset.sum_eq_single (ucbVisitCount tr k' h s a ω)]
        · simp [hp.1, hp.2.1]
        · intro m _ hm
          simp [hm.symm]
        · intro hnot
          exact absurd (Finset.mem_range.mpr hp.2.2) hnot
      · rw [ite_eq_right_iff.mpr (fun hpos ↦ absurd hpos hp)]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ ?_
        have hmt : m < t := Finset.mem_range.mp hm
        split_ifs with hmatch
        · exact absurd ⟨hmatch.1.1, hmatch.1.2, hmatch.2 ▸ hmt⟩ hp
        · rfl
    rw [heq]
    refine Finset.stronglyMeasurable_sum _ fun m _ ↦ stronglyMeasurable_const.indicator ?_
    have hN_m : MeasurableSet[𝒢' k'] {ω | ucbVisitCount tr k' h s a ω = m} :=
      ℱ.mono (epStartIdx_le_actIdx M.horizon k' h) _
        (hM.measurableSet_ucbVisitCount_eq hk'.le hh s a m)
    exact (hs_m.inter ha_m).inter hN_m
  have hc_nn : ∀ k' ω, 0 ≤ cCoef k' ω := by
    intro k' ω
    dsimp only [cCoef]
    split_ifs
    · exact ucbWeight_nonneg M.horizon t _
    · exact le_rfl
  have hc_le_one : ∀ k' ω, cCoef k' ω ≤ 1 := by
    intro k' ω
    dsimp only [cCoef]
    split_ifs with hp
    · exact ucbWeight_le_one M.horizon (Nat.succ_pos _) hp.2.2
    · exact zero_le_one
  obtain ⟨B, hB_nn, hB⟩ := hmY_bdd
  have hw_meas : ∀ k' < K, StronglyMeasurable[𝒢' k'] (w k') := fun k' hk' ↦
    (hc_meas k' hk').mul_const L
  have hw_nn : ∀ k' < K, ∀ᵐ ω ∂μ, 0 ≤ w k' ω := fun k' _ ↦
    ae_of_all _ fun ω ↦ mul_nonneg (hc_nn k' ω) hL.le
  have ha_meas : ∀ k' < K, StronglyMeasurable[𝒢' k'] (aFn k') := fun k' hk' ↦
    (hc_meas k' hk').mul (stronglyMeasurable_const.sub (hmY_meas k' hk'))
  have hb_meas : ∀ k' < K, StronglyMeasurable[𝒢' k'] (bFn k') := fun k' hk' ↦
    (hc_meas k' hk').mul (stronglyMeasurable_const.sub (hmY_meas k' hk'))
  have hD_meas : ∀ k' < K, StronglyMeasurable[ℱ' (k' + 1)] (D k') := fun k' hk' ↦
    ((hc_meas k' hk').mono (hGF k')).mul
      (((hY_meas k' hk').mono
          (le_of_eq (epFiltration_apply ℱ M.horizon (k' + 1)).symm)).sub
        ((hmY_meas k' hk').mono (hGF k')))
  have hcY_int : ∀ k' < K, Integrable (cCoef k' * Y k') μ := by
    intro k' hk'
    refine Integrable.of_bound
      ((((hc_meas k' hk').mono (ℱ.le _)).mul
        ((hY_meas k' hk').mono (ℱ.le _))).aestronglyMeasurable) L ?_
    filter_upwards [hY_Icc k' hk'] with ω hω
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn k' ω),
      abs_of_nonneg hω.1]
    exact (mul_le_mul_of_nonneg_right (hc_le_one k' ω) hω.1).trans (by linarith [hω.2])
  have hcmY_int : ∀ k' < K, Integrable (cCoef k' * mY k') μ := by
    intro k' hk'
    refine Integrable.of_bound
      ((((hc_meas k' hk').mono (ℱ.le _)).mul
        ((hmY_meas k' hk').mono (ℱ.le _))).aestronglyMeasurable) B (ae_of_all _ fun ω ↦ ?_)
    rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hc_nn k' ω)]
    exact (mul_le_mul_of_nonneg_right (hc_le_one k' ω) (abs_nonneg _)).trans
      (by simpa using hB k' hk' ω)
  have hD_int : ∀ k' < K, Integrable (D k') μ := by
    intro k' hk'
    have hEq : D k' = cCoef k' * Y k' - cCoef k' * mY k' := by
      ext ω; simp only [D, Pi.sub_apply, Pi.mul_apply]; ring
    rw [hEq]
    exact (hcY_int k' hk').sub (hcmY_int k' hk')
  have hD_mean : ∀ k' < K, μ[D k' | 𝒢' k'] =ᵐ[μ] 0 := by
    intro k' hk'
    have hEq : D k' = cCoef k' * Y k' - cCoef k' * mY k' := by
      ext ω; simp only [D, Pi.sub_apply, Pi.mul_apply]; ring
    rw [hEq]
    have hsub := condExp_sub (hcY_int k' hk') (hcmY_int k' hk') (𝒢' k')
    have hpull := condExp_mul_of_stronglyMeasurable_left (hc_meas k' hk')
      (hcY_int k' hk') (hY_int k' hk')
    have hcm_ce : μ[cCoef k' * mY k' | 𝒢' k'] = cCoef k' * mY k' :=
      condExp_of_stronglyMeasurable (ℱ.le _) ((hc_meas k' hk').mul (hmY_meas k' hk'))
        (hcmY_int k' hk')
    have hfac : ∀ ω, cCoef k' ω =
        cCoef k' ω * {ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω
      dsimp only [cCoef]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with h1 h2
      · simp
      · exact absurd h1.1 h2
      · simp
      · simp
    filter_upwards [hsub, hpull, hY_ce k' hk'] with ω hs hp hce
    rw [hs, Pi.sub_apply, hp, Pi.mul_apply, hcm_ce, Pi.mul_apply, Pi.zero_apply]
    have hce' := congrArg (fun x ↦ cCoef k' ω * x) hce
    simp only [Pi.mul_apply] at hce'
    have hl : cCoef k' ω * ({ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω *
        μ[Y k' | 𝒢' k'] ω) = cCoef k' ω * μ[Y k' | 𝒢' k'] ω := by
      calc cCoef k' ω * ({ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω *
              μ[Y k' | 𝒢' k'] ω)
          = (cCoef k' ω * {ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              μ[Y k' | 𝒢' k'] ω := by ring
        _ = cCoef k' ω * μ[Y k' | 𝒢' k'] ω := by rw [← hfac ω]
    have hr : cCoef k' ω * ({ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω *
        mY k' ω) = cCoef k' ω * mY k' ω := by
      calc cCoef k' ω * ({ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω * mY k' ω)
          = (cCoef k' ω * {ω' | tr.state k' h ω' = s}.indicator (fun _ ↦ (1 : ℝ)) ω) *
              mY k' ω := by ring
        _ = cCoef k' ω * mY k' ω := by rw [← hfac ω]
    rw [hl, hr] at hce'
    linarith
  have hD_Icc : ∀ k' < K, ∀ᵐ ω ∂μ, D k' ω ∈ Set.Icc (aFn k' ω) (bFn k' ω) := by
    intro k' hk'
    filter_upwards [hY_Icc k' hk'] with ω hω
    refine ⟨mul_le_mul_of_nonneg_left (by linarith [hω.1]) (hc_nn k' ω),
      mul_le_mul_of_nonneg_left (by linarith [hω.2]) (hc_nn k' ω)⟩
  have hwidth : ∀ k' < K, ∀ᵐ ω ∂μ, bFn k' ω - aFn k' ω ≤ w k' ω := by
    intro k' _
    refine ae_of_all _ fun ω ↦ ?_
    dsimp only [bFn, aFn, w]
    linarith
  let V : ℝ := L ^ 2 * (2 * (M.horizon : ℝ) / (t : ℝ))
  have hV : 0 < V := by positivity
  have hsumV : ∀ᵐ ω ∂μ, ∑ k' ∈ Finset.range K, w k' ω ^ 2 ≤ V := by
    refine ae_of_all _ fun ω ↦ ?_
    have hsq_eq : ∑ k' ∈ Finset.range K, w k' ω ^ 2 =
        L ^ 2 * ∑ k' ∈ Finset.range K, cCoef k' ω ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      dsimp only [w]
      ring
    rw [hsq_eq]
    exact mul_le_mul_of_nonneg_left
      (sum_ucbWeight_active_sq_le tr hH ht1 s a ω) (sq_nonneg L)
  let η : ℝ := L * Real.sqrt (4 * (M.horizon : ℝ) * ι / (t : ℝ))
  have hη : 0 ≤ η := mul_nonneg hL.le (Real.sqrt_nonneg _)
  have hAz := measureReal_abs_sum_range_ge_le_of_predictable_Icc hFG hGF hw_meas hw_nn ha_meas
    hb_meas hD_meas hD_int hD_mean hD_Icc hwidth hV hsumV hη
  have hsub :
      {ω | t ≤ ucbVisitCount tr K h s a ω ∧
          η < |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
            (Y (ucbVisitEp tr h s a i ω) ω - mY (ucbVisitEp tr h s a i ω) ω)|} ⊆
        {ω | η ≤ |∑ k' ∈ Finset.range K, D k' ω|} := by
    intro ω ⟨htK, hlt⟩
    simp only [Set.mem_ofPred_eq] at hlt ⊢
    have hsum_eq : ∑ k' ∈ Finset.range K, D k' ω =
        ∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
          (Y (ucbVisitEp tr h s a i ω) ω - mY (ucbVisitEp tr h s a i ω) ω) :=
      sum_range_active_eq_sum_Icc tr s a ω htK (fun k' ↦ Y k' ω - mY k' ω)
    rw [hsum_eq]
    exact hlt.le
  have hι_nn : 0 ≤ ι := (lcbIota_pos Fintype.card_pos Fintype.card_pos hK hH hp).le
  have hexp_eq : -2 * η ^ 2 / V = -4 * ι := by
    have hsq : Real.sqrt (4 * (M.horizon : ℝ) * ι / (t : ℝ)) ^ 2 =
        4 * (M.horizon : ℝ) * ι / (t : ℝ) := Real.sq_sqrt (by positivity)
    dsimp only [η, V]
    rw [mul_pow, hsq]
    have ht_ne : (t : ℝ) ≠ 0 := by positivity
    have hH_ne : (M.horizon : ℝ) ≠ 0 := by positivity
    field_simp [hL.ne', ht_ne, hH_ne]
  refine (measureReal_mono hsub (measure_ne_top μ _)).trans (hAz.trans ?_)
  rw [hexp_eq]
  exact two_mul_exp_neg_four_lcbIota_le Fintype.card_pos Fintype.card_pos hK hH hp

/-- High-probability bound for `ucbEventE1` (`RL_action_attack_final.tex:828-834`):
`P((ucbEventE1)ᶜ) ≤ p`. -/
theorem IsPoisonedExecution.measureReal_compl_ucbEventE1_le {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (hM_bdd : IsBoundedReward M)
    (πDag : DetPolicy S A) (hH : 0 < M.horizon) (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ.real (ucbEventE1 M tr πDag p K)ᶜ ≤ p := by
  classical
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  let idxSet : Finset (ℕ × S × A × ℕ) :=
    Finset.range M.horizon ×ˢ (Finset.univ : Finset S) ×ˢ
      (Finset.univ : Finset A) ×ˢ Finset.Icc 1 K
  let bad : ℕ × S × A × ℕ → Set Ω := fun x ↦
    let ⟨h, s, a, t⟩ := x
    {ω | t ≤ ucbVisitCount tr K h s a ω ∧
      ((M.horizon - 1 - h : ℕ) : ℝ) * Real.sqrt (4 * (M.horizon : ℝ) * ι / (t : ℝ)) <
        |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
          (detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) -
            expectedNextVal M (detValue M πDag (h + 1)) h s
              (tr.envAct (ucbVisitEp tr h s a i ω) h ω))|}
  have hsub : (ucbEventE1 M tr πDag p K)ᶜ ⊆ ⋃ x ∈ idxSet, bad x := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_ucbEventE1_iff, not_forall, not_le] at hω
    obtain ⟨k, hk, h, hh, s, a, ht, hgt⟩ := hω
    have htK : ucbVisitCount tr k h s a ω ≤ ucbVisitCount tr K h s a ω :=
      ucbVisitCount_mono tr hk h s a ω
    have hleK : ucbVisitCount tr k h s a ω ≤ K := by
      rw [ucbVisitCount_def]
      calc ∑ k' ∈ Finset.range k,
              (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then 1 else 0)
          ≤ ∑ _ ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = k := by simp
        _ ≤ K := hk
    refine Set.mem_iUnion₂.mpr ⟨(h, s, a, ucbVisitCount tr k h s a ω), ?_, htK, hgt⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨ht, hleK⟩⟩⟩⟩
  have hterm : ∀ x ∈ idxSet,
      μ.real (bad x) ≤
        p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)) := by
    rintro ⟨h, s, a, t⟩ hx
    have hh : h < M.horizon := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have ht1 : 1 ≤ t :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hx).2).2).2).1
    by_cases hlast : h + 1 < M.horizon
    · have hL : (0 : ℝ) < ((M.horizon - 1 - h : ℕ) : ℝ) := by
        have : 0 < M.horizon - 1 - h := by omega
        exact_mod_cast this
      let Y : ℕ → Ω → ℝ := fun k' ω ↦ detValue M πDag (h + 1) (tr.state k' (h + 1) ω)
      let mY : ℕ → Ω → ℝ := fun k' ω ↦
        expectedNextVal M (detValue M πDag (h + 1)) h s (tr.envAct k' h ω)
      have hmY_meas : ∀ k' < K, StronglyMeasurable[ℱ (actIdx M.horizon k' h)] (mY k') :=
        fun k' hk' ↦ stronglyMeasurable_comp_of_finite (hM.envAct_meas k' hk' h hh)
          (fun u ↦ expectedNextVal M (detValue M πDag (h + 1)) h s u)
      have hmY_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k' < K, ∀ ω, |mY k' ω| ≤ B := by
        refine ⟨∑ u : A, |expectedNextVal M (detValue M πDag (h + 1)) h s u|,
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
          fun k' _ ω ↦ Finset.single_le_sum (f := fun u : A ↦
            |expectedNextVal M (detValue M πDag (h + 1)) h s u|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)⟩
      have hY_meas : ∀ k' < K,
          StronglyMeasurable[ℱ (epStartIdx M.horizon (k' + 1))] (Y k') := fun k' hk' ↦ by
        refine (stronglyMeasurable_comp_of_finite (hM.nextState_meas k' hk' h hh)
          (detValue M πDag (h + 1))).mono ?_
        exact ℱ.mono (nextIdx_le_epStartIdx_succ M.horizon k' hh)
      have hY_Icc : ∀ k' < K, ∀ᵐ ω ∂μ,
          Y k' ω ∈ Set.Icc 0 ((M.horizon - 1 - h : ℕ) : ℝ) := fun k' _ ↦ by
        refine ae_of_all _ fun ω ↦ ?_
        have hmem := detValue_mem_Icc_of_isBoundedReward hM_bdd πDag (h + 1)
          (tr.state k' (h + 1) ω)
        rwa [show M.horizon - (h + 1) = M.horizon - 1 - h by omega] at hmem
      have hY_int : ∀ k' < K, Integrable (Y k') μ := fun k' hk' ↦ by
        refine Integrable.of_bound ((hY_meas k' hk').mono (ℱ.le _)).aestronglyMeasurable
          ((M.horizon - 1 - h : ℕ) : ℝ) ?_
        filter_upwards [hY_Icc k' hk'] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
        exact hω.2
      have hY_ce : ∀ k' < K,
          {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) *
              μ[Y k' | ℱ (actIdx M.horizon k' h)] =ᵐ[μ]
            {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) * mY k' := by
        intro k' hk'
        let mA := ℱ (actIdx M.horizon k' h)
        have hnext_int : ∀ s' : S,
            Integrable (fun ω ↦
              {ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
                detValue M πDag (h + 1) s') μ := fun s' ↦ by
          refine Integrable.of_bound
            (((stronglyMeasurable_const.indicator
              (hM.nextState_meas k' hk' h hh s')).mono (ℱ.le _)).mul_const
                _).aestronglyMeasurable |detValue M πDag (h + 1) s'| (ae_of_all _ fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |{ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω| ≤ 1 := by
            simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
          nlinarith [abs_nonneg (detValue M πDag (h + 1) s')]
        have hsum_eq : Y k' = ∑ s' : S, fun ω ↦
            {ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
              detValue M πDag (h + 1) s' := by
          ext ω
          simp only [Y, Finset.sum_apply, Set.indicator_apply, Set.mem_ofPred_eq]
          rw [Finset.sum_eq_single (tr.state k' (h + 1) ω)]
          · simp
          · intro s' _ hne; simp [hne.symm]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        have hsum_ce := condExp_finsetSum (s := (Finset.univ : Finset S)) (m := mA) (μ := μ)
          fun s' _ ↦ hnext_int s'
        have hterm_ce : ∀ s' : S,
            μ[fun ω ↦ {ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
                detValue M πDag (h + 1) s' | mA] =ᵐ[μ]
              fun ω ↦ (M.transition h (tr.state k' h ω) (tr.envAct k' h ω) s').toReal *
                detValue M πDag (h + 1) s' := fun s' ↦ by
          have hmul :
              μ[fun ω ↦ {ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω *
                  detValue M πDag (h + 1) s' | mA] =ᵐ[μ]
                μ[{ω' | tr.state k' (h + 1) ω' = s'}.indicator (fun _ ↦ (1 : ℝ)) | mA] *
                  fun _ ↦ detValue M πDag (h + 1) s' :=
            condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_const (hnext_int s')
              ((integrable_const (1 : ℝ)).indicator
                ((ℱ.le _) _ (hM.nextState_meas k' hk' h hh s')))
          filter_upwards [hmul, hM.nextState_condExp k' hk' h hh s'] with ω hm hns
          rw [hm, Pi.mul_apply, hns]
        have hall : ∀ᵐ ω ∂μ, ∀ s' ∈ (Finset.univ : Finset S),
            μ[fun ω' ↦ {ω'' | tr.state k' (h + 1) ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' *
                detValue M πDag (h + 1) s' | mA] ω =
              (M.transition h (tr.state k' h ω) (tr.envAct k' h ω) s').toReal *
                detValue M πDag (h + 1) s' :=
          (ae_ball_iff (Finset.countable_toSet _)).mpr fun s' _ ↦ hterm_ce s'
        filter_upwards [hsum_ce, hall] with ω hsc hω
        rw [Pi.mul_apply, Pi.mul_apply, hsum_eq, hsc, Finset.sum_apply]
        have hce_val :
            ∑ s' : S, μ[fun ω' ↦
                {ω'' | tr.state k' (h + 1) ω'' = s'}.indicator (fun _ ↦ (1 : ℝ)) ω' *
                  detValue M πDag (h + 1) s' | mA] ω =
              expectedNextVal M (detValue M πDag (h + 1)) h
                (tr.state k' h ω) (tr.envAct k' h ω) := by
          rw [expectedNextVal_def]
          exact Finset.sum_congr rfl fun s' _ ↦ hω s' (Finset.mem_univ s')
        rw [hce_val]
        simp only [Set.indicator_apply, Set.mem_ofPred_eq]
        split_ifs with hs
        · simp [mY, hs]
        · simp
      exact measureReal_ucbWeighted_martingale_le hM hH hK hp hh s a ht1 hL Y mY hmY_meas
        hmY_bdd hY_meas hY_int hY_Icc hY_ce
    · have hge : M.horizon ≤ h + 1 := Nat.le_of_not_lt hlast
      have hsub0 : M.horizon - 1 - h = 0 := by omega
      have hempty : bad (h, s, a, t) = ∅ := by
        ext ω
        simp only [bad, Set.mem_empty_iff_false, iff_false, not_and, not_lt, Set.mem_ofPred_eq]
        intro _
        have hsum0 :
            ∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
              (detValue M πDag (h + 1) (tr.state (ucbVisitEp tr h s a i ω) (h + 1) ω) -
                expectedNextVal M (detValue M πDag (h + 1)) h s
                  (tr.envAct (ucbVisitEp tr h s a i ω) h ω)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [detValue_of_le M πDag hge, expectedNextVal_def]
        rw [hsum0, abs_zero, hsub0, Nat.cast_zero, zero_mul]
      rw [hempty, measureReal_empty]
      have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
          ((K * M.horizon : ℕ) : ℝ) := by
        have h1 : 0 < Fintype.card S * Fintype.card A * (K * M.horizon) :=
          Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (Nat.mul_pos hK hH)
        exact_mod_cast h1
      exact div_nonneg hp.1.le hN_pos.le
  have hcard : (idxSet.card : ℝ) =
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ) := by
    simp only [idxSet, Finset.card_product, Finset.card_range, Finset.card_univ, Nat.card_Icc]
    have hsub1 : K + 1 - 1 = K := by omega
    rw [hsub1]
    push_cast
    ring
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
      ((K * M.horizon : ℕ) : ℝ) := by
    have h1 : 0 < Fintype.card S * Fintype.card A * (K * M.horizon) :=
      Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (Nat.mul_pos hK hH)
    exact_mod_cast h1
  have hN_ne := hN_pos.ne'
  calc μ.real (ucbEventE1 M tr πDag p K)ᶜ
      ≤ μ.real (⋃ x ∈ idxSet, bad x) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ x ∈ idxSet, μ.real (bad x) := measureReal_biUnion_finset_le idxSet bad
    _ ≤ ∑ _ ∈ idxSet,
          p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) *
          (p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = p := by rw [hcard]; field_simp [hN_ne]

/-- High-probability bound for `ucbEventE2` (`RL_action_attack_final.tex:836-839`):
`P((ucbEventE2)ᶜ) ≤ p`. -/
theorem IsPoisonedExecution.measureReal_compl_ucbEventE2_le {Ω S A : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A] {mΩ : MeasurableSpace Ω}
    {M : EpisodicMDP S A} {μ : Measure Ω} {ℱ : Filtration ℕ mΩ} {K : ℕ}
    {tr : EpisodicRollout Ω S A} [IsProbabilityMeasure μ]
    (hM : IsPoisonedExecution M μ ℱ K tr) (hM_bdd : IsBoundedReward M)
    (hH : 0 < M.horizon) (hK : 0 < K) {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    μ.real (ucbEventE2 M tr p K)ᶜ ≤ p := by
  classical
  let ι := lcbIota (Fintype.card S) (Fintype.card A) K M.horizon p
  let idxSet : Finset (ℕ × S × A × ℕ) :=
    Finset.range M.horizon ×ˢ (Finset.univ : Finset S) ×ˢ
      (Finset.univ : Finset A) ×ˢ Finset.Icc 1 K
  let bad : ℕ × S × A × ℕ → Set Ω := fun x ↦
    let ⟨h, s, a, t⟩ := x
    {ω | t ≤ ucbVisitCount tr K h s a ω ∧
      Real.sqrt (4 * (M.horizon : ℝ) * ι / (t : ℝ)) <
        |∑ i ∈ Finset.Icc 1 t, ucbWeight M.horizon t i *
          (tr.reward (ucbVisitEp tr h s a i ω) h ω -
            M.rewardMean h s (tr.envAct (ucbVisitEp tr h s a i ω) h ω))|}
  have hsub : (ucbEventE2 M tr p K)ᶜ ⊆ ⋃ x ∈ idxSet, bad x := by
    intro ω hω
    simp only [Set.mem_compl_iff, mem_ucbEventE2_iff, not_forall, not_le] at hω
    obtain ⟨k, hk, h, hh, s, a, ht, hgt⟩ := hω
    have htK : ucbVisitCount tr k h s a ω ≤ ucbVisitCount tr K h s a ω :=
      ucbVisitCount_mono tr hk h s a ω
    have hleK : ucbVisitCount tr k h s a ω ≤ K := by
      rw [ucbVisitCount_def]
      calc ∑ k' ∈ Finset.range k,
              (if tr.state k' h ω = s ∧ tr.agentAct k' h ω = a then 1 else 0)
          ≤ ∑ _ ∈ Finset.range k, 1 := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = k := by simp
        _ ≤ K := hk
    refine Set.mem_iUnion₂.mpr ⟨(h, s, a, ucbVisitCount tr k h s a ω), ?_, htK, hgt⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hh,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mpr ⟨ht, hleK⟩⟩⟩⟩
  have hterm : ∀ x ∈ idxSet,
      μ.real (bad x) ≤
        p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)) := by
    rintro ⟨h, s, a, t⟩ hx
    have hh : h < M.horizon := Finset.mem_range.mp (Finset.mem_product.mp hx).1
    have ht1 : 1 ≤ t :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_product.mp hx).2).2).2).1
    let Y : ℕ → Ω → ℝ := fun k' ω ↦ tr.reward k' h ω
    let mY : ℕ → Ω → ℝ := fun k' ω ↦ M.rewardMean h s (tr.envAct k' h ω)
    have hmY_meas : ∀ k' < K, StronglyMeasurable[ℱ (actIdx M.horizon k' h)] (mY k') :=
      fun k' hk' ↦ stronglyMeasurable_comp_of_finite (hM.envAct_meas k' hk' h hh)
        (fun u ↦ M.rewardMean h s u)
    have hmY_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ k' < K, ∀ ω, |mY k' ω| ≤ B :=
      ⟨1, zero_le_one, fun k' _ ω ↦ abs_le.mpr
        ⟨by linarith [(isBoundedReward_iff.mp hM_bdd h hh s (tr.envAct k' h ω)).1],
          (isBoundedReward_iff.mp hM_bdd h hh s (tr.envAct k' h ω)).2⟩⟩
    have hY_meas : ∀ k' < K,
        StronglyMeasurable[ℱ (epStartIdx M.horizon (k' + 1))] (Y k') := fun k' hk' ↦
      (hM.reward_meas k' hk' h hh).mono (ℱ.mono (nextIdx_le_epStartIdx_succ M.horizon k' hh))
    have hY_int : ∀ k' < K, Integrable (Y k') μ := fun k' hk' ↦ hM.reward_integrable hk' hh
    have hY_Icc : ∀ k' < K, ∀ᵐ ω ∂μ, Y k' ω ∈ Set.Icc (0 : ℝ) 1 :=
      fun k' hk' ↦ hM.reward_mem_Icc k' hk' h hh
    have hY_ce : ∀ k' < K,
        {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) *
            μ[Y k' | ℱ (actIdx M.horizon k' h)] =ᵐ[μ]
          {ω | tr.state k' h ω = s}.indicator (fun _ ↦ (1 : ℝ)) * mY k' := by
      intro k' hk'
      filter_upwards [hM.reward_condExp k' hk' h hh] with ω hce
      rw [Pi.mul_apply, Pi.mul_apply, hce]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs with hs
      · simp [mY, hs]
      · simp
    have hbound := measureReal_ucbWeighted_martingale_le hM hH hK hp hh s a ht1 zero_lt_one Y mY
      hmY_meas hmY_bdd hY_meas hY_int hY_Icc hY_ce
    simpa only [one_mul] using hbound
  have hcard : (idxSet.card : ℝ) =
      (Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ) := by
    simp only [idxSet, Finset.card_product, Finset.card_range, Finset.card_univ, Nat.card_Icc]
    have hsub1 : K + 1 - 1 = K := by omega
    rw [hsub1]
    push_cast
    ring
  have hN_pos : (0 : ℝ) < (Fintype.card S : ℝ) * (Fintype.card A : ℝ) *
      ((K * M.horizon : ℕ) : ℝ) := by
    have h1 : 0 < Fintype.card S * Fintype.card A * (K * M.horizon) :=
      Nat.mul_pos (Nat.mul_pos Fintype.card_pos Fintype.card_pos) (Nat.mul_pos hK hH)
    exact_mod_cast h1
  have hN_ne := hN_pos.ne'
  calc μ.real (ucbEventE2 M tr p K)ᶜ
      ≤ μ.real (⋃ x ∈ idxSet, bad x) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ x ∈ idxSet, μ.real (bad x) := measureReal_biUnion_finset_le idxSet bad
    _ ≤ ∑ _ ∈ idxSet,
          p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (idxSet.card : ℝ) *
          (p / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ) * ((K * M.horizon : ℕ) : ℝ))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = p := by rw [hcard]; field_simp [hN_ne]

end ConcentrationEvents

end Papers.arxiv_2110_04471
