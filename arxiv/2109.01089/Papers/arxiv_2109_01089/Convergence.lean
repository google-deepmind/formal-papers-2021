module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Ye, Caleb Wan, Samy Wu Fung,
   "Adaptive Uncertainty-Weighted ADMM for Distributed Optimization", arXiv:2109.01089v3,
   https://arxiv.org/abs/2109.01089. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.AugmentedLagrangian.AdaptiveConsensus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2109_01089.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# AUQ-ADMM Weight Contraction and Ergodic Convergence Proofs

Complete proofs of the restriction-interval contraction properties, Lemma 4.1, Lemma A.1,
Theorem A.1, and Theorem 4.1 of Jianping Ye, Caleb Wan, and Samy Wu Fung,
*Adaptive Uncertainty-Weighted ADMM for Distributed Optimization* (`arXiv:2109.01089v3`,
`mainJANO_revised.tex`), formalized under standard Lean axioms.

## Main declarations

- **Algorithm 1 interval contraction (`§3.1` & Appendix A)**:
  `Papers.arxiv_2109_01089.intervalUpper_div_lower`,
  `Papers.arxiv_2109_01089.intervalUpper_eq_add_div_sq`,
  `Papers.arxiv_2109_01089.intervalLower_le_intervalUpper`,
  `Papers.arxiv_2109_01089.intervalUpper_antitone`,
  `Papers.arxiv_2109_01089.tendsto_intervalUpper`.
- **Lemma 4.1**:
  `Papers.arxiv_2109_01089.weightGrowthCoeff_eq_div_sq`,
  `Papers.arxiv_2109_01089.weightGrowthCoeff_pos`,
  `Papers.arxiv_2109_01089.weightGrowthCoeff_nonneg`,
  `Papers.arxiv_2109_01089.summable_weightGrowthCoeff`,
  `Papers.arxiv_2109_01089.isAUQWeightSeq_auqWeightSeq`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.tendsto_a₁`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.weight_growth`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.inv_weight_growth`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.posSemidef_weight_sub`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.posSemidef_inv_weight_sub`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.diagWeightNormSq_le`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.invDiagWeightNormSq_le`,
  `Papers.arxiv_2109_01089.auqWeightSeq_posSemidef_weight_sub`,
  `Papers.arxiv_2109_01089.auqWeightSeq_posSemidef_inv_weight_sub`.
- **Lemma A.1, Theorem A.1, and Theorem 4.1 (`§4` & Appendix A)**:
  `Papers.arxiv_2109_01089.auqConvergenceConst`,
  `Papers.arxiv_2109_01089.multipliable_one_add_weightGrowthCoeff`,
  `Papers.arxiv_2109_01089.IsAUQWeightSeq.metricSeminormSq_sub_le`,
  `Papers.arxiv_2109_01089.summable_auq_step_diff`,
  `Papers.arxiv_2109_01089.tendsto_auq_step_diff_zero`,
  `Papers.arxiv_2109_01089.auq_ergodic_convergence_rate`,
  `Papers.arxiv_2109_01089.tendsto_auqWeightSeq_step_diff_zero`,
  `Papers.arxiv_2109_01089.auqWeightSeq_ergodic_convergence_rate`.

## Source correspondence

Anchored to `mainJANO_revised.tex` (`arXiv:2109.01089v3`):

- Algorithm 1 and Appendix A (restriction-interval contraction): `intervalUpper_div_lower`,
  `intervalUpper_eq_add_div_sq`, `intervalLower_le_intervalUpper`, `intervalUpper_antitone`,
  `tendsto_intervalUpper`.
- Lemma 4.1 (Eqs. (4.7)–(4.8) and Appendix A): `weightGrowthCoeff_pos`,
  `summable_weightGrowthCoeff`, `IsAUQWeightSeq.weight_growth`,
  `IsAUQWeightSeq.inv_weight_growth`, `IsAUQWeightSeq.posSemidef_weight_sub`,
  `IsAUQWeightSeq.posSemidef_inv_weight_sub`, `IsAUQWeightSeq.diagWeightNormSq_le`,
  `IsAUQWeightSeq.invDiagWeightNormSq_le`, `auqWeightSeq_posSemidef_weight_sub`,
  `auqWeightSeq_posSemidef_inv_weight_sub`.
- Lemma A.1: `IsAUQWeightSeq.metricSeminormSq_sub_le`.
- Theorem A.1: `summable_auq_step_diff`, `tendsto_auq_step_diff_zero`,
  `tendsto_auqWeightSeq_step_diff_zero`.
- Theorem 4.1 (Eq. (4.9)): `auqConvergenceConst`, `multipliable_one_add_weightGrowthCoeff`,
  `auq_ergodic_convergence_rate`, `auqWeightSeq_ergodic_convergence_rate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01089

open Filter Finset Topology Optimization.ConsensusADMM

/-! ### Algorithm 1 Restriction-Interval Contraction -/

section IntervalContraction

/-- Exact closed-form ratio identity: for every `i ≥ 1` and `a₁ ≠ 0`,
`b_i / a_i = (1 / i²) (b₁ / a₁) + 1 - 1 / i²`. -/
theorem intervalUpper_div_lower {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    intervalUpper a₁ b₁ i / intervalLower a₁ i =
      (1 / ((i : ℝ) ^ 2)) * (b₁ / a₁) + 1 - 1 / ((i : ℝ) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
  rcases m with _ | m'
  · simp
  · have hidx : 1 + (m' + 1) = m' + 2 := by omega
    rw [hidx, show m' + 2 = (m' + 1) + 1 by omega,
      intervalUpper_succ_of_pos a₁ b₁ (by omega : 1 ≤ m' + 1), intervalLower_apply,
      shrinkingFactor_def]
    have hcast : ((m' + 1 : ℕ) : ℝ) + 1 = ((m' + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    field_simp [ha₁]

/-- Closed-form expression `b_i = a₁ + (b₁ - a₁) / i²` for every `i ≥ 1` when `a₁ ≠ 0`. -/
theorem intervalUpper_eq_add_div_sq {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    intervalUpper a₁ b₁ i = a₁ + (b₁ - a₁) / ((i : ℝ) ^ 2) := by
  have hdiv := intervalUpper_div_lower ha₁ b₁ hi
  simp only [intervalLower_apply] at hdiv
  have hi_ne : ((i : ℝ) ^ 2) ≠ 0 := by
    have hipos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hi)
    positivity
  have hmul : intervalUpper a₁ b₁ i =
      ((1 / ((i : ℝ) ^ 2)) * (b₁ / a₁) + 1 - 1 / ((i : ℝ) ^ 2)) * a₁ :=
    (div_eq_iff ha₁).mp hdiv
  rw [hmul]
  field_simp [ha₁, hi_ne]
  ring

/-- Validity of the restriction interval: `a_i ≤ b_i` for all `i ≥ 1` whenever `0 < a₁ ≤ b₁`. -/
theorem intervalLower_le_intervalUpper {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {i : ℕ} (hi : 1 ≤ i) :
    intervalLower a₁ i ≤ intervalUpper a₁ b₁ i := by
  rw [intervalLower_apply, intervalUpper_eq_add_div_sq ha₁.ne' b₁ hi]
  have hnn : 0 ≤ (b₁ - a₁) / ((i : ℝ) ^ 2) := div_nonneg (sub_nonneg.mpr hab) (sq_nonneg _)
  linarith

/-- Monotonicity (shrinking) of the restriction upper bound: for `1 ≤ i ≤ j` and `0 < a₁ ≤ b₁`,
`b_j ≤ b_i`. -/
theorem intervalUpper_antitone {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) :
    intervalUpper a₁ b₁ j ≤ intervalUpper a₁ b₁ i := by
  rw [intervalUpper_eq_add_div_sq ha₁.ne' b₁ hi,
    intervalUpper_eq_add_div_sq ha₁.ne' b₁ (hi.trans hij)]
  have hipos : (0 : ℝ) < (i : ℝ) ^ 2 := by
    have : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hi)
    positivity
  have hsq : (i : ℝ) ^ 2 ≤ (j : ℝ) ^ 2 := by
    have hijR : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    nlinarith
  have hdiv : (b₁ - a₁) / ((j : ℝ) ^ 2) ≤ (b₁ - a₁) / ((i : ℝ) ^ 2) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hipos hsq
  linarith

/-- Asymptotic contraction of the restriction interval: `lim_{i → ∞} b_i = a₁` whenever `a₁ ≠ 0`. -/
theorem tendsto_intervalUpper {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) :
    Tendsto (intervalUpper a₁ b₁) atTop (𝓝 a₁) := by
  have hlim_inv : Tendsto (fun i : ℕ ↦ ((i : ℝ) ^ 2)⁻¹) atTop (𝓝 0) := by
    have hpow : Tendsto (fun i : ℕ ↦ (i : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact tendsto_inv_atTop_zero.comp hpow
  have hlim_rhs : Tendsto (fun i : ℕ ↦ a₁ + (b₁ - a₁) * ((i : ℝ) ^ 2)⁻¹) atTop (𝓝 a₁) := by
    simpa using tendsto_const_nhds.add (hlim_inv.const_mul (b₁ - a₁))
  refine hlim_rhs.congr' (eventually_atTop.mpr ⟨1, fun i hi ↦ ?_⟩)
  rw [intervalUpper_eq_add_div_sq ha₁ b₁ hi, div_eq_mul_inv]

/-- Explicit `p`-series formula for `c^(k)` when `k ≥ 2` and `a₁ ≠ 0`:
`c^(k) = (b₁ / a₁ - 1) / (k - 1)²`. -/
theorem weightGrowthCoeff_eq_div_sq {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    weightGrowthCoeff a₁ b₁ k = (b₁ / a₁ - 1) / (((k - 1 : ℕ) : ℝ) ^ 2) := by
  rw [weightGrowthCoeff_of_gt_one a₁ b₁ (by omega : 1 < k),
    intervalUpper_div_lower ha₁ b₁ (by omega : 1 ≤ k - 1)]
  ring

/-- Strict positivity of `c^(k)` for all `k ≥ 1` when `0 < a₁ < b₁`. -/
theorem weightGrowthCoeff_pos {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ < b₁)
    {k : ℕ} (hk : 1 ≤ k) :
    0 < weightGrowthCoeff a₁ b₁ k := by
  have hratio : 0 < b₁ / a₁ - 1 := sub_pos.mpr ((one_lt_div ha₁).mpr hab)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using hratio
  · rw [weightGrowthCoeff_eq_div_sq ha₁.ne' b₁ hk2]
    have hk_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hratio (sq_pos_of_pos hk_pos)

/-- Nonnegativity of `c^(k)` for all `k ≥ 1` when `0 < a₁ ≤ b₁`. -/
theorem weightGrowthCoeff_nonneg {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ weightGrowthCoeff a₁ b₁ k := by
  have hratio : 0 ≤ b₁ / a₁ - 1 := sub_nonneg.mpr ((one_le_div ha₁).mpr hab)
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa using hratio
  · rw [weightGrowthCoeff_eq_div_sq ha₁.ne' b₁ hk2]
    exact div_nonneg hratio (sq_nonneg _)

/-- Summability `∑_{k=1}^∞ c^(k) < ∞` of the AUQ-ADMM weight-growth sequence whenever `a₁ ≠ 0`. -/
theorem summable_weightGrowthCoeff {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) :
    Summable fun k : ℕ ↦ weightGrowthCoeff a₁ b₁ (k + 1) := by
  rw [← summable_nat_add_iff 1]
  have hp2 : Summable fun m : ℕ ↦ (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    let g2 : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
    have hg2 : Summable g2 := Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact (summable_nat_add_iff 1).mpr hg2
  have hmul : Summable fun m : ℕ ↦ (b₁ / a₁ - 1) * ((1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) :=
    hp2.mul_left (b₁ / a₁ - 1)
  refine hmul.congr fun m ↦ ?_
  rw [show m + 1 + 1 = m + 2 by omega,
    weightGrowthCoeff_eq_div_sq ha₁ b₁ (by omega : 2 ≤ m + 2),
    show m + 2 - 1 = m + 1 by omega]
  ring

end IntervalContraction

/-! ### Lemma 4.1, Lemma A.1, Theorem A.1, and Theorem 4.1 -/

section WeightAndErgodicConvergence

variable {N n r : ℕ}

/-- Every weight sequence constructed by `auqWeightSeq` with `0 < a₁ ≤ b₁` satisfies
`IsAUQWeightSeq a₁ b₁`. -/
theorem isAUQWeightSeq_auqWeightSeq [NeZero n] {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ) :
    IsAUQWeightSeq a₁ b₁ (auqWeightSeq a₁ b₁ V d) := by
  refine ⟨by ext j; simp, fun k hk j idx ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + m = m + 1 by omega, auqWeightSeq_succ]
  exact uqWeightDiag_mem_Icc (intervalLower_le_intervalUpper ha₁ hab (by omega))
    (V (m + 1) j) (d (m + 1) j) idx

/-- Every diagonal entry of an AUQ-ADMM weight sequence with `0 < a₁ ≤ b₁` is strictly positive. -/
theorem IsAUQWeightSeq.pos {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) :
    ∀ k j d, 0 < w k j d := by
  intro k j d
  rcases k with _ | k'
  · rw [hw.zero_eq_one]
    exact lt_of_lt_of_le ha₁ (by simpa using (hw.mem_interval 1 le_rfl j d).1)
  · exact lt_of_lt_of_le ha₁ (by simpa using (hw.mem_interval (k' + 1) (Nat.succ_pos k') j d).1)

/-- Asymptotic convergence of every AUQ-ADMM weight entry `w_j^(k)` to `a₁` as `k → ∞` when
`a₁ ≠ 0`. -/
theorem IsAUQWeightSeq.tendsto_a₁ {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : a₁ ≠ 0) (j : Fin N) (d : Fin n) :
    Tendsto (fun k : ℕ ↦ w k j d) atTop (𝓝 a₁) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds
    (tendsto_intervalUpper ha₁ b₁)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ by simpa using (hw.mem_interval k hk j d).1⟩)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ (hw.mem_interval k hk j d).2⟩)

/-- Forward entrywise weight-growth bound: for all `k ≥ 1`,
`w_{j,d}^(k) ≤ (1 + c^(k)) w_{j,d}^(k-1)` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.weight_growth {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) :
    ∀ k ≥ 1, ∀ j d, w k j d ≤ (1 + weightGrowthCoeff a₁ b₁ k) * w (k - 1) j d := by
  intro k hk j d
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, hw.zero_eq_one, weightGrowthCoeff_one]
    have hw1 : 0 < w 1 j d := hw.pos ha₁ 1 j d
    have hge1 : 1 ≤ b₁ / a₁ := (one_le_div ha₁).mpr hab
    nlinarith
  · have hk1 : 1 ≤ k - 1 := by omega
    have hprev := hw.mem_interval (k - 1) hk1 j d
    have hcur := hw.mem_interval k hk j d
    have hanti : intervalUpper a₁ b₁ k ≤ intervalUpper a₁ b₁ (k - 1) :=
      intervalUpper_antitone ha₁ hab hk1 (by omega)
    rw [weightGrowthCoeff_of_gt_one a₁ b₁ hk2, intervalLower_apply]
    have h1c : 1 + (intervalUpper a₁ b₁ (k - 1) / a₁ - 1) = intervalUpper a₁ b₁ (k - 1) / a₁ := by
      ring
    rw [h1c]
    have ha_le : a₁ ≤ w (k - 1) j d := by simpa using hprev.1
    have hb_le : a₁ ≤ intervalUpper a₁ b₁ (k - 1) := by
      simpa using intervalLower_le_intervalUpper ha₁ hab hk1
    have hb_nn : 0 ≤ intervalUpper a₁ b₁ (k - 1) / a₁ := div_nonneg (ha₁.le.trans hb_le) ha₁.le
    calc w k j d ≤ intervalUpper a₁ b₁ k := hcur.2
      _ ≤ intervalUpper a₁ b₁ (k - 1) := hanti
      _ = (intervalUpper a₁ b₁ (k - 1) / a₁) * a₁ := by field_simp [ha₁.ne']
      _ ≤ (intervalUpper a₁ b₁ (k - 1) / a₁) * w (k - 1) j d :=
          mul_le_mul_of_nonneg_left ha_le hb_nn

/-- Inverse entrywise weight-growth bound: for all `k ≥ 1`,
`(w_{j,d}^(k))⁻¹ ≤ (1 + c^(k)) (w_{j,d}^(k-1))⁻¹` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.inv_weight_growth {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) :
    ∀ k ≥ 1, ∀ j d, (w k j d)⁻¹ ≤ (1 + weightGrowthCoeff a₁ b₁ k) * (w (k - 1) j d)⁻¹ := by
  intro k hk j d
  have hw_cur : 0 < w k j d := hw.pos ha₁ k j d
  have hw_prev : 0 < w (k - 1) j d := hw.pos ha₁ (k - 1) j d
  have hc_nn : 0 ≤ weightGrowthCoeff a₁ b₁ k := weightGrowthCoeff_nonneg ha₁ hab hk
  suffices hrev : w (k - 1) j d ≤ (1 + weightGrowthCoeff a₁ b₁ k) * w k j d by
    have hdiv : (w k j d)⁻¹ ≤ (1 + weightGrowthCoeff a₁ b₁ k) / w (k - 1) j d := by
      rw [inv_eq_one_div, div_le_div_iff₀ hw_cur hw_prev]
      linarith
    simpa [div_eq_mul_inv] using hdiv
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [Nat.sub_self, hw.zero_eq_one]
    nlinarith
  · have hk1 : 1 ≤ k - 1 := by omega
    have hprev := hw.mem_interval (k - 1) hk1 j d
    have hcur := hw.mem_interval k hk j d
    rw [weightGrowthCoeff_of_gt_one a₁ b₁ hk2, intervalLower_apply]
    have h1c : 1 + (intervalUpper a₁ b₁ (k - 1) / a₁ - 1) = intervalUpper a₁ b₁ (k - 1) / a₁ := by
      ring
    rw [h1c]
    have ha_le : a₁ ≤ w k j d := by simpa using hcur.1
    have hb_le : a₁ ≤ intervalUpper a₁ b₁ (k - 1) := by
      simpa using intervalLower_le_intervalUpper ha₁ hab hk1
    have hb_nn : 0 ≤ intervalUpper a₁ b₁ (k - 1) / a₁ := div_nonneg (ha₁.le.trans hb_le) ha₁.le
    calc w (k - 1) j d ≤ intervalUpper a₁ b₁ (k - 1) := hprev.2
      _ = (intervalUpper a₁ b₁ (k - 1) / a₁) * a₁ := by field_simp [ha₁.ne']
      _ ≤ (intervalUpper a₁ b₁ (k - 1) / a₁) * w k j d :=
          mul_le_mul_of_nonneg_left ha_le hb_nn

/-- Loewner positive-semidefinite matrix inequality `W^(k) ≼ (1 + c^(k)) W^(k-1)` for all
`k ≥ 1` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.posSemidef_weight_sub {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) :
    (((1 + weightGrowthCoeff a₁ b₁ k) • blockWeightMatrix (w (k - 1))) -
      blockWeightMatrix (w k)).PosSemidef := by
  have hdiag : ((1 + weightGrowthCoeff a₁ b₁ k) • blockWeightMatrix (w (k - 1))) -
      blockWeightMatrix (w k) =
      Matrix.diagonal (fun p : Fin N × Fin n ↦
        (1 + weightGrowthCoeff a₁ b₁ k) * w (k - 1) p.1 p.2 - w k p.1 p.2) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, blockWeightMatrix_def,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun p ↦ sub_nonneg.mpr (hw.weight_growth ha₁ hab k hk p.1 p.2)

/-- Loewner positive-semidefinite matrix inequality `(W^(k))⁻¹ ≼ (1 + c^(k)) (W^(k-1))⁻¹` for all
`k ≥ 1` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.posSemidef_inv_weight_sub {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) :
    (((1 + weightGrowthCoeff a₁ b₁ k) • invBlockWeightMatrix (w (k - 1))) -
      invBlockWeightMatrix (w k)).PosSemidef := by
  have hdiag : ((1 + weightGrowthCoeff a₁ b₁ k) • invBlockWeightMatrix (w (k - 1))) -
      invBlockWeightMatrix (w k) =
      Matrix.diagonal (fun p : Fin N × Fin n ↦
        (1 + weightGrowthCoeff a₁ b₁ k) * (w (k - 1) p.1 p.2)⁻¹ - (w k p.1 p.2)⁻¹) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, invBlockWeightMatrix_def,
      Matrix.diagonal_apply]
    split_ifs <;> ring
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun p ↦
    sub_nonneg.mpr (hw.inv_weight_growth ha₁ hab k hk p.1 p.2)

/-- Direct Loewner bound `W^(k) ≼ (1 + c^(k)) W^(k-1)` for the concrete low-rank weight sequence
`auqWeightSeq a₁ b₁ V d`. -/
theorem auqWeightSeq_posSemidef_weight_sub [NeZero n] {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (((1 + weightGrowthCoeff a₁ b₁ k) • blockWeightMatrix (auqWeightSeq a₁ b₁ V d (k - 1))) -
      blockWeightMatrix (auqWeightSeq a₁ b₁ V d k)).PosSemidef := by
  exact (isAUQWeightSeq_auqWeightSeq ha₁ hab V d).posSemidef_weight_sub ha₁ hab hk

/-- Direct Loewner bound `(W^(k))⁻¹ ≼ (1 + c^(k)) (W^(k-1))⁻¹` for the concrete low-rank weight
sequence `auqWeightSeq a₁ b₁ V d`. -/
theorem auqWeightSeq_posSemidef_inv_weight_sub [NeZero n] {a₁ b₁ : ℝ}
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    (V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ) (d : ℕ → Fin N → Fin r → ℝ)
    {k : ℕ} (hk : 1 ≤ k) :
    (((1 + weightGrowthCoeff a₁ b₁ k) • invBlockWeightMatrix (auqWeightSeq a₁ b₁ V d (k - 1))) -
      invBlockWeightMatrix (auqWeightSeq a₁ b₁ V d k)).PosSemidef := by
  exact (isAUQWeightSeq_auqWeightSeq ha₁ hab V d).posSemidef_inv_weight_sub ha₁ hab hk

/-- Weighted-norm growth bound `‖x‖_{W^(k)}² ≤ (1 + c^(k)) ‖x‖_{W^(k-1)}²` for all `k ≥ 1` and
`x ∈ ℝ^{Nn}` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.diagWeightNormSq_le {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) (x : Fin N → Fin n → ℝ) :
    diagWeightNormSq (w k) x ≤
      (1 + weightGrowthCoeff a₁ b₁ k) * diagWeightNormSq (w (k - 1)) x := by
  simp only [diagWeightNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
  calc w k j d * (x j d) ^ 2
      ≤ ((1 + weightGrowthCoeff a₁ b₁ k) * w (k - 1) j d) * (x j d) ^ 2 :=
        mul_le_mul_of_nonneg_right (hw.weight_growth ha₁ hab k hk j d) (sq_nonneg _)
    _ = (1 + weightGrowthCoeff a₁ b₁ k) * (w (k - 1) j d * (x j d) ^ 2) := by ring

/-- Inverse-weighted-norm growth bound `‖x‖_{(W^(k))⁻¹}² ≤ (1 + c^(k)) ‖x‖_{(W^(k-1))⁻¹}²` for
all `k ≥ 1` and `x ∈ ℝ^{Nn}` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.invDiagWeightNormSq_le {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) (x : Fin N → Fin n → ℝ) :
    invDiagWeightNormSq (w k) x ≤
      (1 + weightGrowthCoeff a₁ b₁ k) * invDiagWeightNormSq (w (k - 1)) x := by
  simp only [invDiagWeightNormSq_def, Finset.mul_sum, div_eq_mul_inv]
  refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun d _ ↦ ?_
  calc (x j d) ^ 2 * (w k j d)⁻¹
      ≤ (x j d) ^ 2 * ((1 + weightGrowthCoeff a₁ b₁ k) * (w (k - 1) j d)⁻¹) :=
        mul_le_mul_of_nonneg_left (hw.inv_weight_growth ha₁ hab k hk j d) (sq_nonneg _)
    _ = (1 + weightGrowthCoeff a₁ b₁ k) * ((x j d) ^ 2 * (w (k - 1) j d)⁻¹) := by ring

/-- Convergence constant `C = (∑_{k=1}^∞ c^(k)) (∏_{k=1}^∞ (1 + c^(k)))` governing the adaptive
metric-variation term in the AUQ-ADMM ergodic convergence bound. -/
def auqConvergenceConst (a₁ b₁ : ℝ) : ℝ :=
  convergenceConst (weightGrowthCoeff a₁ b₁)

theorem auqConvergenceConst_def (a₁ b₁ : ℝ) :
    auqConvergenceConst a₁ b₁ =
      (∑' k : ℕ, weightGrowthCoeff a₁ b₁ (k + 1)) *
        (∏' k : ℕ, (1 + weightGrowthCoeff a₁ b₁ (k + 1))) := by
  exact convergenceConst_def (weightGrowthCoeff a₁ b₁)

/-- Convergence of the infinite product `∏_{k=1}^∞ (1 + c^(k))` whenever `a₁ ≠ 0`. -/
theorem multipliable_one_add_weightGrowthCoeff {a₁ : ℝ} (ha₁ : a₁ ≠ 0) (b₁ : ℝ) :
    Multipliable fun k : ℕ ↦ 1 + weightGrowthCoeff a₁ b₁ (k + 1) := by
  exact Real.multipliable_one_add_of_summable (summable_weightGrowthCoeff ha₁ b₁)

/-- Nonnegativity of `auqConvergenceConst a₁ b₁` for `0 < a₁ ≤ b₁`. -/
theorem auqConvergenceConst_nonneg {a₁ b₁ : ℝ} (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) :
    0 ≤ auqConvergenceConst a₁ b₁ := by
  exact convergenceConst_nonneg
    (fun k ↦ weightGrowthCoeff_nonneg ha₁ hab (Nat.succ_pos k))
    (summable_weightGrowthCoeff ha₁.ne' b₁)

/-- Primal--dual metric seminorm growth bound: for any states `y, y'` and every `k ≥ 1`,
`‖y - y'‖_{T^(k)}² ≤ (1 + c^(k)) ‖y - y'‖_{T^(k-1)}²` when `0 < a₁ ≤ b₁`. -/
theorem IsAUQWeightSeq.metricSeminormSq_sub_le {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ}
    (hw : IsAUQWeightSeq a₁ b₁ w) (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    {k : ℕ} (hk : 1 ≤ k) (y y' : State (Fin N) (Fin n)) :
    metricSeminormSq (w k) (y - y') ≤
      (1 + weightGrowthCoeff a₁ b₁ k) * metricSeminormSq (w (k - 1)) (y - y') := by
  exact metricSeminormSq_le_one_add_mul
    (hw.weight_growth ha₁ hab k hk)
    (hw.inv_weight_growth ha₁ hab k hk)
    (y - y')

/-- Summability of the weighted squared step increments
`∑_{k=1}^∞ ‖y^(k+1) - y^(k)‖_{T^(k)}² < ∞` for AUQ-ADMM. -/
theorem summable_auq_step_diff {f : Fin N → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ} {y : ℕ → State (Fin N) (Fin n)}
    {yStar : State (Fin N) (Fin n)}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hw : IsAUQWeightSeq a₁ b₁ w)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) :
    Summable fun k : ℕ ↦ metricSeminormSq (w (k + 1)) (y (k + 2) - y (k + 1)) := by
  exact summable_metricSeminormSq_step_diff hf hg (hw.pos ha₁) hstep hopt
    (fun k ↦ weightGrowthCoeff_nonneg ha₁ hab (Nat.succ_pos k))
    (summable_weightGrowthCoeff ha₁.ne' b₁)
    (hw.weight_growth ha₁ hab)
    (hw.inv_weight_growth ha₁ hab)

/-- Asymptotic vanishing of weighted successive primal--dual increments along an AUQ-ADMM
trajectory: `lim_{k → ∞} ‖y^(k+1) - y^(k)‖_{T^(k)}² = 0`. -/
theorem tendsto_auq_step_diff_zero {f : Fin N → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ} {y : ℕ → State (Fin N) (Fin n)}
    {yStar : State (Fin N) (Fin n)}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hw : IsAUQWeightSeq a₁ b₁ w)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) :
    Tendsto (fun k : ℕ ↦ metricSeminormSq (w k) (y (k + 1) - y k)) atTop (𝓝 0) := by
  exact tendsto_metricSeminormSq_step_diff_zero hf hg (hw.pos ha₁) hstep hopt
    (fun k ↦ weightGrowthCoeff_nonneg ha₁ hab (Nat.succ_pos k))
    (summable_weightGrowthCoeff ha₁.ne' b₁)
    (hw.weight_growth ha₁ hab)
    (hw.inv_weight_growth ha₁ hab)

/-- Ergodic $\mathcal{O}(1/i)$ convergence rate for AUQ-ADMM: for every `i > 0`, the Cesàro
average `ȳ^i = (1 / i) ∑_{k=1}^i ỹ^(k)` satisfies
`φ(ū^i, v̄^i) - φ(u*, v*) + ⟨ȳ^i - y*, F(ȳ^i)⟩ ≤`
`(‖y* - y^(0)‖_{T^(0)}² + C ‖y* - y^(1)‖_{T^(0)}²) / (2 i)`
where `y* = (u*; v*; λ*)` is saddle-optimal and
`C = (∑_{k=1}^∞ c^(k)) (∏_{k=1}^∞ (1 + c^(k)))`. -/
theorem auq_ergodic_convergence_rate {f : Fin N → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    {a₁ b₁ : ℝ} {w : ℕ → Fin N → Fin n → ℝ} {y : ℕ → State (Fin N) (Fin n)}
    {yStar : State (Fin N) (Fin n)}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁) (hw : IsAUQWeightSeq a₁ b₁ w)
    (hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) {i : ℕ} (hi : 0 < i) :
    let yBar := avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i
    totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar) ≤
      (metricSeminormSq (w 0) (yStar - y 0) +
        auqConvergenceConst a₁ b₁ * metricSeminormSq (w 0) (yStar - y 1)) / (2 * (i : ℝ)) := by
  exact ergodic_vi_rate hf hg (hw.pos ha₁) hstep hopt
    (fun k ↦ weightGrowthCoeff_nonneg ha₁ hab (Nat.succ_pos k))
    (summable_weightGrowthCoeff ha₁.ne' b₁)
    (hw.weight_growth ha₁ hab)
    (hw.inv_weight_growth ha₁ hab)
    hi

/-- Direct vanishing-increment theorem for the low-rank weight sequence `auqWeightSeq a₁ b₁ V d`
generated by Algorithm 2. -/
theorem tendsto_auqWeightSeq_step_diff_zero [NeZero n]
    {f : Fin N → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    {a₁ b₁ : ℝ} {V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ}
    {d : ℕ → Fin N → Fin r → ℝ} {y : ℕ → State (Fin N) (Fin n)}
    {yStar : State (Fin N) (Fin n)}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    (hstep : ∀ k, IsConsensusADMMStep f g (auqWeightSeq a₁ b₁ V d k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) :
    Tendsto (fun k : ℕ ↦ metricSeminormSq (auqWeightSeq a₁ b₁ V d k) (y (k + 1) - y k))
      atTop (𝓝 0) := by
  exact tendsto_auq_step_diff_zero hf hg ha₁ hab (isAUQWeightSeq_auqWeightSeq ha₁ hab V d) hstep
    hopt

/-- Direct $\mathcal{O}(1/i)$ ergodic convergence rate for the low-rank weight sequence
`auqWeightSeq a₁ b₁ V d` generated by Algorithm 2. -/
theorem auqWeightSeq_ergodic_convergence_rate [NeZero n]
    {f : Fin N → (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → ℝ}
    {a₁ b₁ : ℝ} {V : ℕ → Fin N → Matrix (Fin n) (Fin r) ℝ}
    {d : ℕ → Fin N → Fin r → ℝ} {y : ℕ → State (Fin N) (Fin n)}
    {yStar : State (Fin N) (Fin n)}
    (hf : ∀ j, ConvexOn ℝ Set.univ (f j)) (hg : ConvexOn ℝ Set.univ g)
    (ha₁ : 0 < a₁) (hab : a₁ ≤ b₁)
    (hstep : ∀ k, IsConsensusADMMStep f g (auqWeightSeq a₁ b₁ V d k) (y k) (y (k + 1)))
    (hopt : IsSaddleOptimal f g yStar) {i : ℕ} (hi : 0 < i) :
    let w := auqWeightSeq a₁ b₁ V d
    let yBar := avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i
    totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
        stateInner (yBar - yStar) (viOperator yBar) ≤
      (metricSeminormSq (w 0) (yStar - y 0) +
        auqConvergenceConst a₁ b₁ * metricSeminormSq (w 0) (yStar - y 1)) / (2 * (i : ℝ)) := by
  exact auq_ergodic_convergence_rate hf hg ha₁ hab (isAUQWeightSeq_auqWeightSeq ha₁ hab V d) hstep
    hopt hi

end WeightAndErgodicConvergence

end Papers.arxiv_2109_01089
