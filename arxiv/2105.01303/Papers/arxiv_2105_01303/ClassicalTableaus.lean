module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Guo, Felix Dietrich, Tom Bertalan,
   Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, Qianxiao Li, "Personalized
   Algorithm Generation: A Case Study in Learning ODE Integrators", arXiv:2105.01303 (v3),
   https://arxiv.org/abs/2105.01303, DOI: https://doi.org/10.1137/21M1418629. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_01303.Architecture

/-!
# Classical RK3 Tableaus and MSE vs. Taylor Trade-Off (`arXiv:2105.01303v3`, Table 1 & SM3–4)

Formalization under standard Lean axioms of the three classical explicit RK3 reference tableaus
(Table 1 and SM4), their exact softmax realizability vs. non-realizability in `RKNNWeights 3`, and
the finite-step MSE minimum vs. Taylor-order regularizer trade-off (Figure 9 and SM3) from
*Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by Yue Guo, Felix
Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li
(`results.tex` and
`supplementary_materials.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Classical RK3 reference tableaus and softmax realizability**
  (`namespace Papers.arxiv_2105_01303`):
  - `rk3Tableau1`, `rk3Tableau2`, `rk3Tableau3`, `rk3Tableau1_isExplicit`,
    `rk3Tableau1_isNodeConsistent`, `rk3Tableau1_isOrderThree`,
    `rk3Tableau1_isLinearAutonomousOrder_three`, `rk3Tableau2_isExplicit`,
    `rk3Tableau2_isNodeConsistent`, `rk3Tableau2_isOrderThree`,
    `rk3Tableau2_isLinearAutonomousOrder_three`, `rk3Tableau3_isExplicit`,
    `rk3Tableau3_isNodeConsistent`, `rk3Tableau3_isOrderThree`,
    `rk3Tableau3_isLinearAutonomousOrder_three`, `rk3_tableaus_pairwise_ne`,
    `rk3_tableaus_explicitStep_linearMap_eq`, `exists_rknnWeights_rk3Tableau2`,
    `exists_rknnWeights_rk3Tableau3`, `not_exists_rknnWeights_rk3Tableau1`,
    `one_fourth_lt_abs_sub_rk3Tableau1_weight_zero`.
- **Finite-step MSE tuning vs. asymptotic Taylor-order regularization**:
  - `finiteStepTunedCoeff`, `finiteStepTunedRKNN`, `finiteStepTunedRKNN_step_neg_id`,
    `kuttaRK3Tableau_explicitStep_neg_id`, `finiteStepTunedRKNN_scaledSqLoss_at_tenth`,
    `finiteStepTunedRKNN_taylorOrderRegularizer_pos`, `not_isBigO_finiteStepTunedRKNN_pow_four`,
    `eventually_one_lt_scaledSqLoss_finiteStepTunedRKNN`,
    `finiteStepTunedRKNN_mse_vs_taylor_tradeoff`.

## Source correspondence

- `results.tex`:
  - Figures 9a–9b (`results.tex:477–500`): `finiteStepTunedRKNN`,
    `finiteStepTunedRKNN_scaledSqLoss_at_tenth`,
    `finiteStepTunedRKNN_taylorOrderRegularizer_pos`, `finiteStepTunedRKNN_mse_vs_taylor_tradeoff`.
  - Table 1 (`results.tex:521–545`): `rk3Tableau1`, `rk3Tableau2`, `rk3Tableau3`,
    `exists_rknnWeights_rk3Tableau2`, `exists_rknnWeights_rk3Tableau3`,
    `not_exists_rknnWeights_rk3Tableau1`.
- `supplementary_materials.tex`:
  - SM3 (`supplementary_materials.tex:66–105`): `not_isBigO_finiteStepTunedRKNN_pow_four`,
    `eventually_one_lt_scaledSqLoss_finiteStepTunedRKNN`,
    `finiteStepTunedRKNN_mse_vs_taylor_tradeoff`.
  - SM4 (`supplementary_materials.tex:107–146`):
    `rk3Tableau1_isOrderThree`, `rk3Tableau2_isOrderThree`, `rk3Tableau3_isOrderThree`,
    `rk3_tableaus_pairwise_ne`, `rk3_tableaus_explicitStep_linearMap_eq`,
    `one_fourth_lt_abs_sub_rk3Tableau1_weight_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology
open scoped Asymptotics ContDiff NNReal
open ButcherTableau (kuttaRK3Tableau kuttaRK3Tableau_def kuttaRK3Tableau_matrix_apply
  kuttaRK3Tableau_weights_apply kuttaRK3Tableau_nodes_apply kuttaRK3Tableau_isExplicit
  kuttaRK3Tableau_isNodeConsistent kuttaRK3Tableau_isOrderThree
  kuttaRK3Tableau_isLinearAutonomousOrder_three not_kuttaRK3Tableau_isLinearAutonomousOrder_four
  kuttaRK3Tableau_rowSumNorm kuttaRK3Tableau_weightNorm)

/-! ### Table 1, SM3 & SM4: Classical RK3 Parameterizations, Softmax Range, and MSE vs Taylor -/
section ClassicalRK3AndTradeoff

/-- Classical 3-stage, 3rd-order explicit Runge–Kutta Butcher tableau with subdiagonal coefficients
`(2/3; -1/2, 1/2)`, quadrature weights `(-1/4, 3/4, 1/2)`, and nodes `(0, 2/3, 0)`. -/
noncomputable def rk3Tableau1 : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => -1 / 2 | 2, 1 => 1 / 2 | _, _ => 0
  weights := ![-1 / 4, 3 / 4, 1 / 2]
  nodes := ![0, 2 / 3, 0]

lemma rk3Tableau1_def :
    rk3Tableau1 =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => -1 / 2 | 2, 1 => 1 / 2 | _, _ => 0,
        ![-1 / 4, 3 / 4, 1 / 2], ![0, 2 / 3, 0]⟩ := by rfl
@[simp, grind =] lemma rk3Tableau1_matrix_apply (i j : Fin 3) :
    rk3Tableau1.matrix i j =
      match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => -1 / 2 | 2, 1 => 1 / 2 | _, _ => 0 := by rfl
@[simp, grind =] lemma rk3Tableau1_weights_apply (i : Fin 3) :
    rk3Tableau1.weights i = ![-1 / 4, 3 / 4, 1 / 2] i := by rfl
@[simp, grind =] lemma rk3Tableau1_nodes_apply (i : Fin 3) :
    rk3Tableau1.nodes i = ![0, 2 / 3, 0] i := by rfl

/-- Classical 3-stage, 3rd-order explicit Runge–Kutta Butcher tableau with subdiagonal coefficients
`(2/3; 1/6, 1/2)`, positive quadrature weights `(1/4, 1/4, 1/2)`, and nodes `(0, 2/3, 2/3)`. -/
noncomputable def rk3Tableau2 : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => 1 / 6 | 2, 1 => 1 / 2 | _, _ => 0
  weights := ![1 / 4, 1 / 4, 1 / 2]
  nodes := ![0, 2 / 3, 2 / 3]

lemma rk3Tableau2_def :
    rk3Tableau2 =
      ⟨Matrix.of fun i j ↦
          match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => 1 / 6 | 2, 1 => 1 / 2 | _, _ => 0,
        ![1 / 4, 1 / 4, 1 / 2], ![0, 2 / 3, 2 / 3]⟩ := by rfl
@[simp, grind =] lemma rk3Tableau2_matrix_apply (i j : Fin 3) :
    rk3Tableau2.matrix i j =
      match i.1, j.1 with | 1, 0 => 2 / 3 | 2, 0 => 1 / 6 | 2, 1 => 1 / 2 | _, _ => 0 := by rfl
@[simp, grind =] lemma rk3Tableau2_weights_apply (i : Fin 3) :
    rk3Tableau2.weights i = ![1 / 4, 1 / 4, 1 / 2] i := by rfl
@[simp, grind =] lemma rk3Tableau2_nodes_apply (i : Fin 3) :
    rk3Tableau2.nodes i = ![0, 2 / 3, 2 / 3] i := by rfl

/-- Classical 3-stage, 3rd-order explicit Runge–Kutta Butcher tableau coinciding with Kutta's
Simpson-rule tableau `kuttaRK3Tableau`. -/
noncomputable def rk3Tableau3 : ButcherTableau 3 := kuttaRK3Tableau

lemma rk3Tableau3_def : rk3Tableau3 = kuttaRK3Tableau := by rfl

/-- `rk3Tableau1` is strictly lower triangular (`IsExplicit`). -/
theorem rk3Tableau1_isExplicit : rk3Tableau1.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `rk3Tableau1` is node-consistent (`∑_j a_{i, j} = c_i`). -/
theorem rk3Tableau1_isNodeConsistent : rk3Tableau1.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `rk3Tableau1` satisfies all four classical order-3 Butcher conditions (`IsOrderThree`). -/
theorem rk3Tableau1_isOrderThree : rk3Tableau1.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_three]

/-- `rk3Tableau1` achieves linear-autonomous order `3`. -/
theorem rk3Tableau1_isLinearAutonomousOrder_three : rk3Tableau1.IsLinearAutonomousOrder 3 :=
  rk3Tableau1_isOrderThree.isLinearAutonomousOrder_three rk3Tableau1_isNodeConsistent

/-- `rk3Tableau2` is strictly lower triangular (`IsExplicit`). -/
theorem rk3Tableau2_isExplicit : rk3Tableau2.IsExplicit := by
  rw [ButcherTableau.isExplicit_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

/-- `rk3Tableau2` is node-consistent (`∑_j a_{i, j} = c_i`). -/
theorem rk3Tableau2_isNodeConsistent : rk3Tableau2.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]; intro i; fin_cases i <;> norm_num [Fin.sum_univ_three]

/-- `rk3Tableau2` satisfies all four classical order-3 Butcher conditions (`IsOrderThree`). -/
theorem rk3Tableau2_isOrderThree : rk3Tableau2.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff, ButcherTableau.isOrderTwo_iff, ButcherTableau.isOrderOne_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num [Fin.sum_univ_three]

/-- `rk3Tableau2` achieves linear-autonomous order `3`. -/
theorem rk3Tableau2_isLinearAutonomousOrder_three : rk3Tableau2.IsLinearAutonomousOrder 3 :=
  rk3Tableau2_isOrderThree.isLinearAutonomousOrder_three rk3Tableau2_isNodeConsistent

/-- `rk3Tableau3` is strictly lower triangular (`IsExplicit`). -/
theorem rk3Tableau3_isExplicit : rk3Tableau3.IsExplicit := kuttaRK3Tableau_isExplicit

/-- `rk3Tableau3` is node-consistent (`∑_j a_{i, j} = c_i`). -/
theorem rk3Tableau3_isNodeConsistent : rk3Tableau3.IsNodeConsistent :=
  kuttaRK3Tableau_isNodeConsistent

/-- `rk3Tableau3` satisfies all four classical order-3 Butcher conditions (`IsOrderThree`). -/
theorem rk3Tableau3_isOrderThree : rk3Tableau3.IsOrderThree := kuttaRK3Tableau_isOrderThree

/-- `rk3Tableau3` achieves linear-autonomous order `3`. -/
theorem rk3Tableau3_isLinearAutonomousOrder_three : rk3Tableau3.IsLinearAutonomousOrder 3 :=
  kuttaRK3Tableau_isLinearAutonomousOrder_three

/-- `rk3Tableau1`, `rk3Tableau2`, and `rk3Tableau3` are pairwise distinct Butcher tableaus. -/
theorem rk3_tableaus_pairwise_ne :
    rk3Tableau1 ≠ rk3Tableau2 ∧ rk3Tableau2 ≠ rk3Tableau3 ∧ rk3Tableau1 ≠ rk3Tableau3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    · have hw := congrArg (fun T : ButcherTableau 3 ↦ T.weights 0) h
      norm_num [rk3Tableau3_def] at hw

/-- Despite having pairwise distinct coefficients, `rk3Tableau1`, `rk3Tableau2`, and `rk3Tableau3`
produce the exact same cubic Taylor one-step update on every linear autonomous system
`y' = A y`. -/
theorem rk3_tableaus_explicitStep_linearMap_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (A : Module.End ℝ E) (h : ℝ) (y₀ : E) :
    rk3Tableau1.explicitStep (fun y ↦ A y) h y₀ =
        rk3Tableau3.explicitStep (fun y ↦ A y) h y₀ ∧
      rk3Tableau2.explicitStep (fun y ↦ A y) h y₀ =
        rk3Tableau3.explicitStep (fun y ↦ A y) h y₀ := by
  rw [rk3Tableau1.explicitStep_linearMap_eq_taylor rk3Tableau1_isExplicit
      rk3Tableau1_isLinearAutonomousOrder_three A h y₀,
    rk3Tableau2.explicitStep_linearMap_eq_taylor rk3Tableau2_isExplicit
      rk3Tableau2_isLinearAutonomousOrder_three A h y₀,
    rk3Tableau3.explicitStep_linearMap_eq_taylor rk3Tableau3_isExplicit
      rk3Tableau3_isLinearAutonomousOrder_three A h y₀]
  exact ⟨rfl, rfl⟩

/-- `rk3Tableau2` has strictly positive weights `(1/4, 1/4, 1/2)` and therefore lies in the exact
softmax range of `RKNNWeights 3`. -/
theorem exists_rknnWeights_rk3Tableau2 :
    ∃ θ : RKNNWeights 3, θ.toButcherTableau = rk3Tableau2 := by
  rw [exists_rknnWeights_with_tableau_iff]
  refine ⟨rk3Tableau2_isExplicit, rk3Tableau2_isNodeConsistent, fun i ↦ ?_,
    rk3Tableau2_isOrderThree.1.1⟩
  fin_cases i <;> norm_num

/-- `rk3Tableau3` (`kuttaRK3Tableau`) has strictly positive weights `(1/6, 2/3, 1/6)` and therefore
lies in the exact softmax range of `RKNNWeights 3`. -/
theorem exists_rknnWeights_rk3Tableau3 :
    ∃ θ : RKNNWeights 3, θ.toButcherTableau = rk3Tableau3 := by
  rw [rk3Tableau3_def]; exact exists_rknnWeights_kuttaRK3Tableau

/-- `rk3Tableau1` does NOT lie in the range of `RKNNWeights.toButcherTableau` because its first
quadrature weight `rk3Tableau1.weights 0 = -1 / 4` violates softmax positivity. -/
theorem not_exists_rknnWeights_rk3Tableau1 :
    ¬ ∃ θ : RKNNWeights 3, θ.toButcherTableau = rk3Tableau1 := by
  rw [exists_rknnWeights_with_tableau_iff]
  rintro ⟨_, _, hw_pos, _⟩
  have h0 := hw_pos 0; norm_num at h0

/-- Uniform `1 / 4` separation from `rk3Tableau1`: for every parameter vector `θ : RKNNWeights 3`,
`|θ.toButcherTableau.weights 0 - rk3Tableau1.weights 0| > 1 / 4`, so `rk3Tableau1` cannot even be
approximated arbitrarily closely by softmax readout weights. -/
theorem one_fourth_lt_abs_sub_rk3Tableau1_weight_zero (θ : RKNNWeights 3) :
    1 / 4 < |θ.toButcherTableau.weights 0 - rk3Tableau1.weights 0| := by
  have hpos : 0 < θ.readoutWeights 0 := θ.readoutWeights_pos 0
  rw [θ.toButcherTableau_weights, rk3Tableau1_weights_apply]
  have hval : (![-1 / 4, 3 / 4, 1 / 2] : Fin 3 → ℝ) 0 = -1 / 4 := rfl
  rw [hval, abs_of_pos (by linarith)]; linarith

/-! #### Finite-Step MSE Minimum vs Taylor Regularizer Trade-Off (Figure 9 & SM3) -/

private lemma exp_neg_gt_one_sub {t : ℝ} (ht : 0 < t) : 1 - t < Real.exp (-t) := by
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr ht.ne')]

private lemma strictMonoOn_Ici_zero_of_deriv_pos {g g' : ℝ → ℝ}
    (hderiv : ∀ s : ℝ, HasDerivAt g (g' s) s) (hpos : ∀ {s : ℝ}, 0 < s → 0 < g' s)
    (hg0 : g 0 = 0) {t : ℝ} (ht : 0 < t) : 0 < g t := by
  have hcont : ContinuousOn g (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun s ↦ (hderiv s).continuousAt).continuousOn
  have hmono := strictMonoOn_of_deriv_pos (convex_Ici 0) hcont fun s hs ↦ by
    rw [interior_Ici] at hs; rw [(hderiv s).deriv]; exact hpos hs
  have h0t : g 0 < g t := hmono (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht.le ht
  rwa [hg0] at h0t

private lemma exp_neg_lt_quad {t : ℝ} (ht : 0 < t) : Real.exp (-t) < 1 - t + t ^ 2 / 2 := by
  have hpos := strictMonoOn_Ici_zero_of_deriv_pos
    (g := fun s ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)) (g' := fun s ↦ Real.exp (-s) - (1 - s))
    (fun s ↦ (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
        ((hasDerivAt_pow 2 s).div_const 2) |>.fun_sub
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).fun_neg)).congr_deriv (by ring))
    (fun hs ↦ sub_pos.mpr (exp_neg_gt_one_sub hs)) (by simp) ht
  linarith

private lemma cubic_lt_exp_neg {t : ℝ} (ht : 0 < t) :
    1 - t + t ^ 2 / 2 - t ^ 3 / 6 < Real.exp (-t) := by
  have hpos := strictMonoOn_Ici_zero_of_deriv_pos
    (g := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
    (g' := fun s ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s))
    (fun s ↦ (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).fun_neg).fun_sub
        ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
          ((hasDerivAt_pow 2 s).div_const 2)).fun_sub
          ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv (by ring))
    (fun hs ↦ sub_pos.mpr (exp_neg_lt_quad hs)) (by simp) ht
  linarith

private lemma exp_neg_lt_quartic {t : ℝ} (ht : 0 < t) :
    Real.exp (-t) < 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := by
  have hpos := strictMonoOn_Ici_zero_of_deriv_pos
    (g := fun s ↦ (1 - s + s ^ 2 / 2 - s ^ 3 / 6 + s ^ 4 / 24) - Real.exp (-s))
    (g' := fun s ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
    (fun s ↦ (((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).fun_add
        ((hasDerivAt_pow 2 s).div_const 2)).fun_sub ((hasDerivAt_pow 3 s).div_const 6)).fun_add
        ((hasDerivAt_pow 4 s).div_const 24) |>.fun_sub
        ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).fun_neg)).congr_deriv (by ring))
    (fun hs ↦ sub_pos.mpr (cubic_lt_exp_neg hs)) (by simp) ht
  linarith

/-- Tuned subdiagonal stage coefficient `300 * (exp (-1 / 10) - 9 / 10)` making the 3-stage
unregularized RK-NN step match `exp (-h)` identically at the fixed step size `h = 1 / 10`. -/
noncomputable def finiteStepTunedCoeff : ℝ := 300 * (Real.exp (-1 / 10) - 9 / 10)

lemma finiteStepTunedCoeff_def :
    finiteStepTunedCoeff = 300 * (Real.exp (-1 / 10) - 9 / 10) := by rfl

/-- Explicit 3-stage `RKNNWeights 3` parameter tuned to achieve exact zero prediction error at
`h_* = 1 / 10` on the benchmark decay ODE `y' = -y`, `y(0) = 1` without Taylor-order
regularization. -/
noncomputable def finiteStepTunedRKNN : RKNNWeights 3 where
  stageCoeff i j := if i.1 = 2 ∧ j.1.1 = 1 then finiteStepTunedCoeff else 0
  logits := 0

lemma finiteStepTunedRKNN_def :
    finiteStepTunedRKNN =
      ⟨fun i j ↦ if i.1 = 2 ∧ j.1.1 = 1 then finiteStepTunedCoeff else 0, 0⟩ := by rfl
@[simp, grind =] lemma finiteStepTunedRKNN_logits_apply (i : Fin 3) :
    finiteStepTunedRKNN.logits i = 0 := by rfl
/-- Each readout weight of `finiteStepTunedRKNN` equals `1 / 3`. -/
@[grind =] lemma finiteStepTunedRKNN_readoutWeights_apply (i : Fin 3) :
    finiteStepTunedRKNN.readoutWeights i = 1 / 3 := by
  rw [RKNNWeights.readoutWeights_eq_exp_div]; norm_num [Fin.sum_univ_three]

/-- Closed-form quadratic one-step polynomial of `finiteStepTunedRKNN` on `y' = -y` from `y₀ = 1`:
`finiteStepTunedRKNN.step (fun y ↦ -y) h 1 = 1 - h + (finiteStepTunedCoeff / 3) * h ^ 2`. -/
theorem finiteStepTunedRKNN_step_neg_id (h : ℝ) :
    finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 =
      1 - h + (finiteStepTunedCoeff / 3) * h ^ 2 := by
  let T := finiteStepTunedRKNN.toButcherTableau
  have hst0 : T.explicitStages (fun y : ℝ ↦ -y) h 1 0 = 1 := T.explicitStages_zero _ h 1
  have hst1 : T.explicitStages (fun y : ℝ ↦ -y) h 1 1 = 1 := by
    rw [T.explicitStages_apply, Fin.sum_univ_three]; simp [T, finiteStepTunedRKNN_def]
  have hst2 : T.explicitStages (fun y : ℝ ↦ -y) h 1 2 = 1 - finiteStepTunedCoeff * h := by
    rw [T.explicitStages_apply, Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_two, zero_lt_two, ↓reduceIte, Fin.val_one,
      one_lt_two, lt_self_iff_false, smul_eq_mul, add_zero]
    rw [hst0, hst1]
    have hm20 : T.matrix 2 0 = 0 := by simp [T, finiteStepTunedRKNN_def]
    have hm21 : T.matrix 2 1 = finiteStepTunedCoeff := by simp [T, finiteStepTunedRKNN_def]
    rw [hm20, hm21]; ring
  rw [RKNNWeights.step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three]
  change 1 + h * (T.weights 0 * -T.explicitStages (fun y : ℝ ↦ -y) h 1 0 +
      T.weights 1 * -T.explicitStages (fun y : ℝ ↦ -y) h 1 1 +
      T.weights 2 * -T.explicitStages (fun y : ℝ ↦ -y) h 1 2) = _
  have hw : ∀ i : Fin 3, T.weights i = 1 / 3 := fun i ↦ by
    rw [RKNNWeights.toButcherTableau_weights]; exact finiteStepTunedRKNN_readoutWeights_apply i
  rw [hw 0, hw 1, hw 2, hst0, hst1, hst2]; ring

/-- Closed-form cubic polynomial of `kuttaRK3Tableau` on `y' = -y` from `y₀ = 1`. -/
theorem kuttaRK3Tableau_explicitStep_neg_id (h : ℝ) :
    kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1 = 1 - h + h ^ 2 / 2 - h ^ 3 / 6 := by
  let A : Module.End ℝ ℝ := -LinearMap.id
  have hstep := kuttaRK3Tableau.explicitStep_linearMap_eq_taylor kuttaRK3Tableau_isExplicit
    kuttaRK3Tableau_isLinearAutonomousOrder_three A h (1 : ℝ)
  have hA0 : (A ^ 0) (1 : ℝ) = 1 := rfl
  have hA1 : (A ^ 1) (1 : ℝ) = -1 := rfl
  have hA2 : (A ^ 2) (1 : ℝ) = 1 := by change -(-1 : ℝ) = 1; ring
  have hA3 : (A ^ 3) (1 : ℝ) = -1 := by change -(-(-1 : ℝ)) = -1; ring
  change kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ A y) h 1 = _
  rw [hstep, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, hA0, hA1, hA2, hA3]
  norm_num; ring

/-- At the target step size `h_* = 1 / 10`, `finiteStepTunedRKNN` reproduces `exp (-1 / 10)`
identically and achieves `scaledSqLoss = 0 < 1` relative to `kuttaRK3Tableau` (whose relative loss
against itself equals `1`). -/
theorem finiteStepTunedRKNN_scaledSqLoss_at_tenth :
    finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) (1 / 10) 1 = Real.exp (-1 / 10) ∧
      kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) (1 / 10) 1 ≠ Real.exp (-1 / 10) ∧
      scaledSqLoss (Real.exp (-1 / 10))
        (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) (1 / 10) 1)
        (kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) (1 / 10) 1) = 0 := by
  have hexact : finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) (1 / 10) 1 = Real.exp (-1 / 10) := by
    rw [finiteStepTunedRKNN_step_neg_id, finiteStepTunedCoeff_def]; ring
  have href_lt : kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) (1 / 10) 1 <
      Real.exp (-1 / 10) := by
    rw [kuttaRK3Tableau_explicitStep_neg_id]
    simpa [neg_div] using cubic_lt_exp_neg (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨hexact, href_lt.ne, by rw [hexact, scaledSqLoss_self]⟩

private lemma finiteStepTunedCoeff_div_three_lt_half : finiteStepTunedCoeff / 3 < 1 / 2 := by
  have hq := exp_neg_lt_quad (by norm_num : (0 : ℝ) < 1 / 10)
  rw [finiteStepTunedCoeff_def]; linarith

/-- Despite exact accuracy at `h_* = 1 / 10`, `finiteStepTunedRKNN` incurs strictly positive
3rd-order Taylor regularization penalty `0 < taylorOrderRegularizer 3`, whereas `kuttaRK3Tableau`
achieves `taylorOrderRegularizer 3 = 0`. -/
theorem finiteStepTunedRKNN_taylorOrderRegularizer_pos :
    0 < taylorOrderRegularizer 3 (fun h : ℝ ↦ Real.exp (-h))
        (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y)) 1 ∧
      taylorOrderRegularizer 3 (fun h : ℝ ↦ Real.exp (-h))
        (kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y)) 1 = 0 := by
  refine ⟨?_, ?_⟩
  · let d : ℝ → ℝ := fun h ↦ Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1
    have hd1 : ∀ h : ℝ, HasDerivAt d (-Real.exp (-h) + 1 - 2 * (finiteStepTunedCoeff / 3) * h)
        h := fun h ↦ by
      have he := (Real.hasDerivAt_exp (-h)).comp h (hasDerivAt_id h).fun_neg
      have hp := ((hasDerivAt_const h (1 : ℝ)).fun_sub (hasDerivAt_id h)).fun_add
        ((hasDerivAt_pow 2 h).const_mul (finiteStepTunedCoeff / 3))
      have hd_eq : d = fun s ↦ Real.exp (-s) - (1 - s + (finiteStepTunedCoeff / 3) * s ^ 2) :=
        funext fun s ↦ by dsimp only [d]; rw [finiteStepTunedRKNN_step_neg_id]
      rw [hd_eq]; exact (he.fun_sub hp).congr_deriv (by ring)
    have hd2 : HasDerivAt (deriv d) (1 - 2 * (finiteStepTunedCoeff / 3)) 0 := by
      rw [show deriv d = fun h ↦ -Real.exp (-h) + 1 - 2 * (finiteStepTunedCoeff / 3) * h from
        funext fun h ↦ (hd1 h).deriv]
      have he0 := ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_id 0).fun_neg).fun_neg
      have hlin0 := (hasDerivAt_id (0 : ℝ)).const_mul (2 * (finiteStepTunedCoeff / 3))
      exact ((he0.fun_add (hasDerivAt_const (0 : ℝ) (1 : ℝ))).fun_sub hlin0).congr_deriv
        (by norm_num)
    have hit2 : iteratedDeriv 2 d 0 = 1 - 2 * (finiteStepTunedCoeff / 3) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]; exact hd2.deriv
    have hpos_sq : 0 < ‖iteratedDeriv 2 d 0‖ ^ 2 := by
      rw [hit2, Real.norm_eq_abs, sq_abs]
      exact pow_pos (by linarith [finiteStepTunedCoeff_div_three_lt_half]) 2
    rw [taylorOrderRegularizer_apply]
    exact lt_of_lt_of_le hpos_sq
      (Finset.single_le_sum (f := fun i ↦ ‖iteratedDeriv i d 0‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
        (by simp))
  · have hcd : ContDiffAt ℝ 4
        (fun h : ℝ ↦ Real.exp (-h) - kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1) 0 := by
      simp_rw [kuttaRK3Tableau_explicitStep_neg_id]
      have hexp : ContDiff ℝ 4 (fun h : ℝ ↦ Real.exp (-h)) := Real.contDiff_exp.comp contDiff_neg
      have hpoly : ContDiff ℝ 4 (fun h : ℝ ↦ 1 - h + h ^ 2 / 2 - h ^ 3 / 6) :=
        (((contDiff_const.sub contDiff_id).add ((contDiff_id.pow 2).div_const 2)).sub
          ((contDiff_id.pow 3).div_const 6))
      exact (hexp.sub hpoly).contDiffAt
    refine (taylorOrderRegularizer_eq_zero_iff_isBigO (by simp)
      (kuttaRK3Tableau.explicitStep_zero_step _ 1) hcd).mpr ?_
    have hneg_fderiv : ∀ y : ℝ, HasFDerivAt (fun z : ℝ ↦ -z) (-(ContinuousLinearMap.id ℝ ℝ)) y :=
      fun y ↦ (ContinuousLinearMap.id ℝ ℝ).hasFDerivAt.neg
    have hjet2 : ODE.autonomousJet (fun y : ℝ ↦ -y) 2 = fun y : ℝ ↦ y := by
      ext y; rw [ODE.autonomousJet_two_of_hasFDerivAt (hneg_fderiv y)]; simp
    have hstep_eq_taylor : ∀ h : ℝ,
        kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1 =
          ODE.autonomousTaylorStep (fun y : ℝ ↦ -y) 3 1 h := fun h ↦ by
      rw [kuttaRK3Tableau_explicitStep_neg_id, ODE.autonomousTaylorStep_succ,
        ODE.autonomousTaylorStep_succ, ODE.autonomousTaylorStep_one,
        ODE.autonomousJet_succ _ 2, hjet2, fderiv_fun_id]
      norm_num; ring
    have hy_ode : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-(Real.exp (-t))) t :=
      fun t ↦ ((hasDerivAt_id t).fun_neg.exp).congr_deriv (by dsimp only [id]; ring)
    have hbig := ODE.isBigO_autonomousTaylorStep_sub_of_hasDerivAt
      (p := 3) (y₀ := (1 : ℝ)) contDiff_neg hy_ode (by simp)
    exact hbig.congr' (Eventually.of_forall fun h ↦ by dsimp only; rw [hstep_eq_taylor])
      EventuallyEq.rfl

/-- Because `taylorOrderRegularizer 3 > 0`, `finiteStepTunedRKNN` strictly fails to achieve
3rd-order (`O(h ^ 4)`) local truncation accuracy as `h → 0`. -/
theorem not_isBigO_finiteStepTunedRKNN_pow_four :
    ¬ ((fun h : ℝ ↦ finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 - Real.exp (-h)) =O[𝓝 0]
        fun h : ℝ ↦ h ^ 4) := by
  intro hbigO
  have hcd : ContDiffAt ℝ 4
      (fun h : ℝ ↦ Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1) 0 := by
    simp_rw [finiteStepTunedRKNN_step_neg_id]
    have hexp : ContDiff ℝ 4 (fun h : ℝ ↦ Real.exp (-h)) := Real.contDiff_exp.comp contDiff_neg
    have hpoly : ContDiff ℝ 4 (fun h : ℝ ↦ 1 - h + (finiteStepTunedCoeff / 3) * h ^ 2) :=
      (contDiff_const.sub contDiff_id).add (contDiff_const.mul (contDiff_id.pow 2))
    exact (hexp.sub hpoly).contDiffAt
  have hzero := (taylorOrderRegularizer_eq_zero_iff_isBigO (by simp)
    (finiteStepTunedRKNN.step_zero_step _ 1) hcd).mpr hbigO
  exact finiteStepTunedRKNN_taylorOrderRegularizer_pos.1.ne' hzero

/-- Small-step accuracy degradation: as `h → 0⁺` below the fixed tuning step `h_* = 1 / 10`,
`finiteStepTunedRKNN` becomes strictly less accurate than `kuttaRK3Tableau` on `y' = -y`, yielding
`1 < scaledSqLoss` for all sufficiently small `h > 0`. -/
theorem eventually_one_lt_scaledSqLoss_finiteStepTunedRKNN :
    ∀ᶠ h in 𝓝[>] (0 : ℝ),
      1 < scaledSqLoss (Real.exp (-h)) (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1)
        (kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1) := by
  let δ : ℝ := 1 / 2 - finiteStepTunedCoeff / 3
  have hδ_pos : 0 < δ := sub_pos.mpr finiteStepTunedCoeff_div_three_lt_half
  let h₀ : ℝ := min (3 * δ) (Real.sqrt (12 * δ))
  have hh₀_pos : 0 < h₀ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hh₀_pos] with h hh
  have hh_pos : 0 < h := hh.1
  have hh_lt3 : h < 3 * δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
  have hh_sq_lt : h ^ 2 < 12 * δ := by
    have hsq := (sq_lt_sq₀ hh_pos.le (Real.sqrt_nonneg _)).mpr
      (lt_of_lt_of_le hh.2 (min_le_right _ _))
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have href_pos : 0 < Real.exp (-h) - kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1 := by
    rw [kuttaRK3Tableau_explicitStep_neg_id]; linarith [cubic_lt_exp_neg hh_pos]
  have href_lt : Real.exp (-h) - kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1 <
      (δ / 2) * h ^ 2 := by
    rw [kuttaRK3Tableau_explicitStep_neg_id]
    have hmul : h ^ 2 * h ^ 2 < 12 * δ * h ^ 2 :=
      mul_lt_mul_of_pos_right hh_sq_lt (pow_pos hh_pos 2)
    linarith [exp_neg_lt_quartic hh_pos]
  have hhat_gt : (δ / 2) * h ^ 2 <
      Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 := by
    rw [finiteStepTunedRKNN_step_neg_id]
    have hlin_diff : (1 - h + h ^ 2 / 2 - h ^ 3 / 6) -
        (1 - h + (finiteStepTunedCoeff / 3) * h ^ 2) = (δ - h / 6) * h ^ 2 := by
      dsimp only [δ]; ring
    have hprod_gt : (δ / 2) * h ^ 2 < (δ - h / 6) * h ^ 2 :=
      mul_lt_mul_of_pos_right (by linarith) (pow_pos hh_pos 2)
    linarith [cubic_lt_exp_neg hh_pos]
  have hnorm_ref : ‖Real.exp (-h) - kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1‖ =
      Real.exp (-h) - kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1 :=
    Real.norm_of_nonneg href_pos.le
  have hhat_pos : 0 < Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 :=
    lt_trans (by positivity) hhat_gt
  have hnorm_hat : ‖Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1‖ =
      Real.exp (-h) - finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 :=
    Real.norm_of_nonneg hhat_pos.le
  rw [scaledSqLoss_apply, one_lt_div (sq_pos_of_pos (by rwa [hnorm_ref]))]
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by linarith)

/-- Trade-off between finite-step mean-squared error minimization and asymptotic Taylor-order
regularization on `y' = -y`: `finiteStepTunedRKNN` achieves exact zero `scaledSqLoss < 1` at
`h_* = 1 / 10`, yet incurs `0 < taylorOrderRegularizer 3`, fails `O(h ^ 4)` local order, and
degrades to `1 < scaledSqLoss` for all sufficiently small `h > 0`. -/
theorem finiteStepTunedRKNN_mse_vs_taylor_tradeoff :
    scaledSqLoss (Real.exp (-1 / 10))
        (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) (1 / 10) 1)
        (kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) (1 / 10) 1) = 0 ∧
      0 < taylorOrderRegularizer 3 (fun h : ℝ ↦ Real.exp (-h))
        (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y)) 1 ∧
      ¬ ((fun h : ℝ ↦ finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1 - Real.exp (-h)) =O[𝓝 0]
          fun h : ℝ ↦ h ^ 4) ∧
      ∀ᶠ h in 𝓝[>] (0 : ℝ),
        1 < scaledSqLoss (Real.exp (-h)) (finiteStepTunedRKNN.step (fun y : ℝ ↦ -y) h 1)
          (kuttaRK3Tableau.explicitStep (fun y : ℝ ↦ -y) h 1) :=
  ⟨finiteStepTunedRKNN_scaledSqLoss_at_tenth.2.2,
    finiteStepTunedRKNN_taylorOrderRegularizer_pos.1,
    not_isBigO_finiteStepTunedRKNN_pow_four,
    eventually_one_lt_scaledSqLoss_finiteStepTunedRKNN⟩

end ClassicalRK3AndTradeoff

end Papers.arxiv_2105_01303
