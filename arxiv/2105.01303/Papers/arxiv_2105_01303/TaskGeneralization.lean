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

public import Papers.arxiv_2105_01303.OutperformingRK

/-!
# Cross-Family Generalization and High-Order Task Specialization (`arXiv:2105.01303v3`, §4.2 & SM1)

Formalization under standard Lean axioms of Section 4.2 (*Generalization Across Task Families*) and
Supplementary Material SM1 (*4-Stage 6th-Order RK-NN on Quadratic Equations*) of *Personalized
Algorithm Generation: A Case Study in Learning ODE Integrators* by Yue Guo, Felix Dietrich, Tom
Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li
(`results.tex` and
`supplementary_materials.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Cross-family generalization vs. consistency** (`namespace Papers.arxiv_2105_01303`):
  - `isConsistentIntegrator_diagSquareOrder3RKNN_linearTask`,
    `diagSquareOrder3RKNN_step_linearTaskField`, `isBigO_diagSquareOrder3RKNN_linearTask_pow_three`,
    `not_isBigO_diagSquareOrder3RKNN_linearTask_pow_four`,
    `taylorOrderRegularizer_diagSquareOrder3RKNN_linearTask_pos`.
  - `linearSpecializedRKNN`, `linearSpecializedRKNN_readoutWeights_apply`,
    `linearSpecializedRKNN_isLinearAutonomousOrder_three`, `not_isOrderThree_linearSpecializedRKNN`,
    `isConsistentIntegrator_linearSpecializedRKNN`,
    `isBigO_linearSpecializedRKNN_linearTask_pow_four`,
    `taylorOrderRegularizer_linearSpecializedRKNN_linearTask_eq_zero`,
    `not_isBigO_linearSpecializedRKNN_squareTask_pow_four`,
    `taylorOrderRegularizer_linearSpecializedRKNN_squareTask_pos`.
- **Four-stage sixth-order RK-NN on scalar and arbitrary-dimension diagonal quadratic systems**:
  - `squareOrder6RKNN`, `squareOrder6RKNN_readoutWeights_apply`, `finrank_rknnWeights_four`,
    `four_stage_explicit_not_isLinearAutonomousOrder_five_and_six`, `squareOrder6RemainderPoly`,
    `squareOrder6RKNN_step_squareTask_sub_geom`, `isBigO_squareOrder6RKNN_step_sub`,
    `taylorOrderRegularizer_squareOrder6RKNN_eq_zero`,
    `isBigO_squareOrder6RKNN_diagSquareField_sub`.

## Source correspondence

- `results.tex` (Section 4.2 `results.tex:122–147`, Figure 3):
  `diagSquareOrder3RKNN_step_linearTaskField`,
  `not_isBigO_diagSquareOrder3RKNN_linearTask_pow_four`, `linearSpecializedRKNN`,
  `linearSpecializedRKNN_isLinearAutonomousOrder_three`, `not_isOrderThree_linearSpecializedRKNN`,
  `isBigO_linearSpecializedRKNN_linearTask_pow_four`,
  `not_isBigO_linearSpecializedRKNN_squareTask_pow_four`.
- `supplementary_materials.tex` (SM1, Eq. (40), Figure 11, `supplementary_materials.tex:22–42`):
  `squareOrder6RKNN`, `finrank_rknnWeights_four`,
  `four_stage_explicit_not_isLinearAutonomousOrder_five_and_six`,
  `squareOrder6RKNN_step_squareTask_sub_geom`, `isBigO_squareOrder6RKNN_step_sub`,
  `taylorOrderRegularizer_squareOrder6RKNN_eq_zero`, `isBigO_squareOrder6RKNN_diagSquareField_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_01303

open Filter Set Topology
open scoped Asymptotics ContDiff NNReal

/-! ### Section 4.2: Cross-Family Generalization Failure vs. Universal Consistency -/
section CrossFamilyGeneralization

private lemma isBigO_linearTaskExactSol_sub_cubic (a y₀ : ℝ) :
    (fun h : ℝ ↦ linearTaskExactSol a y₀ h -
        (1 - a * h + a ^ 2 * h ^ 2 / 2 - a ^ 3 * h ^ 3 / 6) * y₀) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 := by
  have hg := (ODE.isBigO_autonomousTaylorStep_sub_of_hasDerivAt
    (f := (id : ℝ → ℝ)) (p := 3) contDiff_id Real.hasDerivAt_exp Real.exp_zero).neg_left
  have hc : Continuous (fun h : ℝ ↦ -a * h) := by fun_prop
  have hp : (fun h : ℝ ↦ (-a * h) ^ 4) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 := by
    simp_rw [mul_pow]; exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 4) (𝓝 0)).const_mul_left _
  exact (((hg.comp_tendsto (by simpa only [mul_zero] using hc.tendsto 0)).trans hp).const_mul_left
    y₀).congr' (Eventually.of_forall fun h ↦ by
      dsimp only [Function.comp]
      rw [ODE.autonomousTaylorStep_def, linearTaskExactSol_apply]
      iterate 3 rw [Finset.sum_range_succ]
      rw [Finset.sum_range_one]; simp only [ODE.autonomousJet_id, smul_eq_mul]
      norm_num; ring) .rfl

/-- `diagSquareOrder3RKNN` remains universally consistent on every `linearTaskField a`. -/
theorem isConsistentIntegrator_diagSquareOrder3RKNN_linearTask (a : ℝ) :
    IsConsistentIntegrator (diagSquareOrder3RKNN.step (linearTaskField a))
      (TauCeti.flowOfLipschitz (linearTaskField a) (lipschitzWith_linearTaskField a)) :=
  diagSquareOrder3RKNN.isConsistentIntegrator_step (lipschitzWith_linearTaskField a)
/-- Closed-form quadratic step of `diagSquareOrder3RKNN` on `linearTaskField a`. -/
theorem diagSquareOrder3RKNN_step_linearTaskField (a h y₀ : ℝ) :
    diagSquareOrder3RKNN.step (linearTaskField a) h y₀ =
      (1 - a * h + (1 / 2) * a ^ 2 * h ^ 2) * y₀ := by
  let T := diagSquareOrder3RKNN.toButcherTableau
  have hst0 : T.explicitStages (linearTaskField a) h y₀ 0 = y₀ := T.explicitStages_zero _ h y₀
  have hst1 : T.explicitStages (linearTaskField a) h y₀ 1 = (1 - 2 * a * h) * y₀ := by
    rw [T.explicitStages_apply, Fin.sum_univ_two, hst0]
    have hm10 : T.matrix 1 0 = 2 := by simp [T, diagSquareOrder3RKNN_def]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte, lt_self_iff_false,
      smul_eq_mul, add_zero, hm10, linearTaskField_apply]; ring
  rw [RKNNWeights.step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two]
  change y₀ + h * (T.weights 0 * linearTaskField a (T.explicitStages (linearTaskField a) h y₀ 0) +
      T.weights 1 * linearTaskField a (T.explicitStages (linearTaskField a) h y₀ 1)) = _
  have hw0 : T.weights 0 = 3 / 4 := by
    dsimp only [T]; rw [RKNNWeights.toButcherTableau_weights]
    exact diagSquareOrder3RKNN_readoutWeights_zero
  have hw1 : T.weights 1 = 1 / 4 := by
    dsimp only [T]; rw [RKNNWeights.toButcherTableau_weights]
    exact diagSquareOrder3RKNN_readoutWeights_one
  rw [hw0, hw1, hst0, hst1, linearTaskField_apply, linearTaskField_apply]; ring
/-- On `linearTaskField a`, `diagSquareOrder3RKNN` achieves `O(h ^ 3)` local truncation error. -/
theorem isBigO_diagSquareOrder3RKNN_linearTask_pow_three (a y₀ : ℝ) :
    (fun h : ℝ ↦ diagSquareOrder3RKNN.step (linearTaskField a) h y₀ -
        linearTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
  let cub : ℝ → ℝ := fun h ↦ (1 - a * h + a ^ 2 * h ^ 2 / 2 - a ^ 3 * h ^ 3 / 6) * y₀
  have heq : ∀ h : ℝ, diagSquareOrder3RKNN.step (linearTaskField a) h y₀ - cub h =
      (a ^ 3 * y₀ / 6) * h ^ 3 := fun h ↦ by
    dsimp only [cub]; rw [diagSquareOrder3RKNN_step_linearTaskField]; ring
  have hlead : (fun h : ℝ ↦ diagSquareOrder3RKNN.step (linearTaskField a) h y₀ - cub h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 3 := by
    simp_rw [heq]; exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
  exact (hlead.sub ((isBigO_linearTaskExactSol_sub_cubic a y₀).trans
      (isBigO_pow_of_le (by omega)))).congr'
    (Eventually.of_forall fun h ↦ by dsimp only [cub]; ring) .rfl
/-- For `a ≠ 0` and `y₀ ≠ 0`, `diagSquareOrder3RKNN` fails `O(h ^ 4)` on `linearTaskField a`. -/
theorem not_isBigO_diagSquareOrder3RKNN_linearTask_pow_four {a y₀ : ℝ}
    (ha : a ≠ 0) (hy₀ : y₀ ≠ 0) :
    ¬ ((fun h : ℝ ↦ diagSquareOrder3RKNN.step (linearTaskField a) h y₀ -
        linearTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4) := fun hO ↦
  div_ne_zero (mul_ne_zero (pow_ne_zero 3 ha) hy₀) (by norm_num)
    ((cubic_poly_isBigO_pow_four_iff 0 0 (a ^ 3 * y₀ / 6)).mp
      ((hO.add (isBigO_linearTaskExactSol_sub_cubic a y₀)).congr' (Eventually.of_forall fun h ↦ by
        dsimp only; rw [diagSquareOrder3RKNN_step_linearTaskField]; ring) .rfl)).2.2
/-- For `a ≠ 0` and `y₀ ≠ 0`, `diagSquareOrder3RKNN` has `0 < taylorOrderRegularizer 3` on
`linearTaskField a`. -/
theorem taylorOrderRegularizer_diagSquareOrder3RKNN_linearTask_pos {a y₀ : ℝ}
    (ha : a ≠ 0) (hy₀ : y₀ ≠ 0) :
    0 < taylorOrderRegularizer 3 (linearTaskExactSol a y₀)
      (diagSquareOrder3RKNN.step (linearTaskField a)) y₀ := by
  refine lt_of_le_of_ne (taylorOrderRegularizer_nonneg 3 _ _ _) (Ne.symm fun hzero ↦ ?_)
  have hcd : ContDiffAt ℝ 4 (fun h : ℝ ↦ linearTaskExactSol a y₀ h -
      diagSquareOrder3RKNN.step (linearTaskField a) h y₀) 0 := by
    simp_rw [linearTaskExactSol_apply, diagSquareOrder3RKNN_step_linearTaskField]; fun_prop
  exact not_isBigO_diagSquareOrder3RKNN_linearTask_pow_four ha hy₀
    ((taylorOrderRegularizer_eq_zero_iff_isBigO (linearTaskExactSol_zero a y₀)
      (diagSquareOrder3RKNN.step_zero_step (linearTaskField a) y₀) hcd).mp hzero)

/-- Three-stage `RKNNWeights 3` specialized to linear autonomous ODEs (`(1; 1/3, 2/3)`). -/
noncomputable def linearSpecializedRKNN : RKNNWeights 3 where
  stageCoeff i j := match i.1, j.1.1 with | 1, 0 => 1 | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0
  logits := ![Real.log 2, 0, 0]
lemma linearSpecializedRKNN_def :
    linearSpecializedRKNN = ⟨fun i j ↦ match i.1, j.1.1 with
        | 1, 0 => 1 | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0, ![Real.log 2, 0, 0]⟩ := by rfl
@[grind =] lemma linearSpecializedRKNN_readoutWeights_apply (i : Fin 3) :
    linearSpecializedRKNN.readoutWeights i = ![1 / 2, 1 / 4, 1 / 4] i := by
  have hs : (∑ j : Fin 3, Real.exp (linearSpecializedRKNN.logits j)) = 4 := by
    rw [Fin.sum_univ_three, show linearSpecializedRKNN.logits 0 = Real.log 2 from rfl,
      show linearSpecializedRKNN.logits 1 = 0 from rfl,
      show linearSpecializedRKNN.logits 2 = 0 from rfl, Real.exp_log (by positivity), Real.exp_zero]
    norm_num
  rw [RKNNWeights.readoutWeights_eq_exp_div, hs]
  fin_cases i
  · change Real.exp (Real.log 2) / 4 = 1 / 2; rw [Real.exp_log (by positivity)]; norm_num
  · change Real.exp 0 / 4 = 1 / 4; norm_num
  · change Real.exp 0 / 4 = 1 / 4; norm_num

/-- `linearSpecializedRKNN.toButcherTableau` achieves `IsLinearAutonomousOrder 3`. -/
theorem linearSpecializedRKNN_isLinearAutonomousOrder_three :
    linearSpecializedRKNN.toButcherTableau.IsLinearAutonomousOrder 3 := by
  have hw : ∀ i, linearSpecializedRKNN.toButcherTableau.weights i = ![1 / 2, 1 / 4, 1 / 4] i :=
    fun i ↦ by rw [linearSpecializedRKNN.toButcherTableau_weights,
      linearSpecializedRKNN_readoutWeights_apply]
  have hm : ∀ i j : Fin 3, linearSpecializedRKNN.toButcherTableau.matrix i j =
      match i.1, j.1 with | 1, 0 => 1 | 2, 0 => 1 / 3 | 2, 1 => 2 / 3 | _, _ => 0 := by
    intro i j
    rw [RKNNWeights.toButcherTableau_matrix_apply]
    fin_cases i <;> fin_cases j <;> simp [linearSpecializedRKNN]
  rw [ButcherTableau.isLinearAutonomousOrder_iff]
  intro l hl; rw [Finset.mem_range] at hl; interval_cases l
  · simp only [ButcherTableau.iterStageCoeff_zero, mul_one, Fin.sum_univ_three, hw]; norm_num
  · simp only [ButcherTableau.iterStageCoeff_one, Fin.sum_univ_three, hm, hw]; norm_num
  · change ∑ i : Fin 3, linearSpecializedRKNN.toButcherTableau.weights i *
        linearSpecializedRKNN.toButcherTableau.iterStageCoeff i (1 + 1) =
      1 / ((2 + 1).factorial : ℝ)
    simp only [ButcherTableau.iterStageCoeff_succ, Fin.sum_univ_three, hm, hw]; norm_num
/-- `linearSpecializedRKNN.toButcherTableau` violates classical general-ODE `IsOrderThree`. -/
theorem not_isOrderThree_linearSpecializedRKNN :
    ¬ linearSpecializedRKNN.toButcherTableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]; rintro ⟨_, hquad, _⟩; rw [Fin.sum_univ_three] at hquad
  have hw : ∀ i, linearSpecializedRKNN.toButcherTableau.weights i = ![1 / 2, 1 / 4, 1 / 4] i :=
    fun i ↦ by rw [linearSpecializedRKNN.toButcherTableau_weights,
      linearSpecializedRKNN_readoutWeights_apply]
  have hn0 : linearSpecializedRKNN.toButcherTableau.nodes 0 = 0 := by
    rw [RKNNWeights.toButcherTableau_nodes_apply, Fin.sum_univ_three]; simp
  have hn1 : linearSpecializedRKNN.toButcherTableau.nodes 1 = 1 := by
    rw [RKNNWeights.toButcherTableau_nodes_apply, Fin.sum_univ_three]
    simp [show linearSpecializedRKNN.stageCoeff 1 ⟨0, by decide⟩ = 1 from rfl]
  have hn2 : linearSpecializedRKNN.toButcherTableau.nodes 2 = 1 := by
    rw [RKNNWeights.toButcherTableau_nodes_apply, Fin.sum_univ_three]
    simp [show linearSpecializedRKNN.stageCoeff 2 ⟨0, by decide⟩ = 1 / 3 from rfl,
      show linearSpecializedRKNN.stageCoeff 2 ⟨1, by decide⟩ = 2 / 3 from rfl]; norm_num
  rw [hw 0, hw 1, hw 2, hn0, hn1, hn2] at hquad; norm_num at hquad
/-- Universal consistency of `linearSpecializedRKNN` on every globally Lipschitz ODE. -/
theorem isConsistentIntegrator_linearSpecializedRKNN {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v) :
    IsConsistentIntegrator (linearSpecializedRKNN.step v) (TauCeti.flowOfLipschitz v hv) :=
  linearSpecializedRKNN.isConsistentIntegrator_step hv

private lemma linearSpecializedRKNN_step_linearTaskField (a h y₀ : ℝ) :
    linearSpecializedRKNN.step (linearTaskField a) h y₀ =
      (1 - a * h + a ^ 2 * h ^ 2 / 2 - a ^ 3 * h ^ 3 / 6) * y₀ := by
  let A : Module.End ℝ ℝ := LinearMap.mulLeft ℝ (-a)
  have hs := linearSpecializedRKNN.toButcherTableau.explicitStep_linearMap_eq_taylor
    linearSpecializedRKNN.toButcherTableau_isExplicit
    linearSpecializedRKNN_isLinearAutonomousOrder_three A h y₀
  have hfun : (fun y ↦ A y) = linearTaskField a :=
    funext fun y ↦ by rw [linearTaskField_apply]; rfl
  rw [RKNNWeights.step_apply, ← hfun]
  rw [hs, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    show (A ^ 0) y₀ = y₀ from rfl, show (A ^ 1) y₀ = -a * y₀ from rfl,
    show (A ^ 2) y₀ = a ^ 2 * y₀ by change -a * (-a * y₀) = a ^ 2 * y₀; ring,
    show (A ^ 3) y₀ = -a ^ 3 * y₀ by change -a * (-a * (-a * y₀)) = -a ^ 3 * y₀; ring]
  norm_num; ring
/-- On every `linearTaskField a`, `linearSpecializedRKNN` achieves `O(h ^ 4)` local error. -/
theorem isBigO_linearSpecializedRKNN_linearTask_pow_four (a y₀ : ℝ) :
    (fun h : ℝ ↦ linearSpecializedRKNN.step (linearTaskField a) h y₀ -
        linearTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 :=
  (isBigO_linearTaskExactSol_sub_cubic a y₀).neg_left.congr' (Eventually.of_forall fun h ↦ by
    dsimp only; rw [linearSpecializedRKNN_step_linearTaskField]; ring) .rfl
/-- On every `linearTaskField a`, `linearSpecializedRKNN` annihilates `taylorOrderRegularizer 3`. -/
theorem taylorOrderRegularizer_linearSpecializedRKNN_linearTask_eq_zero (a y₀ : ℝ) :
    taylorOrderRegularizer 3 (linearTaskExactSol a y₀)
      (linearSpecializedRKNN.step (linearTaskField a)) y₀ = 0 := by
  have hcd : ContDiffAt ℝ 4 (fun h : ℝ ↦ linearTaskExactSol a y₀ h -
      linearSpecializedRKNN.step (linearTaskField a) h y₀) 0 := by
    simp_rw [linearTaskExactSol_apply, linearSpecializedRKNN_step_linearTaskField]; fun_prop
  exact (taylorOrderRegularizer_eq_zero_iff_isBigO (linearTaskExactSol_zero a y₀)
    (linearSpecializedRKNN.step_zero_step (linearTaskField a) y₀) hcd).mpr
    (isBigO_linearSpecializedRKNN_linearTask_pow_four a y₀)

private noncomputable def linSpecRemPoly (r : ℝ) : ℝ :=
  1 + 7 / 9 * r + 4 / 9 * r ^ 2 + 1 / 9 * r ^ 3
private lemma linSpecRemPoly_apply (r : ℝ) :
    linSpecRemPoly r = 1 + 7 / 9 * r + 4 / 9 * r ^ 2 + 1 / 9 * r ^ 3 := by rfl
private lemma linearSpecializedRKNN_step_squareTaskField_sub_cubic (a h y₀ : ℝ) :
    linearSpecializedRKNN.step (squareTaskField a) h y₀ -
        (y₀ - a * y₀ ^ 2 * h + a ^ 2 * y₀ ^ 3 * h ^ 2 - a ^ 3 * y₀ ^ 4 * h ^ 3) =
      -(1 / 6 * a ^ 3 * y₀ ^ 4) * h ^ 3 +
        y₀ * (-a * y₀ * h) ^ 4 * linSpecRemPoly (-a * y₀ * h) := by
  let T := linearSpecializedRKNN.toButcherTableau
  have hw : ∀ i, T.weights i = ![1 / 2, 1 / 4, 1 / 4] i := fun i ↦ by
    rw [linearSpecializedRKNN.toButcherTableau_weights, linearSpecializedRKNN_readoutWeights_apply]
  have hst0 : T.explicitStages (squareTaskField a) h y₀ 0 = y₀ := T.explicitStages_zero _ h y₀
  have hm10 : T.matrix 1 0 = 1 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, linearSpecializedRKNN]
  have hm20 : T.matrix 2 0 = 1 / 3 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, linearSpecializedRKNN]
  have hm21 : T.matrix 2 1 = 2 / 3 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, linearSpecializedRKNN]
  have hst1 : T.explicitStages (squareTaskField a) h y₀ 1 = y₀ - a * y₀ ^ 2 * h := by
    rw [T.explicitStages_apply, Fin.sum_univ_three, hst0]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_lt_one, ↓reduceIte,
      lt_self_iff_false, Nat.not_lt.mpr (by omega : 1 ≤ 2), smul_eq_mul, add_zero, hm10,
      squareTaskField_apply]; ring
  have hst2 : T.explicitStages (squareTaskField a) h y₀ 2 =
      y₀ - a * y₀ ^ 2 * h + 4 / 3 * a ^ 2 * y₀ ^ 3 * h ^ 2 - 2 / 3 * a ^ 3 * y₀ ^ 4 * h ^ 3 := by
    rw [T.explicitStages_apply, Fin.sum_univ_three, hst0, hst1]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, zero_lt_two, one_lt_two,
      ↓reduceIte, lt_self_iff_false, smul_eq_mul, add_zero, hm20, hm21, squareTaskField_apply]; ring
  rw [RKNNWeights.step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three]
  change (y₀ + h * (T.weights 0 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 0) +
      T.weights 1 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 1) +
      T.weights 2 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 2))) - _ = _
  rw [hw 0, hw 1, hw 2, hst0, hst1, hst2, linSpecRemPoly_apply]; norm_num [squareTaskField_apply]
  ring
/-- For `a ≠ 0` and `y₀ ≠ 0`, `linearSpecializedRKNN` fails `O(h ^ 4)` on `squareTaskField a`. -/
theorem not_isBigO_linearSpecializedRKNN_squareTask_pow_four {a y₀ : ℝ}
    (ha : a ≠ 0) (hy₀ : y₀ ≠ 0) :
    ¬ ((fun h : ℝ ↦ linearSpecializedRKNN.step (squareTaskField a) h y₀ -
        squareTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4) := by
  intro hO
  let cub : ℝ → ℝ := fun h ↦ y₀ - a * y₀ ^ 2 * h + a ^ 2 * y₀ ^ 3 * h ^ 2 - a ^ 3 * y₀ ^ 4 * h ^ 3
  have hcub := (hO.add (isBigO_squareTaskExactSol_sub_cubic a hy₀)).congr'
    (Eventually.of_forall fun h ↦ show
      (linearSpecializedRKNN.step (squareTaskField a) h y₀ - squareTaskExactSol a y₀ h) +
        (squareTaskExactSol a y₀ h - cub h) =
        linearSpecializedRKNN.step (squareTaskField a) h y₀ - cub h by ring) .rfl
  have hQ : Continuous (fun h : ℝ ↦ y₀ * (-a * y₀) ^ 4 * linSpecRemPoly (-a * y₀ * h)) := by
    simp_rw [linSpecRemPoly_apply]; fun_prop
  have hmon : (fun h : ℝ ↦ -(1 / 6 * a ^ 3 * y₀ ^ 4) * h ^ 3) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 :=
    (hcub.sub (mul_pow_isBigO hQ.continuousAt 4)).congr' (Eventually.of_forall fun h ↦ by
      dsimp only [cub]; rw [linearSpecializedRKNN_step_squareTaskField_sub_cubic]; ring) .rfl
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha))
    (pow_ne_zero 4 hy₀)) (apply_zero_eq_zero_of_mul_pow_isBigO continuousAt_const hmon)
/-- For `a ≠ 0` and `y₀ ≠ 0`, `linearSpecializedRKNN` has `0 < taylorOrderRegularizer 3` on
`squareTaskField a`. -/
theorem taylorOrderRegularizer_linearSpecializedRKNN_squareTask_pos {a y₀ : ℝ}
    (ha : a ≠ 0) (hy₀ : y₀ ≠ 0) :
    0 < taylorOrderRegularizer 3 (squareTaskExactSol a y₀)
      (linearSpecializedRKNN.step (squareTaskField a)) y₀ := by
  refine lt_of_le_of_ne (taylorOrderRegularizer_nonneg 3 _ _ _) (Ne.symm fun hzero ↦ ?_)
  have hcd : ContDiff ℝ 4 (fun h : ℝ ↦ linearSpecializedRKNN.step (squareTaskField a) h y₀) := by
    have heq : (fun h : ℝ ↦ linearSpecializedRKNN.step (squareTaskField a) h y₀) =
        fun h : ℝ ↦ (y₀ - a * y₀ ^ 2 * h + a ^ 2 * y₀ ^ 3 * h ^ 2 - a ^ 3 * y₀ ^ 4 * h ^ 3) +
          (-(1 / 6 * a ^ 3 * y₀ ^ 4) * h ^ 3 +
            y₀ * (-a * y₀ * h) ^ 4 * linSpecRemPoly (-a * y₀ * h)) :=
      funext fun h ↦ by linarith [linearSpecializedRKNN_step_squareTaskField_sub_cubic a h y₀]
    rw [heq]; simp_rw [linSpecRemPoly_apply]; fun_prop
  exact not_isBigO_linearSpecializedRKNN_squareTask_pow_four ha hy₀
    ((taylorOrderRegularizer_eq_zero_iff_isBigO (squareTaskExactSol_zero a y₀)
      (linearSpecializedRKNN.step_zero_step (squareTaskField a) y₀)
      ((contDiffAt_squareTaskExactSol_zero (a := a) hy₀ 4).sub hcd.contDiffAt)).mp hzero)

end CrossFamilyGeneralization

/-! ### Supplementary Material SM1: Four-Stage Sixth-Order RK-NN on the Square Task Family -/
section FourStageOrderSix

/-- Four-stage, 10-parameter `RKNNWeights 4` achieving 6th-order (`O(h ^ 7)`) local accuracy on
`squareTaskField`, with readout weights `(7/16, 5/16, 3/16, 1/16)`. -/
noncomputable def squareOrder6RKNN : RKNNWeights 4 where
  stageCoeff i j := match i.1, j.1.1 with
    | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2
    | 3, 0 => -1 / 2 | 3, 1 => -1 | 3, 2 => 3 / 2 | _, _ => 0
  logits := ![Real.log 7, Real.log 5, Real.log 3, 0]
lemma squareOrder6RKNN_def :
    squareOrder6RKNN = ⟨fun i j ↦ match i.1, j.1.1 with
        | 1, 0 => 1 | 2, 0 => 1 / 2 | 2, 1 => 1 / 2
        | 3, 0 => -1 / 2 | 3, 1 => -1 | 3, 2 => 3 / 2 | _, _ => 0,
      ![Real.log 7, Real.log 5, Real.log 3, 0]⟩ := by rfl
@[grind =] lemma squareOrder6RKNN_readoutWeights_apply (i : Fin 4) :
    squareOrder6RKNN.readoutWeights i = ![7 / 16, 5 / 16, 3 / 16, 1 / 16] i := by
  have hs : (∑ j : Fin 4, Real.exp (squareOrder6RKNN.logits j)) = 16 := by
    rw [Fin.sum_univ_four, show squareOrder6RKNN.logits 0 = Real.log 7 from rfl,
      show squareOrder6RKNN.logits 1 = Real.log 5 from rfl,
      show squareOrder6RKNN.logits 2 = Real.log 3 from rfl,
      show squareOrder6RKNN.logits 3 = 0 from rfl, Real.exp_log (by positivity),
      Real.exp_log (by positivity), Real.exp_log (by positivity), Real.exp_zero]; norm_num
  rw [RKNNWeights.readoutWeights_eq_exp_div, hs]
  fin_cases i
  · change Real.exp (Real.log 7) / 16 = 7 / 16; rw [Real.exp_log (by positivity)]
  · change Real.exp (Real.log 5) / 16 = 5 / 16; rw [Real.exp_log (by positivity)]
  · change Real.exp (Real.log 3) / 16 = 3 / 16; rw [Real.exp_log (by positivity)]
  · change Real.exp 0 / 16 = 1 / 16; rw [Real.exp_zero]
/-- A 4-stage `RKNNWeights 4` network has `10` trainable scalar parameters. -/
theorem finrank_rknnWeights_four : Module.finrank ℝ (RKNNWeights 4) = 10 := by
  rw [finrank_rknnWeights]
/-- No 4-stage explicit `ButcherTableau 4` can achieve `IsLinearAutonomousOrder 5` or `6`. -/
theorem four_stage_explicit_not_isLinearAutonomousOrder_five_and_six {T : ButcherTableau 4}
    (hT : T.IsExplicit) : ¬ T.IsLinearAutonomousOrder 5 ∧ ¬ T.IsLinearAutonomousOrder 6 :=
  ⟨ButcherTableau.not_isLinearAutonomousOrder_of_lt hT (by omega),
    ButcherTableau.not_isLinearAutonomousOrder_of_lt hT (by omega)⟩

/-- Explicit degree-8 remainder polynomial `P(r)` for the `r ^ 7` tail of `squareOrder6RKNN`. -/
noncomputable def squareOrder6RemainderPoly (r : ℝ) : ℝ :=
  25 / 16 + 153 / 64 * r + 177 / 64 * r ^ 2 + 153 / 64 * r ^ 3 + 201 / 128 * r ^ 4 +
    99 / 128 * r ^ 5 + 9 / 32 * r ^ 6 + 9 / 128 * r ^ 7 + 9 / 1024 * r ^ 8
lemma squareOrder6RemainderPoly_def :
    squareOrder6RemainderPoly = fun r : ℝ ↦
      25 / 16 + 153 / 64 * r + 177 / 64 * r ^ 2 + 153 / 64 * r ^ 3 + 201 / 128 * r ^ 4 +
        99 / 128 * r ^ 5 + 9 / 32 * r ^ 6 + 9 / 128 * r ^ 7 + 9 / 1024 * r ^ 8 := by rfl
@[simp, grind =] lemma squareOrder6RemainderPoly_apply (r : ℝ) :
    squareOrder6RemainderPoly r =
      25 / 16 + 153 / 64 * r + 177 / 64 * r ^ 2 + 153 / 64 * r ^ 3 + 201 / 128 * r ^ 4 +
        99 / 128 * r ^ 5 + 9 / 32 * r ^ 6 + 9 / 128 * r ^ 7 + 9 / 1024 * r ^ 8 := by rfl
/-- Exact 6th-order geometric-series agreement of `squareOrder6RKNN.step` on `squareTaskField a`. -/
theorem squareOrder6RKNN_step_squareTask_sub_geom (a h y₀ : ℝ) :
    squareOrder6RKNN.step (squareTaskField a) h y₀ -
        y₀ * (∑ k ∈ Finset.range 7, (-a * y₀ * h) ^ k) =
      y₀ * (-a * y₀ * h) ^ 7 * squareOrder6RemainderPoly (-a * y₀ * h) := by
  let T := squareOrder6RKNN.toButcherTableau
  let r : ℝ := -a * y₀ * h
  have hw : ∀ i, T.weights i = ![7 / 16, 5 / 16, 3 / 16, 1 / 16] i := fun i ↦ by
    rw [squareOrder6RKNN.toButcherTableau_weights, squareOrder6RKNN_readoutWeights_apply]
  rcases (⟨rfl, rfl, rfl, rfl⟩ :
      (0 : Fin 4).1 = 0 ∧ (1 : Fin 4).1 = 1 ∧ (2 : Fin 4).1 = 2 ∧ (3 : Fin 4).1 = 3) with
    ⟨hv0, hv1, hv2, hv3⟩
  have hm10 : T.matrix 1 0 = 1 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hm20 : T.matrix 2 0 = 1 / 2 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hm21 : T.matrix 2 1 = 1 / 2 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hm30 : T.matrix 3 0 = -1 / 2 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hm31 : T.matrix 3 1 = -1 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hm32 : T.matrix 3 2 = 3 / 2 := by
    simp [T, RKNNWeights.toButcherTableau_matrix_apply, squareOrder6RKNN]
  have hst0 : T.explicitStages (squareTaskField a) h y₀ 0 = y₀ := T.explicitStages_zero _ h y₀
  have hst1 : T.explicitStages (squareTaskField a) h y₀ 1 = y₀ * (1 + r) := by
    rw [T.explicitStages_apply, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hst0, hm10]
    norm_num [smul_eq_mul, squareTaskField_apply]; dsimp only [r]; ring
  have hst2 : T.explicitStages (squareTaskField a) h y₀ 2 =
      y₀ * (1 + r + r ^ 2 + 1 / 2 * r ^ 3) := by
    rw [T.explicitStages_apply, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hst0, hst1, hm20, hm21]
    norm_num [smul_eq_mul, squareTaskField_apply]; dsimp only [r]; ring
  have hst3 : T.explicitStages (squareTaskField a) h y₀ 3 =
      y₀ * (1 + r ^ 2 + 7 / 2 * r ^ 3 + 9 / 2 * r ^ 4 + 3 * r ^ 5 + 3 / 2 * r ^ 6 +
        3 / 8 * r ^ 7) := by
    rw [T.explicitStages_apply, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hst0, hst1, hst2, hm30,
      hm31, hm32]; norm_num [smul_eq_mul, squareTaskField_apply]; dsimp only [r]; ring
  rw [RKNNWeights.step_apply, ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four]
  change (y₀ + h * (T.weights 0 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 0) +
      T.weights 1 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 1) +
      T.weights 2 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 2) +
      T.weights 3 * squareTaskField a (T.explicitStages (squareTaskField a) h y₀ 3))) -
      y₀ * (∑ k ∈ Finset.range 7, r ^ k) = y₀ * r ^ 7 * squareOrder6RemainderPoly r
  rw [hw 0, hw 1, hw 2, hw 3, hst0, hst1, hst2, hst3, squareOrder6RemainderPoly_apply]
  norm_num [squareTaskField_apply]
  iterate 6 rw [Finset.sum_range_succ]
  rw [Finset.sum_range_one]; dsimp only [r]; ring
/-- Sixth-order (`O(h ^ 7)`) local accuracy of `squareOrder6RKNN` on `squareTaskField a`. -/
theorem isBigO_squareOrder6RKNN_step_sub (a : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (fun h : ℝ ↦ squareOrder6RKNN.step (squareTaskField a) h y₀ -
        squareTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 7 := by
  let geom6 : ℝ → ℝ := fun h ↦ y₀ * (∑ k ∈ Finset.range 7, (-a * y₀ * h) ^ k)
  have hpoly : Continuous (fun h : ℝ ↦
      y₀ * (-a * y₀) ^ 7 * squareOrder6RemainderPoly (-a * y₀ * h)) := by
    simp_rw [squareOrder6RemainderPoly_apply]; fun_prop
  have hsg := (mul_pow_isBigO hpoly.continuousAt 7).congr' (Eventually.of_forall fun h ↦
    show y₀ * (-a * y₀) ^ 7 * squareOrder6RemainderPoly (-a * y₀ * h) * h ^ 7 =
      squareOrder6RKNN.step (squareTaskField a) h y₀ - geom6 h by
      dsimp only [geom6]; rw [squareOrder6RKNN_step_squareTask_sub_geom, mul_pow]; ring) .rfl
  have hden : Continuous (fun h : ℝ ↦ 1 + a * y₀ * h) := by fun_prop
  have hca : ContinuousAt (fun h : ℝ ↦ -((-a) ^ 7 * y₀ ^ 8 / (1 + a * y₀ * h))) 0 :=
    (continuousAt_const.div hden.continuousAt (by simp)).neg
  have h0_ne : (fun h : ℝ ↦ 1 + a * y₀ * h) 0 ≠ 0 := by simp
  have hgs := (mul_pow_isBigO hca 7).congr'
    ((hden.continuousAt.eventually_ne h0_ne).mono fun h hd ↦
      show -((-a) ^ 7 * y₀ ^ 8 / (1 + a * y₀ * h)) * h ^ 7 =
          geom6 h - squareTaskExactSol a y₀ h by
        have h1 := geom_sum_sub_inv_eq 6 (c := -a) hy₀ (by simpa [sub_neg_eq_add] using hd)
        have hs : (y₀⁻¹ - (-a) * h)⁻¹ = squareTaskExactSol a y₀ h := by
          rw [squareTaskExactSol_apply]; congr 1; ring
        dsimp only [geom6]; rw [hs, show 1 - (-a) * y₀ * h = 1 + a * y₀ * h by ring] at h1
        exact h1.symm) .rfl
  exact (hsg.add hgs).congr' (Eventually.of_forall fun h ↦ by dsimp only; ring) .rfl
/-- `squareOrder6RKNN.step` annihilates `taylorOrderRegularizer 6` on `squareTaskField a`. -/
theorem taylorOrderRegularizer_squareOrder6RKNN_eq_zero (a : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    taylorOrderRegularizer 6 (squareTaskExactSol a y₀)
      (squareOrder6RKNN.step (squareTaskField a)) y₀ = 0 := by
  have hcd : ContDiff ℝ 7 (fun h : ℝ ↦ squareOrder6RKNN.step (squareTaskField a) h y₀) := by
    have heq : (fun h : ℝ ↦ squareOrder6RKNN.step (squareTaskField a) h y₀) =
        fun h : ℝ ↦ y₀ * (∑ k ∈ Finset.range 7, (-a * y₀ * h) ^ k) +
          y₀ * (-a * y₀ * h) ^ 7 * squareOrder6RemainderPoly (-a * y₀ * h) := funext fun h ↦ by
      linarith [squareOrder6RKNN_step_squareTask_sub_geom a h y₀]
    rw [heq]; simp_rw [squareOrder6RemainderPoly_apply]
    exact (contDiff_const.mul (ContDiff.sum fun k _ ↦ (contDiff_const.mul contDiff_id).pow k)).add
      (by fun_prop)
  exact (taylorOrderRegularizer_eq_zero_iff_isBigO (squareTaskExactSol_zero a y₀)
    (squareOrder6RKNN.step_zero_step (squareTaskField a) y₀)
    ((contDiffAt_squareTaskExactSol_zero (a := a) hy₀ 7).sub hcd.contDiffAt)).mpr
    (isBigO_squareOrder6RKNN_step_sub a hy₀)
/-- Arbitrary-dimension 6th-order (`O(h ^ 7)`) local accuracy of `squareOrder6RKNN` on
`diagSquareField b` across `EuclideanSpace ℝ (Fin d)` whenever `∀ i, y₀.ofLp i ≠ 0`. -/
theorem isBigO_squareOrder6RKNN_diagSquareField_sub {d : ℕ} (b : Fin d → ℝ)
    {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : ∀ i : Fin d, y₀.ofLp i ≠ 0) :
    (fun h : ℝ ↦ squareOrder6RKNN.step (diagSquareField b) h y₀ -
        diagSquareExactSol b y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 7 := by
  have hpi : (fun h : ℝ ↦ fun i : Fin d ↦ (squareOrder6RKNN.step (diagSquareField b) h y₀ -
        diagSquareExactSol b y₀ h).ofLp i) =O[𝓝 0] fun h : ℝ ↦ h ^ 7 :=
    Asymptotics.isBigO_pi.mpr fun i ↦ (isBigO_squareOrder6RKNN_step_sub (-b i) (hy₀ i)).congr'
      (Eventually.of_forall fun h ↦ by
        dsimp only; rw [PiLp.sub_apply, step_diagSquareField_ofLp, diagSquareExactSol_ofLp_apply]
        have hf : (fun u : ℝ ↦ b i * u ^ 2) = squareTaskField (-b i) := by
          ext u; simp [squareTaskField_apply]
        have hs : ((y₀.ofLp i)⁻¹ - b i * h)⁻¹ = squareTaskExactSol (-b i) (y₀.ofLp i) h := by
          rw [squareTaskExactSol_apply]; congr 1; ring
        rw [hf, hs]) .rfl
  exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.isBigO_comp _ (𝓝 0)).trans hpi

end FourStageOrderSix

end Papers.arxiv_2105_01303
