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

public import Papers.arxiv_2105_01303.HighDimComplexity
public import Papers.arxiv_2105_01303.ClassicalTableaus

/-!
# Task-Specialized RK-NN Integrators Outperforming Classical Order Barriers (`arXiv:2105.01303v3`)

Formalization under standard Lean axioms of Sections 4.1 and 4.3 of
*Personalized Algorithm Generation: A Case Study in Learning ODE Integrators* by Yue Guo, Felix
Dietrich, Tom Bertalan, Danimir T. Doncevic, Manuel Dahmen, Ioannis G. Kevrekidis, and Qianxiao Li
(`results.tex`, `arXiv:2105.01303v3`).

## Main declarations

- **Scalar task families** (`namespace Papers.arxiv_2105_01303`): `linearTaskField`,
  `linearTaskExactSol`, `squareTaskField`, `squareTaskExactSol`, `trainingStepInterval`,
  `extendedTestStepInterval`.
- **Two-stage order-3 derivation, uniqueness, global order & RK2 comparison**:
  `explicitStages_squareTaskField_zero`, `explicitStages_squareTaskField_one`,
  `explicitStep_squareTaskField_two_stage`, `squareTaskExactSol_sub_cubic_eq`,
  `IsSquareOrderThreeTwoStage`, `isSquareOrderThreeTwoStage_iff_eq`,
  `two_stage_squareTask_isBigO_pow_four_iff`, `rknn_two_stage_squareTask_order_three_iff`,
  `hasGlobalOrderOnHorizon_diagSquareOrder3RKNN_squareTask`,
  `eventually_scaledSqLoss_diagSquareOrder3RKNN_lt_one`.

## Source correspondence

- `results.tex`: §4.1 (`30–106`), §4.3 (`149–245`, Eqs. (28)–(32), Figure 4).

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2105_01303
open Filter Set Topology
open scoped Asymptotics ContDiff NNReal

/-! ### Section 4.1: Scalar Linear and Square Task Families -/
section ScalarTaskFamilies

/-- Scalar linear autonomous vector field `y ↦ -a * y` (`y' = -a y`). -/
def linearTaskField (a y : ℝ) : ℝ := -a * y
lemma linearTaskField_def (a : ℝ) : linearTaskField a = fun y ↦ -a * y := by rfl
@[simp, grind =] lemma linearTaskField_apply (a y : ℝ) : linearTaskField a y = -a * y := by rfl
/-- `linearTaskField a` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_linearTaskField (a : ℝ) : ContDiff ℝ ⊤ (linearTaskField a) := by
  rw [linearTaskField_def]; exact contDiff_const.mul contDiff_id
/-- `linearTaskField a` is globally Lipschitz on `ℝ` with constant `|a|`. -/
theorem lipschitzWith_linearTaskField (a : ℝ) :
    LipschitzWith ⟨|a|, abs_nonneg a⟩ (linearTaskField a) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [linearTaskField_apply, Real.dist_eq]
    rw [show -a * x - -a * y = -a * (x - y) by ring, abs_mul, abs_neg]; exact le_rfl

/-- Closed-form exact solution `t ↦ exp (-a * t) * y₀` of `y' = -a * y`, `y(0) = y₀`. -/
noncomputable def linearTaskExactSol (a y₀ t : ℝ) : ℝ := Real.exp (-a * t) * y₀
lemma linearTaskExactSol_def (a y₀ : ℝ) :
    linearTaskExactSol a y₀ = fun t ↦ Real.exp (-a * t) * y₀ := by rfl
@[simp, grind =] lemma linearTaskExactSol_apply (a y₀ t : ℝ) :
    linearTaskExactSol a y₀ t = Real.exp (-a * t) * y₀ := by rfl
theorem linearTaskExactSol_zero (a y₀ : ℝ) : linearTaskExactSol a y₀ 0 = y₀ := by simp
/-- `linearTaskExactSol a y₀` satisfies `y'(t) = linearTaskField a (y(t))`. -/
theorem hasDerivAt_linearTaskExactSol (a y₀ t : ℝ) :
    HasDerivAt (linearTaskExactSol a y₀) (linearTaskField a (linearTaskExactSol a y₀ t)) t := by
  rw [linearTaskField_apply, linearTaskExactSol_apply, linearTaskExactSol_def]
  have hi : HasDerivAt (fun s : ℝ ↦ -a * s) (-a) t := by
    simpa using (hasDerivAt_id t).const_mul (-a)
  exact (((Real.hasDerivAt_exp (-a * t)).comp t hi).mul_const y₀).congr_deriv (by ring)
/-- `TauCeti.flowOfLipschitz` for `linearTaskField a` coincides with `linearTaskExactSol`. -/
theorem flowOfLipschitz_linearTaskField (a t y₀ : ℝ) :
    TauCeti.flowOfLipschitz (linearTaskField a) (lipschitzWith_linearTaskField a) t y₀ =
      linearTaskExactSol a y₀ t := by
  have heq := TauCeti.eq_flowOfLipschitz (lipschitzWith_linearTaskField a)
    (hasDerivAt_linearTaskExactSol a y₀) t
  rw [linearTaskExactSol_zero] at heq; exact heq.symm

/-- Scalar quadratic autonomous vector field `y ↦ -a * y ^ 2` (`y' = -a y^2`). -/
def squareTaskField (a y : ℝ) : ℝ := -a * y ^ 2
lemma squareTaskField_def (a : ℝ) : squareTaskField a = fun y ↦ -a * y ^ 2 := by rfl
@[simp, grind =] lemma squareTaskField_apply (a y : ℝ) : squareTaskField a y = -a * y ^ 2 := by rfl
/-- `squareTaskField a` is smooth (`C^∞`) on `ℝ`. -/
theorem contDiff_squareTaskField (a : ℝ) : ContDiff ℝ ⊤ (squareTaskField a) := by
  rw [squareTaskField_def]; exact contDiff_const.mul (contDiff_id.pow 2)

/-- Closed-form analytical solution `t ↦ (a * t + y₀⁻¹)⁻¹` of `y' = -a * y ^ 2` for `y₀ ≠ 0`. -/
noncomputable def squareTaskExactSol (a y₀ t : ℝ) : ℝ := (a * t + y₀⁻¹)⁻¹
lemma squareTaskExactSol_def (a y₀ : ℝ) :
    squareTaskExactSol a y₀ = fun t ↦ (a * t + y₀⁻¹)⁻¹ := by rfl
@[simp, grind =] lemma squareTaskExactSol_apply (a y₀ t : ℝ) :
    squareTaskExactSol a y₀ t = (a * t + y₀⁻¹)⁻¹ := by rfl
theorem squareTaskExactSol_zero (a y₀ : ℝ) : squareTaskExactSol a y₀ 0 = y₀ := by simp
/-- For `0 ≤ a`, `0 < y₀`, and `0 ≤ t`, `squareTaskExactSol a y₀ t` remains strictly positive. -/
theorem squareTaskExactSol_pos {a y₀ t : ℝ} (ha : 0 ≤ a) (hy₀ : 0 < y₀) (ht : 0 ≤ t) :
    0 < squareTaskExactSol a y₀ t := by rw [squareTaskExactSol_apply]; positivity
/-- For `y₀ ≠ 0` and `a * t + y₀⁻¹ ≠ 0`, `squareTaskExactSol a y₀` solves `y' = -a * y ^ 2`. -/
theorem hasDerivAt_squareTaskExactSol {a y₀ t : ℝ} (hy₀ : y₀ ≠ 0) (hden : a * t + y₀⁻¹ ≠ 0) :
    HasDerivAt (squareTaskExactSol a y₀) (squareTaskField a (squareTaskExactSol a y₀ t)) t := by
  have hr : squareTaskExactSol a y₀ = fun s : ℝ ↦ y₀ * (1 + a * y₀ * s)⁻¹ := funext fun s ↦ by
    rw [squareTaskExactSol_apply, show a * s + y₀⁻¹ = (1 + a * y₀ * s) / y₀ by
      field_simp [hy₀]; ring, inv_div, div_eq_mul_inv]
  have hd' : 1 + a * y₀ * t ≠ 0 := by
    rw [show 1 + a * y₀ * t = y₀ * (a * t + y₀⁻¹) by field_simp [hy₀]; ring]
    exact mul_ne_zero hy₀ hden
  have hi : HasDerivAt (fun s : ℝ ↦ 1 + a * y₀ * s) (a * y₀) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).const_mul (a * y₀))
  have hd := ((hi.fun_inv hd').const_mul y₀).congr_deriv (show
    y₀ * (-(a * y₀) / (1 + a * y₀ * t) ^ 2) = squareTaskField a (y₀ * (1 + a * y₀ * t)⁻¹) by
      rw [squareTaskField_apply]; field_simp)
  rwa [← congrFun hr t, ← hr] at hd
/-- When `y₀ ≠ 0`, `squareTaskExactSol a y₀` is `C^n` at `t = 0` for every order `n : ℕ`. -/
theorem contDiffAt_squareTaskExactSol_zero {a y₀ : ℝ} (hy₀ : y₀ ≠ 0) (n : ℕ) :
    ContDiffAt ℝ n (squareTaskExactSol a y₀) 0 := by
  rw [squareTaskExactSol_def]
  exact (((contDiff_const.mul contDiff_id).add contDiff_const).contDiffAt).inv (by simp [hy₀])

/-- Training step-size open interval `(1 / 100, 1 / 10)`. -/
noncomputable def trainingStepInterval : Set ℝ := Ioo (1 / 100) (1 / 10)
lemma trainingStepInterval_def : trainingStepInterval = Ioo (1 / 100) (1 / 10) := by rfl
@[grind =] lemma mem_trainingStepInterval_iff {h : ℝ} :
    h ∈ trainingStepInterval ↔ 1 / 100 < h ∧ h < 1 / 10 := by rfl
/-- Extended evaluation step-size open interval `(1 / 1000, 1 / 10)`. -/
noncomputable def extendedTestStepInterval : Set ℝ := Ioo (1 / 1000) (1 / 10)
lemma extendedTestStepInterval_def : extendedTestStepInterval = Ioo (1 / 1000) (1 / 10) := by rfl
@[grind =] lemma mem_extendedTestStepInterval_iff {h : ℝ} :
    h ∈ extendedTestStepInterval ↔ 1 / 1000 < h ∧ h < 1 / 10 := by rfl
/-- Every training step size in `(1 / 100, 1 / 10)` lies in `(1 / 1000, 1 / 10)`. -/
theorem trainingStepInterval_subset_extendedTestStepInterval :
    trainingStepInterval ⊆ extendedTestStepInterval := fun _ hh ↦ by
  rw [mem_trainingStepInterval_iff] at hh
  exact mem_extendedTestStepInterval_iff.mpr ⟨by linarith, hh.2⟩
/-- The extended evaluation interval `(1 / 1000, 1 / 10)` strictly contains `(1 / 100, 1 / 10)`. -/
theorem trainingStepInterval_ssubset_extendedTestStepInterval :
    trainingStepInterval ⊂ extendedTestStepInterval :=
  ssubset_iff_subset_ne.mpr ⟨trainingStepInterval_subset_extendedTestStepInterval, fun e ↦ by
    have hm : (1 / 200 : ℝ) ∈ extendedTestStepInterval := by
      rw [mem_extendedTestStepInterval_iff]; norm_num
    rw [← e, mem_trainingStepInterval_iff] at hm; norm_num at hm⟩

end ScalarTaskFamilies

/-! ### Section 4.3: Two-Stage Third-Order Derivation, Uniqueness, and Global Order -/
section TwoStageOrderThree

lemma mul_pow_isBigO {Q : ℝ → ℝ} (hQ : ContinuousAt Q 0) (n : ℕ) :
    (fun h : ℝ ↦ Q h * h ^ n) =O[𝓝 0] fun h : ℝ ↦ h ^ n := by
  simpa only [one_mul] using (hQ.norm.isBoundedUnder_le.isBigO_const one_ne_zero).mul
    (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ n) (𝓝 (0 : ℝ)))
lemma geom_sum_sub_inv_eq (n : ℕ) {c u₀ h : ℝ} (hu₀ : u₀ ≠ 0) (hd : 1 - c * u₀ * h ≠ 0) :
    u₀ * (∑ k ∈ Finset.range (n + 1), (c * u₀ * h) ^ k) - (u₀⁻¹ - c * h)⁻¹ =
      -(c ^ (n + 1) * u₀ ^ (n + 2) / (1 - c * u₀ * h)) * h ^ (n + 1) := by
  let r : ℝ := c * u₀ * h
  have hinv : (u₀⁻¹ - c * h)⁻¹ = u₀ / (1 - r) := by
    rw [show u₀⁻¹ - c * h = (1 - r) / u₀ by dsimp only [r]; field_simp [hu₀], inv_div]
  have hgeom : (∑ k ∈ Finset.range (n + 1), r ^ k) * (1 - r) = 1 - r ^ (n + 1) := by
    simpa using geom_sum_mul_neg r (n + 1)
  rw [hinv]; change u₀ * (∑ k ∈ Finset.range (n + 1), r ^ k) - u₀ / (1 - r) =
    -(c ^ (n + 1) * u₀ ^ (n + 2) / (1 - r)) * h ^ (n + 1)
  rw [← mul_div_cancel_right₀ (u₀ * ∑ k ∈ Finset.range (n + 1), r ^ k) hd, ← sub_div, mul_assoc,
    hgeom]; dsimp only [r]; rw [mul_pow, mul_pow]; ring
lemma apply_zero_eq_zero_of_mul_pow_isBigO {P : ℝ → ℝ} {k : ℕ} (hP : ContinuousAt P 0)
    (hO : (fun h : ℝ ↦ P h * h ^ k) =O[𝓝 0] fun h : ℝ ↦ h ^ (k + 1)) : P 0 = 0 := by
  obtain ⟨C, hC⟩ := hO.bound
  have hev : ∀ᶠ h in 𝓝[≠] (0 : ℝ), |P h| ≤ C * |h| := by
    filter_upwards [hC.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with h hh hne
    rw [Set.mem_compl_singleton_iff] at hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, pow_succ'] at hh
    exact le_of_mul_le_mul_right (by linarith) (pow_pos (abs_pos.mpr hne) k)
  have hcontR : Continuous (fun h : ℝ ↦ C * |h|) := by fun_prop
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto
    (hP.abs.tendsto.mono_left nhdsWithin_le_nhds)
    (by simpa using (hcontR.tendsto 0).mono_left nhdsWithin_le_nhds) hev) (abs_nonneg _))
lemma isBigO_pow_of_le {m n : ℕ} (hmn : m ≤ n) :
    (fun h : ℝ ↦ h ^ n) =O[𝓝 0] fun h : ℝ ↦ h ^ m := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with h hh
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow,
    show n = m + (n - m) by omega, pow_add]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg h) m) (pow_le_one₀ (abs_nonneg h) hh.le)
lemma cubic_poly_isBigO_pow_four_iff (c₁ c₂ c₃ : ℝ) :
    ((fun h : ℝ ↦ c₁ * h + c₂ * h ^ 2 + c₃ * h ^ 3) =O[𝓝 0] fun h : ℝ ↦ h ^ 4) ↔
      c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  refine ⟨fun hO ↦ ?_, fun ⟨e1, e2, e3⟩ ↦ by
    subst e1 e2 e3; simpa using Asymptotics.isBigO_zero (fun h : ℝ ↦ h ^ 4) (𝓝 0)⟩
  have hc₁ : c₁ = 0 := by
    have hc : Continuous (fun h : ℝ ↦ c₁ + c₂ * h + c₃ * h ^ 2) := by fun_prop
    simpa using apply_zero_eq_zero_of_mul_pow_isBigO hc.continuousAt ((hO.congr'
      (Eventually.of_forall fun h ↦ show c₁ * h + c₂ * h ^ 2 + c₃ * h ^ 3 =
        (c₁ + c₂ * h + c₃ * h ^ 2) * h ^ 1 by ring) .rfl).trans (isBigO_pow_of_le (by omega)))
  subst hc₁
  have hc₂ : c₂ = 0 := by
    have hc : Continuous (fun h : ℝ ↦ c₂ + c₃ * h) := by fun_prop
    simpa using apply_zero_eq_zero_of_mul_pow_isBigO hc.continuousAt ((hO.congr'
      (Eventually.of_forall fun h ↦ show 0 * h + c₂ * h ^ 2 + c₃ * h ^ 3 =
        (c₂ + c₃ * h) * h ^ 2 by ring) .rfl).trans (isBigO_pow_of_le (by omega)))
  subst hc₂
  exact ⟨rfl, rfl, apply_zero_eq_zero_of_mul_pow_isBigO continuousAt_const
    (hO.congr' (Eventually.of_forall fun h ↦ by ring) .rfl)⟩

/-- First stage increment `k_1` of `T : ButcherTableau 2` on `squareTaskField a`. -/
theorem explicitStages_squareTaskField_zero (T : ButcherTableau 2) (a h y_n : ℝ) :
    h * squareTaskField a (T.explicitStages (squareTaskField a) h y_n 0) = -a * y_n ^ 2 * h := by
  rw [T.explicitStages_zero, squareTaskField_apply]; ring
/-- Second stage increment `k_2` of `T : ButcherTableau 2` on `squareTaskField a`. -/
theorem explicitStages_squareTaskField_one (T : ButcherTableau 2) (a h y_n : ℝ) :
    h * squareTaskField a (T.explicitStages (squareTaskField a) h y_n 1) =
      -a * y_n ^ 2 * h + 2 * T.matrix 1 0 * a ^ 2 * y_n ^ 3 * h ^ 2 -
        (T.matrix 1 0) ^ 2 * a ^ 3 * y_n ^ 4 * h ^ 3 := by
  have hst1 : T.explicitStages (squareTaskField a) h y_n 1 =
      y_n - T.matrix 1 0 * a * y_n ^ 2 * h := by
    rw [T.explicitStages_apply, Fin.sum_univ_two, T.explicitStages_zero]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, zero_lt_one, ↓reduceIte, lt_self_iff_false,
      smul_eq_mul, add_zero, squareTaskField_apply]; ring
  rw [hst1, squareTaskField_apply]; ring
/-- Exact cubic expansion of `T.explicitStep (squareTaskField a) h y_n` (`T : ButcherTableau 2`). -/
theorem explicitStep_squareTaskField_two_stage (T : ButcherTableau 2) (a h y_n : ℝ) :
    T.explicitStep (squareTaskField a) h y_n =
      y_n - (T.weights 0 + T.weights 1) * a * y_n ^ 2 * h +
        2 * T.matrix 1 0 * T.weights 1 * a ^ 2 * y_n ^ 3 * h ^ 2 -
        (T.matrix 1 0) ^ 2 * T.weights 1 * a ^ 3 * y_n ^ 4 * h ^ 3 := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_two]; simp only [smul_eq_mul]
  linear_combination T.weights 0 * explicitStages_squareTaskField_zero T a h y_n +
    T.weights 1 * explicitStages_squareTaskField_one T a h y_n
/-- Exact rational remainder for the cubic Taylor expansion of `squareTaskExactSol a y_n h`. -/
theorem squareTaskExactSol_sub_cubic_eq {a y_n h : ℝ} (hy : y_n ≠ 0) (hd : 1 + a * y_n * h ≠ 0) :
    squareTaskExactSol a y_n h -
        (y_n - a * y_n ^ 2 * h + a ^ 2 * y_n ^ 3 * h ^ 2 - a ^ 3 * y_n ^ 4 * h ^ 3) =
      a ^ 4 * y_n ^ 5 / (1 + a * y_n * h) * h ^ 4 := by
  have hgeom := geom_sum_sub_inv_eq 3 (c := -a) hy (by simpa [sub_neg_eq_add] using hd)
  have hsol : (y_n⁻¹ - (-a) * h)⁻¹ = squareTaskExactSol a y_n h := by
    rw [squareTaskExactSol_apply]; congr 1; ring
  have hsum : y_n * (∑ k ∈ Finset.range 4, ((-a) * y_n * h) ^ k) =
      y_n - a * y_n ^ 2 * h + a ^ 2 * y_n ^ 3 * h ^ 2 - a ^ 3 * y_n ^ 4 * h ^ 3 := by
    iterate 3 rw [Finset.sum_range_succ]
    rw [Finset.sum_range_one]; ring
  rw [hsol, hsum, show 1 - (-a) * y_n * h = 1 + a * y_n * h by ring] at hgeom
  linear_combination -hgeom
/-- When `y_n ≠ 0`, `squareTaskExactSol a y_n h` agrees with its cubic polynomial up to `O(h^4)`. -/
theorem isBigO_squareTaskExactSol_sub_cubic (a : ℝ) {y_n : ℝ} (hy : y_n ≠ 0) :
    (fun h : ℝ ↦ squareTaskExactSol a y_n h -
        (y_n - a * y_n ^ 2 * h + a ^ 2 * y_n ^ 3 * h ^ 2 - a ^ 3 * y_n ^ 4 * h ^ 3)) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 4 := by
  have hden : Continuous (fun h : ℝ ↦ 1 + a * y_n * h) := by fun_prop
  have hca : ContinuousAt (fun h : ℝ ↦ a ^ 4 * y_n ^ 5 / (1 + a * y_n * h)) 0 :=
    continuousAt_const.div hden.continuousAt (by simp)
  exact (mul_pow_isBigO hca 4).congr' ((hden.continuousAt.eventually_ne (by simp)).mono fun h hd ↦
    (squareTaskExactSol_sub_cubic_eq hy hd).symm) .rfl

/-- Algebraic third-order conditions for a 2-stage Runge–Kutta method on `squareTaskField`. -/
def IsSquareOrderThreeTwoStage (θ₁ θc1 θc2 : ℝ) : Prop :=
  θc1 + θc2 = 1 ∧ 2 * θ₁ * θc2 = 1 ∧ θ₁ ^ 2 * θc2 = 1
lemma isSquareOrderThreeTwoStage_def (θ₁ θc1 θc2 : ℝ) :
    IsSquareOrderThreeTwoStage θ₁ θc1 θc2 =
      (θc1 + θc2 = 1 ∧ 2 * θ₁ * θc2 = 1 ∧ θ₁ ^ 2 * θc2 = 1) := by rfl
@[grind =] lemma isSquareOrderThreeTwoStage_iff {θ₁ θc1 θc2 : ℝ} :
    IsSquareOrderThreeTwoStage θ₁ θc1 θc2 ↔
      θc1 + θc2 = 1 ∧ 2 * θ₁ * θc2 = 1 ∧ θ₁ ^ 2 * θc2 = 1 := by rfl
/-- Unique solution `(2, 3 / 4, 1 / 4)` of `IsSquareOrderThreeTwoStage`. -/
theorem isSquareOrderThreeTwoStage_iff_eq {θ₁ θc1 θc2 : ℝ} :
    IsSquareOrderThreeTwoStage θ₁ θc1 θc2 ↔ θ₁ = 2 ∧ θc1 = 3 / 4 ∧ θc2 = 1 / 4 := by
  rw [isSquareOrderThreeTwoStage_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ?_, fun ⟨e1, e2, e3⟩ ↦ by subst e1 e2 e3; norm_num⟩
  have hθ₁ : θ₁ = 2 := by nlinarith
  subst hθ₁; exact ⟨rfl, by linarith, by linarith⟩
/-- Necessary and sufficient condition for `O(h ^ 4)` local error of `T : ButcherTableau 2` on
`squareTaskField a` (`a ≠ 0`, `y_n ≠ 0`). -/
theorem two_stage_squareTask_isBigO_pow_four_iff (T : ButcherTableau 2) {a y_n : ℝ}
    (ha : a ≠ 0) (hy : y_n ≠ 0) :
    ((fun h : ℝ ↦ T.explicitStep (squareTaskField a) h y_n - squareTaskExactSol a y_n h) =O[𝓝 0]
        fun h : ℝ ↦ h ^ 4) ↔
      IsSquareOrderThreeTwoStage (T.matrix 1 0) (T.weights 0) (T.weights 1) := by
  let cub : ℝ → ℝ := fun h ↦
    y_n - a * y_n ^ 2 * h + a ^ 2 * y_n ^ 3 * h ^ 2 - a ^ 3 * y_n ^ 4 * h ^ 3
  have hr := isBigO_squareTaskExactSol_sub_cubic a hy
  have hiff : ((fun h ↦ T.explicitStep (squareTaskField a) h y_n - squareTaskExactSol a y_n h)
        =O[𝓝 0] fun h ↦ h ^ 4) ↔
      ((fun h ↦ T.explicitStep (squareTaskField a) h y_n - cub h) =O[𝓝 0] fun h ↦ h ^ 4) :=
    ⟨fun hO ↦ (hO.add hr).congr' (Eventually.of_forall fun h ↦ by dsimp only [cub]; ring) .rfl,
      fun hO ↦ (hO.sub hr).congr' (Eventually.of_forall fun h ↦ by dsimp only [cub]; ring) .rfl⟩
  have hp : (fun h : ℝ ↦ T.explicitStep (squareTaskField a) h y_n - cub h) =
      fun h : ℝ ↦ ((1 - (T.weights 0 + T.weights 1)) * (a * y_n ^ 2)) * h +
        ((2 * T.matrix 1 0 * T.weights 1 - 1) * (a ^ 2 * y_n ^ 3)) * h ^ 2 +
        ((1 - (T.matrix 1 0) ^ 2 * T.weights 1) * (a ^ 3 * y_n ^ 4)) * h ^ 3 := by
    ext h; dsimp only [cub]; rw [explicitStep_squareTaskField_two_stage]; ring
  rw [hiff, hp, cubic_poly_isBigO_pow_four_iff, isSquareOrderThreeTwoStage_iff,
    mul_eq_zero, or_iff_left (mul_ne_zero ha (pow_ne_zero 2 hy)),
    mul_eq_zero, or_iff_left (mul_ne_zero (pow_ne_zero 2 ha) (pow_ne_zero 3 hy)),
    mul_eq_zero, or_iff_left (mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 4 hy))]
  exact ⟨fun ⟨e1, e2, e3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩,
    fun ⟨e1, e2, e3⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
/-- Vanishing of `taylorOrderRegularizer 3` on `squareTaskField a` (`a ≠ 0`, `y_n ≠ 0`) uniquely
selects `(T.matrix 1 0, T.weights 0, T.weights 1) = (2, 3 / 4, 1 / 4)`. -/
theorem two_stage_squareTask_taylorOrderRegularizer_eq_zero_iff (T : ButcherTableau 2) {a y_n : ℝ}
    (ha : a ≠ 0) (hy : y_n ≠ 0) :
    taylorOrderRegularizer 3 (squareTaskExactSol a y_n) (T.explicitStep (squareTaskField a)) y_n =
        0 ↔ T.matrix 1 0 = 2 ∧ T.weights 0 = 3 / 4 ∧ T.weights 1 = 1 / 4 := by
  have hcd : ContDiff ℝ 4 (fun h : ℝ ↦ T.explicitStep (squareTaskField a) h y_n) := by
    simp_rw [explicitStep_squareTaskField_two_stage]; fun_prop
  rw [taylorOrderRegularizer_eq_zero_iff_isBigO (squareTaskExactSol_zero a y_n)
      (T.explicitStep_zero_step (squareTaskField a) y_n)
      ((contDiffAt_squareTaskExactSol_zero (a := a) hy 4).sub hcd.contDiffAt),
    two_stage_squareTask_isBigO_pow_four_iff T ha hy, isSquareOrderThreeTwoStage_iff_eq]
/-- Unique 2-stage `RKNNWeights 2` characterization on `squareTaskField a` (`a ≠ 0`, `y_n ≠ 0`). -/
theorem rknn_two_stage_squareTask_order_three_iff (θ : RKNNWeights 2) {a y_n : ℝ}
    (ha : a ≠ 0) (hy : y_n ≠ 0) :
    ((fun h : ℝ ↦ θ.step (squareTaskField a) h y_n - squareTaskExactSol a y_n h) =O[𝓝 0]
        fun h : ℝ ↦ h ^ 4) ↔
      θ.stageCoeff 1 ⟨0, by decide⟩ = 2 ∧ θ.readoutWeights 0 = 3 / 4 ∧
        θ.readoutWeights 1 = 1 / 4 := by
  simp_rw [RKNNWeights.step_apply]
  rw [two_stage_squareTask_isBigO_pow_four_iff θ.toButcherTableau ha hy,
    isSquareOrderThreeTwoStage_iff_eq, θ.toButcherTableau_matrix_apply, θ.toButcherTableau_weights]
  simp
/-- `diagSquareOrder3RKNN` achieves `O(h ^ 4)` local error on `squareTaskField a` (`y₀ ≠ 0`). -/
theorem isBigO_diagSquareOrder3RKNN_squareTask (a : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    (fun h : ℝ ↦ diagSquareOrder3RKNN.step (squareTaskField a) h y₀ -
        squareTaskExactSol a y₀ h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 :=
  (isBigO_squareTaskExactSol_sub_cubic a hy₀).neg_left.congr' (Eventually.of_forall fun h ↦ by
    dsimp only; rw [squareTaskField_def, diagSquareOrder3RKNN_step_scalar (-a) h y₀]; ring) .rfl
/-- `diagSquareOrder3RKNN.step` annihilates `taylorOrderRegularizer 3` on `squareTaskField a`. -/
theorem taylorOrderRegularizer_diagSquareOrder3RKNN_squareTask (a : ℝ) {y₀ : ℝ} (hy₀ : y₀ ≠ 0) :
    taylorOrderRegularizer 3 (squareTaskExactSol a y₀)
      (diagSquareOrder3RKNN.step (squareTaskField a)) y₀ = 0 := by
  have hcd : ContDiff ℝ 4 (fun h : ℝ ↦ diagSquareOrder3RKNN.step (squareTaskField a) h y₀) := by
    simp_rw [RKNNWeights.step_apply, explicitStep_squareTaskField_two_stage]; fun_prop
  exact (taylorOrderRegularizer_eq_zero_iff_isBigO (squareTaskExactSol_zero a y₀)
    (diagSquareOrder3RKNN.step_zero_step (squareTaskField a) y₀)
    ((contDiffAt_squareTaskExactSol_zero (a := a) hy₀ 4).sub hcd.contDiffAt)).mpr
    (isBigO_diagSquareOrder3RKNN_squareTask a hy₀)

private lemma diagSquareOrder3RKNN_lip_on_ball {a y₀ h u v : ℝ} (ha : 0 ≤ a) (hy₀ : 0 < y₀)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hu : |u| ≤ 2 * y₀) (hv : |v| ≤ 2 * y₀) :
    |diagSquareOrder3RKNN.step (squareTaskField a) h u -
        diagSquareOrder3RKNN.step (squareTaskField a) h v| ≤
      (1 + (4 * a * y₀ + 12 * a ^ 2 * y₀ ^ 2 + 32 * a ^ 3 * y₀ ^ 3) * h) * |u - v| := by
  obtain ⟨hh_pos, hh_le⟩ := hh
  have hs : ∀ w, diagSquareOrder3RKNN.step (squareTaskField a) h w =
      w - a * h * w ^ 2 + a ^ 2 * h ^ 2 * w ^ 3 - a ^ 3 * h ^ 3 * w ^ 4 := fun w ↦ by
    rw [squareTaskField_def, diagSquareOrder3RKNN_step_scalar (-a) h w]; ring
  rw [hs u, hs v, show (u - a * h * u ^ 2 + a ^ 2 * h ^ 2 * u ^ 3 - a ^ 3 * h ^ 3 * u ^ 4) -
      (v - a * h * v ^ 2 + a ^ 2 * h ^ 2 * v ^ 3 - a ^ 3 * h ^ 3 * v ^ 4) =
      ((1 + -a * h * (u + v)) + (a ^ 2 * h ^ 2 * (u ^ 2 + u * v + v ^ 2) +
        -((a ^ 3 * h ^ 3 * (u ^ 2 + v ^ 2)) * (u + v)))) * (u - v) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have huv : |u + v| ≤ 4 * y₀ := (abs_add_le u v).trans (by linarith)
  have hu2 : u ^ 2 ≤ 4 * y₀ ^ 2 := by nlinarith [abs_le.mp hu]
  have hv2 : v ^ 2 ≤ 4 * y₀ ^ 2 := by nlinarith [abs_le.mp hv]
  have hh2 : h ^ 2 ≤ h := by nlinarith
  have hh2_1 : h ^ 2 ≤ 1 := by nlinarith
  have hh3 : h ^ 3 ≤ h := by nlinarith
  have ht1 : |-a * h * (u + v)| ≤ 4 * a * y₀ * h := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ha, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_left huv (by positivity)).trans_eq (by ring)
  have hq_nn : 0 ≤ u ^ 2 + u * v + v ^ 2 := by nlinarith [sq_nonneg (u + v)]
  have hq_le : u ^ 2 + u * v + v ^ 2 ≤ 12 * y₀ ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have ht2 : |a ^ 2 * h ^ 2 * (u ^ 2 + u * v + v ^ 2)| ≤ 12 * a ^ 2 * y₀ ^ 2 * h := by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hh2 (sq_nonneg a)) hq_le hq_nn
      (by positivity)).trans_eq (by ring)
  have hu2v2 : u ^ 2 + v ^ 2 ≤ 8 * y₀ ^ 2 := by linarith
  have ht3 : |-((a ^ 3 * h ^ 3 * (u ^ 2 + v ^ 2)) * (u + v))| ≤ 32 * a ^ 3 * y₀ ^ 3 * h := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hh3 (by positivity)) hu2v2
      (by positivity) (by positivity)) huv (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hall := (abs_add_le (1 + -a * h * (u + v))
    (a ^ 2 * h ^ 2 * (u ^ 2 + u * v + v ^ 2) +
      -((a ^ 3 * h ^ 3 * (u ^ 2 + v ^ 2)) * (u + v)))).trans
    (add_le_add (abs_add_le 1 (-a * h * (u + v)))
      (abs_add_le (a ^ 2 * h ^ 2 * (u ^ 2 + u * v + v ^ 2))
        (-((a ^ 3 * h ^ 3 * (u ^ 2 + v ^ 2)) * (u + v)))))
  rw [abs_one] at hall; linarith

/-- Global convergence order `3` (`O(h ^ 3)`) on `[0, T_hor]` for `diagSquareOrder3RKNN` on
`squareTaskField a` (`0 ≤ a`, `0 < y₀`, `0 ≤ T_hor`). -/
theorem hasGlobalOrderOnHorizon_diagSquareOrder3RKNN_squareTask {a y₀ T_hor : ℝ}
    (ha : 0 ≤ a) (hy₀ : 0 < y₀) (hT : 0 ≤ T_hor) :
    HasGlobalOrderOnHorizon (diagSquareOrder3RKNN.step (squareTaskField a))
      (squareTaskExactSol a y₀) T_hor 3 y₀ := by
  let Φ : ℝ → ℝ → ℝ := diagSquareOrder3RKNN.step (squareTaskField a)
  let y : ℝ → ℝ := squareTaskExactSol a y₀
  let Λ : ℝ := 4 * a * y₀ + 12 * a ^ 2 * y₀ ^ 2 + 32 * a ^ 3 * y₀ ^ 3
  let K : ℝ := a ^ 4 * y₀ ^ 5
  have hΛ_nn : 0 ≤ Λ := by positivity
  have hK_nn : 0 ≤ K := by positivity
  let C_glob : ℝ := K * (Real.exp (Λ * T_hor) * T_hor)
  have hC_nn : 0 ≤ C_glob := by positivity
  rw [hasGlobalOrderOnHorizon_iff]
  refine ⟨C_glob, hC_nn, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (lt_min zero_lt_one (by positivity) :
      0 < min 1 (y₀ / (C_glob + 1)))] with h ⟨hh_pos, hh_min⟩ m hmT
  have hh_le_one : h ≤ 1 := hh_min.trans (min_le_left _ _)
  have hh_le_cap : C_glob * h ^ 3 ≤ y₀ := by
    have hh_div : h ≤ y₀ / (C_glob + 1) := hh_min.trans (min_le_right _ _)
    have hh2 : h ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_left (by nlinarith : h ^ 3 ≤ h) hC_nn).trans
      ((mul_le_mul (by linarith) hh_div hh_pos.le (by positivity)).trans_eq
        (mul_div_cancel₀ y₀ (by positivity)))
  have hpow_exp : ∀ k : ℕ, (k : ℝ) * h ≤ T_hor →
      (1 + Λ * h) ^ k * (k * h) ≤ Real.exp (Λ * T_hor) * T_hor := fun k hk ↦ by
    have h1e : 1 + Λ * h ≤ Real.exp (Λ * h) := by linarith [Real.add_one_le_exp (Λ * h)]
    have hp : (1 + Λ * h) ^ k ≤ Real.exp (Λ * (k * h)) :=
      (pow_le_pow_left₀ (by positivity) h1e k).trans_eq
        ((Real.exp_nat_mul (Λ * h) k).symm.trans (by congr 1; ring))
    exact mul_le_mul (hp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk hΛ_nn))) hk
      (mul_nonneg (Nat.cast_nonneg k) hh_pos.le) (Real.exp_pos _).le
  have hind : ∀ k : ℕ, (k : ℝ) * h ≤ T_hor →
      |(Φ h)^[k] y₀ - y (k * h)| ≤ K * ((1 + Λ * h) ^ k * (k * h)) * h ^ 3 := by
    intro k; induction k with
    | zero => intro _; dsimp only [y]; simp
    | succ n ih =>
      intro hn1T
      have hn_le : (n : ℝ) * h ≤ T_hor :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hh_pos.le).trans hn1T
      have hen_y0 : |(Φ h)^[n] y₀ - y (n * h)| ≤ y₀ :=
        (ih hn_le).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hpow_exp n hn_le) hK_nn) (pow_nonneg hh_pos.le 3)).trans hh_le_cap)
      have hyn_pos : 0 < y (n * h) :=
        squareTaskExactSol_pos ha hy₀ (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)
      have hyn_le : y (n * h) ≤ y₀ := by
        dsimp only [y]; rw [squareTaskExactSol_apply]; simpa using inv_anti₀ (inv_pos.mpr hy₀)
          (le_add_of_nonneg_left (mul_nonneg ha (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)))
      have hun_abs : |(Φ h)^[n] y₀| ≤ 2 * y₀ := by
        have ht := abs_add_le ((Φ h)^[n] y₀ - y (n * h)) (y (n * h))
        rw [sub_add_cancel, abs_of_pos hyn_pos] at ht; linarith
      have hlip := diagSquareOrder3RKNN_lip_on_ball ha hy₀ ⟨hh_pos, hh_le_one⟩ hun_abs
        (by rw [abs_of_pos hyn_pos]; linarith)
      have hflow : y (((n + 1 : ℕ) : ℝ) * h) = squareTaskExactSol a (y (n * h)) h := by
        dsimp only [y]; simp only [squareTaskExactSol_apply, inv_inv]; push_cast; ring_nf
      have hloc_le : |Φ h (y (n * h)) - y (((n + 1 : ℕ) : ℝ) * h)| ≤ K * h ^ 4 := by
        have hd_pos : 0 < 1 + a * y (n * h) * h := by positivity
        have hsz : Φ h (y (n * h)) = y (n * h) - a * (y (n * h)) ^ 2 * h +
            a ^ 2 * (y (n * h)) ^ 3 * h ^ 2 - a ^ 3 * (y (n * h)) ^ 4 * h ^ 3 := by
          dsimp only [Φ]; rw [squareTaskField_def, diagSquareOrder3RKNN_step_scalar (-a)]; ring
        have hcub := squareTaskExactSol_sub_cubic_eq hyn_pos.ne' hd_pos.ne'
        rw [show Φ h (y (n * h)) - y (((n + 1 : ℕ) : ℝ) * h) =
            -(a ^ 4 * (y (n * h)) ^ 5 / (1 + a * y (n * h) * h)) * h ^ 4 by
            rw [hflow, hsz]; linarith,
          abs_mul, abs_neg, abs_div, abs_of_pos hd_pos, abs_of_nonneg (by positivity),
          abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_right ((div_le_iff₀ hd_pos).mpr ?_) (by positivity)
        have hay5 : a ^ 4 * (y (n * h)) ^ 5 ≤ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hyn_pos.le hyn_le 5) (by positivity)
        have hd_ge : 1 ≤ 1 + a * y (n * h) * h :=
          le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha hyn_pos.le) hh_pos.le)
        nlinarith
      rw [Function.iterate_succ_apply']
      have ht2 : K * h ^ 4 ≤ K * (1 + Λ * h) ^ (n + 1) * h * h ^ 3 := by
        rw [show K * h ^ 4 = K * 1 * h * h ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (one_le_pow₀ (by linarith [mul_nonneg hΛ_nn hh_pos.le])) hK_nn) hh_pos.le) (by positivity)
      calc |Φ h ((Φ h)^[n] y₀) - y (((n + 1 : ℕ) : ℝ) * h)|
          ≤ (1 + Λ * h) * |(Φ h)^[n] y₀ - y (n * h)| + K * h ^ 4 :=
            (abs_sub_le _ (Φ h (y (n * h))) _).trans (add_le_add hlip hloc_le)
        _ ≤ (1 + Λ * h) * (K * ((1 + Λ * h) ^ n * (n * h)) * h ^ 3) +
              K * (1 + Λ * h) ^ (n + 1) * h * h ^ 3 :=
            add_le_add (mul_le_mul_of_nonneg_left (ih hn_le) (by positivity)) ht2
        _ = K * ((1 + Λ * h) ^ (n + 1) * (((n + 1 : ℕ) : ℝ) * h)) * h ^ 3 := by push_cast; ring
  rw [globalTruncationError_apply, Real.norm_eq_abs,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact (hind m hmT).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hpow_exp m hmT) hK_nn) (pow_nonneg hh_pos.le 3))
/-- Horizon convergence on `[0, T_hor]` of `diagSquareOrder3RKNN` on `squareTaskField a`. -/
theorem isConvergentOnHorizon_diagSquareOrder3RKNN_squareTask {a y₀ T_hor : ℝ}
    (ha : 0 ≤ a) (hy₀ : 0 < y₀) (hT : 0 ≤ T_hor) :
    IsConvergentOnHorizon (diagSquareOrder3RKNN.step (squareTaskField a))
      (squareTaskExactSol a y₀) T_hor y₀ :=
  (hasGlobalOrderOnHorizon_diagSquareOrder3RKNN_squareTask ha hy₀ hT).isConvergentOnHorizon
    (by norm_num)

/-- Classical RK2 (`heunTableau`) violates `IsSquareOrderThreeTwoStage`. -/
theorem not_isSquareOrderThreeTwoStage_heunTableau :
    ¬ IsSquareOrderThreeTwoStage (heunTableau.matrix 1 0) (heunTableau.weights 0)
        (heunTableau.weights 1) := by rw [isSquareOrderThreeTwoStage_iff]; norm_num
/-- Standard RK2 (`heunTableau`) achieves `O(h ^ 3)` local accuracy on `squareTaskField a`. -/
theorem isBigO_heunTableau_squareTask_pow_three (a : ℝ) {y_n : ℝ} (hy : y_n ≠ 0) :
    (fun h : ℝ ↦ heunTableau.explicitStep (squareTaskField a) h y_n -
        squareTaskExactSol a y_n h) =O[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
  let cub : ℝ → ℝ := fun h ↦
    y_n - a * y_n ^ 2 * h + a ^ 2 * y_n ^ 3 * h ^ 2 - a ^ 3 * y_n ^ 4 * h ^ 3
  have hs : ∀ h : ℝ, heunTableau.explicitStep (squareTaskField a) h y_n - cub h =
      (1 / 2 * a ^ 3 * y_n ^ 4) * h ^ 3 := fun h ↦ by
    dsimp only [cub]; rw [explicitStep_squareTaskField_two_stage]
    simp only [heunTableau_weights_apply, heunTableau_matrix_one_zero]; ring
  have hlead : (fun h : ℝ ↦ heunTableau.explicitStep (squareTaskField a) h y_n - cub h) =O[𝓝 0]
      fun h : ℝ ↦ h ^ 3 := by
    simp_rw [hs]; exact (Asymptotics.isBigO_refl (fun h : ℝ ↦ h ^ 3) (𝓝 0)).const_mul_left _
  exact (hlead.sub ((isBigO_squareTaskExactSol_sub_cubic a hy).trans
      (isBigO_pow_of_le (by omega)))).congr'
    (Eventually.of_forall fun h ↦ by dsimp only [cub]; ring) .rfl
/-- Standard RK2 (`heunTableau`) fails `O(h ^ 4)` on `squareTaskField a` (`a ≠ 0`, `y_n ≠ 0`). -/
theorem not_isBigO_heunTableau_squareTask_pow_four {a y_n : ℝ} (ha : a ≠ 0) (hy : y_n ≠ 0) :
    ¬ ((fun h : ℝ ↦ heunTableau.explicitStep (squareTaskField a) h y_n -
        squareTaskExactSol a y_n h) =O[𝓝 0] fun h : ℝ ↦ h ^ 4) := by
  rw [two_stage_squareTask_isBigO_pow_four_iff heunTableau ha hy]
  exact not_isSquareOrderThreeTwoStage_heunTableau

private lemma isLittleO_pow_three_of_isBigO_pow_four {g : ℝ → ℝ}
    (hg : g =O[𝓝 0] fun h : ℝ ↦ h ^ 4) : g =o[𝓝 0] fun h : ℝ ↦ h ^ 3 := by
  obtain ⟨C, hC⟩ := hg.bound
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  filter_upwards [hC, Metric.ball_mem_nhds (0 : ℝ) (div_pos hε (by positivity : 0 < |C| + 1))]
    with h hh hball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_div_iff₀ (by positivity)] at hball
  simp only [Real.norm_eq_abs, abs_pow] at hh ⊢
  rw [show C * |h| ^ 4 = (C * |h|) * |h| ^ 3 by ring] at hh
  have h1 : C * |h| ≤ (|C| + 1) * |h| :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (abs_nonneg h)
  have hCh : C * |h| ≤ ε := h1.trans (by linarith [hball.le])
  exact hh.trans (mul_le_mul_of_nonneg_right hCh (by positivity))
/-- For `a ≠ 0` and `y_n ≠ 0`, `diagSquareOrder3RKNN` strictly outperforms `heunTableau`
(`scaledSqLoss < 1`) for all sufficiently small `h ≠ 0`. -/
theorem eventually_scaledSqLoss_diagSquareOrder3RKNN_lt_one {a y_n : ℝ}
    (ha : a ≠ 0) (hy : y_n ≠ 0) :
    ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      scaledSqLoss (squareTaskExactSol a y_n h)
        (diagSquareOrder3RKNN.step (squareTaskField a) h y_n)
        (heunTableau.explicitStep (squareTaskField a) h y_n) < 1 := by
  let c : ℝ := 1 / 2 * |a| ^ 3 * |y_n| ^ 4
  have hc_pos : 0 < c :=
    mul_pos (mul_pos (by norm_num) (pow_pos (abs_pos.mpr ha) 3)) (pow_pos (abs_pos.mpr hy) 4)
  have hneg : (fun h : ℝ ↦ squareTaskExactSol a y_n h -
      diagSquareOrder3RKNN.step (squareTaskField a) h y_n) =O[𝓝 0] fun h : ℝ ↦ h ^ 4 :=
    (isBigO_diagSquareOrder3RKNN_squareTask a hy).neg_left.congr'
      (Eventually.of_forall fun h ↦ by dsimp only; ring) .rfl
  have ho_nn := isLittleO_pow_three_of_isBigO_pow_four hneg
  filter_upwards [(ho_nn.def (by positivity : 0 < c / 3)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with h hh_nn hne
  rw [Set.mem_compl_singleton_iff] at hne
  have hh3_pos : 0 < ‖h ^ 3‖ := norm_pos_iff.mpr (pow_ne_zero 3 hne)
  let e_nn : ℝ := squareTaskExactSol a y_n h - diagSquareOrder3RKNN.step (squareTaskField a) h y_n
  let e_rk : ℝ := squareTaskExactSol a y_n h - heunTableau.explicitStep (squareTaskField a) h y_n
  have hdiff_norm : ‖e_rk - e_nn‖ = c * ‖h ^ 3‖ := by
    have hd : e_rk - e_nn = -(1 / 2 * a ^ 3 * y_n ^ 4 * h ^ 3) := by
      dsimp only [e_rk, e_nn]; rw [squareTaskField_def, diagSquareOrder3RKNN_step_scalar (-a) h y_n,
        ← squareTaskField_def, explicitStep_squareTaskField_two_stage]
      simp only [heunTableau_weights_apply, heunTableau_matrix_one_zero]; ring
    rw [hd, norm_neg]; dsimp only [c]; simp only [Real.norm_eq_abs, abs_mul, abs_pow]; norm_num
  have htri : ‖e_rk - e_nn‖ ≤ ‖e_rk‖ + ‖e_nn‖ := norm_sub_le e_rk e_nn
  have hrk_ge : (2 * c / 3) * ‖h ^ 3‖ ≤ ‖e_rk‖ := by change ‖e_nn‖ ≤ _ at hh_nn; linarith
  have hrk_ne : heunTableau.explicitStep (squareTaskField a) h y_n ≠ squareTaskExactSol a y_n h :=
    fun heq ↦ by dsimp only [e_rk] at hrk_ge; rw [heq, sub_self, norm_zero] at hrk_ge; nlinarith
  rw [scaledSqLoss_lt_one_iff hrk_ne]; change ‖e_nn‖ < ‖e_rk‖; change ‖e_nn‖ ≤ _ at hh_nn; nlinarith

end TwoStageOrderThree
end Papers.arxiv_2105_01303
