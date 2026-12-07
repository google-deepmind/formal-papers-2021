module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.Preliminaries

import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Adam-Style Algorithms, Adaptive Scaling Rules, and Coordinatewise Descent

Formalizes Section 4 setup (`\label{ass:1}`, `\label{ass:2}`, `\label{tab:2}`, `\label{alg:adam}`,
`\label{lem:3}`, and the coordinate-sampling remark) and Appendix B (proof of `\label{lem:3}`) of
Guo–Xu–Yin–Jin–Yang (`arXiv:2104.14840v7`), over `EuclideanSpace ℝ (Fin d)`.

## Main declarations

* **Coordinatewise Euclidean operations**: `Papers.«arxiv-2104.14840».hadamard`
  (`hadamard_def`, `hadamard_apply`, `hadamard_zero_left`, `hadamard_zero_right`,
  `hadamard_smul_left`, `hadamard_smul_right`, `continuous_hadamard`),
  `Papers.«arxiv-2104.14840».coordSq` (`coordSq_def`, `coordSq_apply`),
  `Papers.«arxiv-2104.14840».adaScaling` (`adaScaling_def`, `adaScaling_apply`),
  `Papers.«arxiv-2104.14840».inner_hadamard_eq_sum`,
  `Papers.«arxiv-2104.14840».norm_hadamard_sq_eq_sum`,
  `Papers.«arxiv-2104.14840».norm_hadamard_sq_le`,
  `Papers.«arxiv-2104.14840».le_norm_hadamard_sq`,
  `Papers.«arxiv-2104.14840».norm_hadamard_le`,
  `Papers.«arxiv-2104.14840».memLp_hadamard`,
  `Papers.«arxiv-2104.14840».stronglyMeasurable_hadamard`,
  `Papers.«arxiv-2104.14840».memLp_grad_of_hasLipschitzGrad`,
  `Papers.«arxiv-2104.14840».integrable_comp_of_hasLipschitzGrad`.
* **Stochastic oracle conditions & coordinate-sampling remark**:
  `Papers.«arxiv-2104.14840».IsAffineVarOracle`,
  `Papers.«arxiv-2104.14840».IsFilteredAffineVarOracle`,
  `Papers.«arxiv-2104.14840».coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».integral_coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».integral_norm_coordSampleEstimator_sub_sq`,
  `Papers.«arxiv-2104.14840».isAffineVarOracle_coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».not_bounded_var_coordSampleEstimator`.
* **Algorithm 1 and adaptive scaling bounds**:
  `Papers.«arxiv-2104.14840».asaSeq`,
  `Papers.«arxiv-2104.14840».asaSeq_shbScaling_eq_smaSeq`,
  `Papers.«arxiv-2104.14840».norm_asaSeq_fst_succ_sub_sq_le`,
  `Papers.«arxiv-2104.14840».stronglyMeasurable_asaSeq`,
  `Papers.«arxiv-2104.14840».memLp_asaSeq`,
  `Papers.«arxiv-2104.14840».IsAdaptiveScalingBound`,
  `Papers.«arxiv-2104.14840».IsStochasticAdaptiveBound`,
  `Papers.«arxiv-2104.14840».memLp_hadamard_of_isStochasticAdaptiveBound`.
* **Table 2 adaptive second-moment rules**:
  `Papers.«arxiv-2104.14840».shbSecondMoment`, `Papers.«arxiv-2104.14840».shbScaling`
  (`isAdaptiveScalingBound_shbScaling`), `Papers.«arxiv-2104.14840».adamSecondMoment`,
  `Papers.«arxiv-2104.14840».adamScaling` (`isAdaptiveScalingBound_adamScaling`),
  `Papers.«arxiv-2104.14840».amsgradSecondMoment`,
  `Papers.«arxiv-2104.14840».amsgradScaling` (`isAdaptiveScalingBound_amsgradScaling`),
  `Papers.«arxiv-2104.14840».adafomSecondMoment`,
  `Papers.«arxiv-2104.14840».adafomScaling` (`isAdaptiveScalingBound_adafomScaling`),
  `Papers.«arxiv-2104.14840».adamVelocity`,
  `Papers.«arxiv-2104.14840».adamPlusSecondMoment`,
  `Papers.«arxiv-2104.14840».adamPlusScaling` (`isAdaptiveScalingBound_adamPlusScaling`),
  `Papers.«arxiv-2104.14840».adaBoundSecondMoment`,
  `Papers.«arxiv-2104.14840».adaBoundScaling` (`isAdaptiveScalingBound_adaBoundScaling`).
* **Coordinatewise smooth descent (Lemma 2)**:
  `Papers.«arxiv-2104.14840».smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».smooth_adaptive_descent_le`,
  `Papers.«arxiv-2104.14840».condExp_smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».integral_smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».integral_smooth_adaptive_descent_le`.
* **Non-vacuity and sharpness witnesses**:
  `Papers.«arxiv-2104.14840».exists_coordSampleOracle_witness`,
  `Papers.«arxiv-2104.14840».exists_table2_scaling_witnesses`,
  `Papers.«arxiv-2104.14840».exists_smooth_hadamard_descent_witness`,
  `Papers.«arxiv-2104.14840».exists_neg_step_violating_hadamard_descent`,
  `Papers.«arxiv-2104.14840».exists_large_step_violating_hadamard_descent`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 4, Assumption 1 (`\label{ass:1}`, `lines 474–480`): `TauCeti.HasLipschitzGrad`,
  `Papers.«arxiv-2104.14840».IsAffineVarOracle`,
  `Papers.«arxiv-2104.14840».IsFilteredAffineVarOracle`.
* Section 4, coordinate-sampling remark (`line 482`):
  `Papers.«arxiv-2104.14840».coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».integral_coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».integral_norm_coordSampleEstimator_sub_sq`,
  `Papers.«arxiv-2104.14840».isAffineVarOracle_coordSampleEstimator`,
  `Papers.«arxiv-2104.14840».not_bounded_var_coordSampleEstimator`.
* Section 4, Table 2 (`\label{tab:2}`, `lines 487–510`, `543–555`):
  `Papers.«arxiv-2104.14840».shbScaling`, `Papers.«arxiv-2104.14840».adamScaling`,
  `Papers.«arxiv-2104.14840».amsgradScaling`, `Papers.«arxiv-2104.14840».adafomScaling`,
  `Papers.«arxiv-2104.14840».adamPlusScaling`,
  `Papers.«arxiv-2104.14840».adaBoundScaling`, and their `isAdaptiveScalingBound_*` lemmas.
* Section 4, Algorithm 1 (`\label{alg:adam}`, `lines 525–539`) and Assumption 2 (`\label{ass:2}`,
  `lines 540–542`): `Papers.«arxiv-2104.14840».asaSeq`,
  `Papers.«arxiv-2104.14840».IsAdaptiveScalingBound`,
  `Papers.«arxiv-2104.14840».IsStochasticAdaptiveBound`.
* Section 4, Lemma 2 (`\label{lem:3}`, `lines 561–570`) and Appendix B (`lines 877–888`):
  `Papers.«arxiv-2104.14840».smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».smooth_adaptive_descent_le`,
  `Papers.«arxiv-2104.14840».condExp_smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».integral_smooth_hadamard_descent_le`,
  `Papers.«arxiv-2104.14840».integral_smooth_adaptive_descent_le`.

## Formalization notes

* Assumption 2 (`\label{ass:2}`, `line 541`) writes `0 < c_l < c_u` and `c_l ≤ ‖s_{t,i}‖ ≤ c_u`;
  the formalization uses `c_l ≤ c_u` (covering SHB `c_l = c_u = 1` and AdaBound `c_l ≤ c_u`) and
  un-normed coordinate bounds `c_l ≤ s_{t,i} ≤ c_u` (equivalent for positive adaptive scalings
  and required for Lemma 2 `\label{lem:3}`).
* Table 2 (`\label{tab:2}`, `lines 498–506`) and `line 549` write AdaBound's clipped second
  moment at index `u_t` rather than `u_{t+1}` (formalized at `t + 1` to match Algorithm 1 step 4),
  and omit initial bounds (`0 ≤ u_0, u'_0 ≤ G^2` for Adam/AMSGrad, `‖v_0‖ ≤ G` for Adam$^+$) as
  well as `0 ≤ β'_t ≤ 1`, `0 ≤ G`, and `0 < G_0` needed for the stated `(c_l, c_u)` constants.
* The remark after Assumption 1 (`line 482`) writes `≤ (d - 1) ‖∇F(x)‖^2`, whereas exact
  equality `= (d - 1) ‖∇F(x)‖^2` holds; Lemma 2 (`\label{lem:3}`) tacitly assumes `0 ≤ η_t`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Coordinatewise Euclidean operations and Hadamard bounds -/

section Hadamard

variable {d : ℕ}

/-- Coordinatewise (Hadamard) product of two vectors in `EuclideanSpace ℝ (Fin d)`. -/
def hadamard (s v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ s i * v i

/-- Defining formula for `Papers.«arxiv-2104.14840».hadamard`. -/
theorem hadamard_def (s v : EuclideanSpace ℝ (Fin d)) :
    hadamard s v = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ s i * v i := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2104.14840».hadamard`. -/
@[simp, grind =]
theorem hadamard_apply (s v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    hadamard s v i = s i * v i := rfl

/-- Left zero absorption for `hadamard`. -/
@[simp, grind =]
theorem hadamard_zero_left (v : EuclideanSpace ℝ (Fin d)) : hadamard 0 v = 0 := by ext i; simp

/-- Right zero absorption for `hadamard`. -/
@[simp, grind =]
theorem hadamard_zero_right (s : EuclideanSpace ℝ (Fin d)) : hadamard s 0 = 0 := by ext i; simp

/-- Left scalar multiplication compatibility for `hadamard`. -/
theorem hadamard_smul_left (c : ℝ) (s v : EuclideanSpace ℝ (Fin d)) :
    hadamard (c • s) v = c • hadamard s v := by ext i; simp [mul_assoc]

/-- Right scalar multiplication compatibility for `hadamard`. -/
theorem hadamard_smul_right (c : ℝ) (s v : EuclideanSpace ℝ (Fin d)) :
    hadamard s (c • v) = c • hadamard s v := by ext i; simp [mul_left_comm]

/-- Continuity of the coordinatewise Hadamard product on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_hadamard :
    Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ hadamard p.1 p.2 := by
  change Continuous fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
    WithLp.toLp 2 (fun i ↦ p.1 i * p.2 i)
  refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_fst).mul
    ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_snd)

/-- Coordinatewise square `v ↦ hadamard v v` in `EuclideanSpace ℝ (Fin d)`. -/
def coordSq (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) := hadamard v v

/-- Defining formula for `Papers.«arxiv-2104.14840».coordSq`. -/
theorem coordSq_def (v : EuclideanSpace ℝ (Fin d)) : coordSq v = hadamard v v := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2104.14840».coordSq`. -/
@[simp, grind =]
theorem coordSq_apply (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) : coordSq v i = v i ^ 2 := by
  rw [coordSq_def, hadamard_apply, sq]

/-- Adaptive diagonal scaling `i ↦ (Real.sqrt (u i) + G₀)⁻¹` in `EuclideanSpace ℝ (Fin d)`. -/
def adaScaling (G₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (Real.sqrt (u i) + G₀)⁻¹

/-- Defining formula for `Papers.«arxiv-2104.14840».adaScaling`. -/
theorem adaScaling_def (G₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    adaScaling G₀ u = (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (Real.sqrt (u i) + G₀)⁻¹ := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2104.14840».adaScaling`. -/
@[simp, grind =]
theorem adaScaling_apply (G₀ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    adaScaling G₀ u i = (Real.sqrt (u i) + G₀)⁻¹ := rfl

private lemma adaScaling_mem_of_bounds {G₀ B : ℝ} (hG₀ : 0 < G₀)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ∀ i, 0 ≤ u i ∧ u i ≤ B) (i : Fin d) :
    (Real.sqrt B + G₀)⁻¹ ≤ adaScaling G₀ u i ∧ adaScaling G₀ u i ≤ G₀⁻¹ := by
  have hsqrt_le : Real.sqrt (u i) ≤ Real.sqrt B := Real.sqrt_le_sqrt (hu i).2
  have hsqrt_nn : 0 ≤ Real.sqrt (u i) := Real.sqrt_nonneg _
  have hden_pos : 0 < Real.sqrt (u i) + G₀ := by linarith
  have hB_nn : 0 ≤ Real.sqrt B := Real.sqrt_nonneg B
  rw [adaScaling_apply]
  exact ⟨(inv_le_inv₀ (by linarith) hden_pos).mpr (by linarith),
    (inv_le_inv₀ hden_pos hG₀).mpr (by linarith)⟩

/-- Inner product expansion `⟪u, hadamard s v⟫ = ∑ i, s i * (u i * v i)`. -/
theorem inner_hadamard_eq_sum (s u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, hadamard s v⟫ = ∑ i : Fin d, s i * (u i * v i) := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hadamard_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Squared Euclidean norm expansion `‖hadamard s v‖ ^ 2 = ∑ i, s i ^ 2 * v i ^ 2`. -/
theorem norm_hadamard_sq_eq_sum (s v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard s v‖ ^ 2 = ∑ i : Fin d, s i ^ 2 * v i ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hadamard_apply, mul_pow]

/-- Upper bound `‖hadamard s v‖ ^ 2 ≤ b ^ 2 * ‖v‖ ^ 2` for `0 ≤ a ≤ s i ≤ b`. -/
theorem norm_hadamard_sq_le {a b : ℝ} (ha : 0 ≤ a) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ b) (v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard s v‖ ^ 2 ≤ b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_hadamard_sq_eq_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsi_nn : 0 ≤ s i := ha.trans (hs i).1
  exact mul_le_mul_of_nonneg_right (by nlinarith [(hs i).2]) (sq_nonneg (v i))

/-- Lower bound `a ^ 2 * ‖v‖ ^ 2 ≤ ‖hadamard s v‖ ^ 2` for `0 ≤ a ≤ s i`. -/
theorem le_norm_hadamard_sq {a : ℝ} (ha : 0 ≤ a) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, a ≤ s i) (v : EuclideanSpace ℝ (Fin d)) :
    a ^ 2 * ‖v‖ ^ 2 ≤ ‖hadamard s v‖ ^ 2 := by
  rw [norm_hadamard_sq_eq_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (by nlinarith [hs i]) (sq_nonneg _)

/-- Norm upper bound `‖hadamard s v‖ ≤ b * ‖v‖` when `0 ≤ a` and `∀ i, a ≤ s i ∧ s i ≤ b`. -/
theorem norm_hadamard_le {a b : ℝ} (ha : 0 ≤ a) {s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, a ≤ s i ∧ s i ≤ b) (v : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard s v‖ ≤ b * ‖v‖ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv0 : v = 0 := by ext i; exact Fin.elim0 i
    simp [hv0]
  · have hb : 0 ≤ b := ha.trans ((hs ⟨0, hd⟩).1.trans (hs ⟨0, hd⟩).2)
    have hmul_sq : ‖hadamard s v‖ ^ 2 ≤ (b * ‖v‖) ^ 2 := by
      simpa only [mul_pow] using norm_hadamard_sq_le ha hs v
    nlinarith [norm_nonneg (hadamard s v), mul_nonneg hb (norm_nonneg v)]

end Hadamard

section MeasurabilityAndIntegrability

/-- `hadamard (s ω) (v ω)` preserves `MemLp` when `s` is a.e. strongly measurable with a.e.
bounded nonnegative coordinates and `v ∈ L^p(P)`. -/
theorem memLp_hadamard {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} {P : Measure Ω} {p : ℝ≥0∞}
    {a b : ℝ} (ha : 0 ≤ a) {s v : Ω → EuclideanSpace ℝ (Fin d)}
    (hs_meas : AEStronglyMeasurable s P) (hs : ∀ᵐ ω ∂P, ∀ i, a ≤ s ω i ∧ s ω i ≤ b)
    (hv : MemLp v p P) : MemLp (fun ω ↦ hadamard (s ω) (v ω)) p P := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ hadamard (s ω) (v ω)) P :=
    continuous_hadamard.comp_aestronglyMeasurable (hs_meas.prodMk hv.aestronglyMeasurable)
  refine (hv.norm.const_mul b).mono' hmeas ?_
  filter_upwards [hs] with ω hω
  exact norm_hadamard_le ha hω (v ω)

/-- Strong measurability of `ω ↦ hadamard (s ω) (v ω)` with respect to any sub-`σ`-algebra. -/
theorem stronglyMeasurable_hadamard {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {s v : Ω → EuclideanSpace ℝ (Fin d)} (hs : StronglyMeasurable[m] s)
    (hv : StronglyMeasurable[m] v) : StronglyMeasurable[m] (fun ω ↦ hadamard (s ω) (v ω)) :=
  continuous_hadamard.comp_stronglyMeasurable (hs.prodMk hv)

/-- For `TauCeti.HasLipschitzGrad L_F F gradF` on a finite measure space, `MemLp x 2 P` implies
`MemLp (fun ω ↦ gradF (x ω)) 2 P`. -/
theorem memLp_grad_of_hasLipschitzGrad {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P]
    {L_F : ℝ} {F : E → ℝ} {gradF : E → E} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    {x : Ω → E} (hx : MemLp x 2 P) : MemLp (fun ω ↦ gradF (x ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradF 0‖ + L_F * ‖x ω‖) 2 P :=
    (memLp_const ‖gradF 0‖).add (hx.norm.const_mul L_F)
  refine hbd.mono' (hF.continuous_grad.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := hF.lipschitz (x ω) 0; rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradF (x ω)) (gradF 0)]

/-- For `TauCeti.HasLipschitzGrad L_F F gradF` on a finite measure space, `MemLp x 2 P` implies
`Integrable (fun ω ↦ F (x ω)) P`. -/
theorem integrable_comp_of_hasLipschitzGrad {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P]
    {L_F : ℝ} {F : E → ℝ} {gradF : E → E} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    {x : Ω → E} (hx : MemLp x 2 P) : Integrable (fun ω ↦ F (x ω)) P := by
  have hdom : Integrable (fun ω ↦ |F 0| + ‖gradF 0‖ * ‖x ω‖ + (L_F / 2) * ‖x ω‖ ^ 2) P :=
    ((integrable_const |F 0|).add ((hx.integrable one_le_two).norm.const_mul ‖gradF 0‖)).add
      ((hx.integrable_norm_pow (by norm_num)).const_mul (L_F / 2))
  refine hdom.mono' (hF.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := hF.abs_sub_sub_inner_le 0 (x ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradF 0) (x ω)
  have htri : |F (x ω)| ≤ |F (x ω) - F 0 - ⟪gradF 0, x ω⟫| + |F 0 + ⟪gradF 0, x ω⟫| := by
    simpa only [sub_add_add_cancel, sub_add_cancel] using
      abs_add_le (F (x ω) - F 0 - ⟪gradF 0, x ω⟫) (F 0 + ⟪gradF 0, x ω⟫)
  linarith [abs_add_le (F 0) ⟪gradF 0, x ω⟫]

end MeasurabilityAndIntegrability

/-! ### Assumption 1: Unbiased stochastic oracle with affine variance bound -/

section AffineVarianceOracle

/-- Unbiased stochastic gradient oracle with affine gradient-norm variance bound
`∫ ω, ‖oracle x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 * (1 + c * ‖gradF x‖ ^ 2)` (`0 ≤ σ`, `0 < c`). -/
def IsAffineVarOracle {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (gradF : E → E) (oracle : E → Ω → E) (σ c : ℝ) : Prop :=
  0 ≤ σ ∧ 0 < c ∧ ∀ x : E, MemLp (oracle x) 2 P ∧ (∫ ω, oracle x ω ∂P = gradF x) ∧
    ∫ ω, ‖oracle x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 * (1 + c * ‖gradF x‖ ^ 2)

/-- Defining formula for `Papers.«arxiv-2104.14840».IsAffineVarOracle`. -/
theorem isAffineVarOracle_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (gradF : E → E) (oracle : E → Ω → E) (σ c : ℝ) :
    IsAffineVarOracle P gradF oracle σ c =
      (0 ≤ σ ∧ 0 < c ∧ ∀ x : E, MemLp (oracle x) 2 P ∧ (∫ ω, oracle x ω ∂P = gradF x) ∧
        ∫ ω, ‖oracle x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 * (1 + c * ‖gradF x‖ ^ 2)) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsAffineVarOracle`. -/
@[simp, grind =]
theorem isAffineVarOracle_iff {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} {gradF : E → E} {oracle : E → Ω → E} {σ c : ℝ} :
    IsAffineVarOracle P gradF oracle σ c ↔
      0 ≤ σ ∧ 0 < c ∧ ∀ x : E, MemLp (oracle x) 2 P ∧ (∫ ω, oracle x ω ∂P = gradF x) ∧
        ∫ ω, ‖oracle x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2 * (1 + c * ‖gradF x‖ ^ 2) := Iff.rfl

/-- Any unbiased stochastic oracle with uniform variance bound `≤ σ ^ 2` satisfies
`IsAffineVarOracle` for every `c > 0`. -/
theorem isAffineVarOracle_of_bounded_var {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Measure Ω} {gradF : E → E}
    {oracle : E → Ω → E} {σ c : ℝ} (hσ : 0 ≤ σ) (hc : 0 < c) (hL2 : ∀ x, MemLp (oracle x) 2 P)
    (hunbiased : ∀ x, ∫ ω, oracle x ω ∂P = gradF x)
    (hvar : ∀ x, ∫ ω, ‖oracle x ω - gradF x‖ ^ 2 ∂P ≤ σ ^ 2) :
    IsAffineVarOracle P gradF oracle σ c := by
  refine ⟨hσ, hc, fun x ↦ ⟨hL2 x, hunbiased x, (hvar x).trans ?_⟩⟩
  have h1 : 1 ≤ 1 + c * ‖gradF x‖ ^ 2 := by
    have hnn : 0 ≤ c * ‖gradF x‖ ^ 2 := mul_nonneg hc.le (sq_nonneg _)
    linarith
  nlinarith [sq_nonneg σ]

/-- Filtered sequence form of Assumption 1: at each step `t`, `O t ∈ L²(P)` satisfies
`P[O t | ℱ t] =ᵐ[P] fun ω ↦ gradF (x t ω)` and conditional variance bounded a.e. by
`σ ^ 2 * (1 + c * ‖gradF (x t ω)‖ ^ 2)`. -/
def IsFilteredAffineVarOracle {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : Measure Ω) (ℱ : Filtration ℕ m)
    (gradF : E → E) (x O : ℕ → Ω → E) (σ c : ℝ) : Prop :=
  0 ≤ σ ∧ 0 < c ∧ ∀ t : ℕ, MemLp (O t) 2 P ∧ (P[O t | ℱ t] =ᵐ[P] fun ω ↦ gradF (x t ω)) ∧
    P[fun ω ↦ ‖O t ω - gradF (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ σ ^ 2 * (1 + c * ‖gradF (x t ω)‖ ^ 2)

/-- Defining formula for `Papers.«arxiv-2104.14840».IsFilteredAffineVarOracle`. -/
theorem isFilteredAffineVarOracle_def {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Measure Ω) (ℱ : Filtration ℕ m) (gradF : E → E) (x O : ℕ → Ω → E) (σ c : ℝ) :
    IsFilteredAffineVarOracle P ℱ gradF x O σ c =
      (0 ≤ σ ∧ 0 < c ∧ ∀ t : ℕ, MemLp (O t) 2 P ∧ (P[O t | ℱ t] =ᵐ[P] fun ω ↦ gradF (x t ω)) ∧
        P[fun ω ↦ ‖O t ω - gradF (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
          fun ω ↦ σ ^ 2 * (1 + c * ‖gradF (x t ω)‖ ^ 2)) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsFilteredAffineVarOracle`. -/
@[simp, grind =]
theorem isFilteredAffineVarOracle_iff {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {ℱ : Filtration ℕ m} {gradF : E → E} {x O : ℕ → Ω → E} {σ c : ℝ} :
    IsFilteredAffineVarOracle P ℱ gradF x O σ c ↔
      0 ≤ σ ∧ 0 < c ∧ ∀ t : ℕ, MemLp (O t) 2 P ∧ (P[O t | ℱ t] =ᵐ[P] fun ω ↦ gradF (x t ω)) ∧
        P[fun ω ↦ ‖O t ω - gradF (x t ω)‖ ^ 2 | ℱ t] ≤ᵐ[P]
          fun ω ↦ σ ^ 2 * (1 + c * ‖gradF (x t ω)‖ ^ 2) := Iff.rfl

/-- Unconditional variance bound implied by `IsFilteredAffineVarOracle` when
`ω ↦ gradF (x t ω)` lies in `L²(P)`. -/
theorem integral_sq_sub_le_of_isFilteredAffineVarOracle {Ω E : Type*} {m : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m} {gradF : E → E}
    {x O : ℕ → Ω → E} {σ c : ℝ} (horacle : IsFilteredAffineVarOracle P ℱ gradF x O σ c)
    {t : ℕ} (hg_L2 : MemLp (fun ω ↦ gradF (x t ω)) 2 P) :
    ∫ ω, ‖O t ω - gradF (x t ω)‖ ^ 2 ∂P ≤ σ ^ 2 * (1 + c * ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) := by
  have hg_sq_int := hg_L2.integrable_norm_pow (by norm_num)
  have hrhs_int : Integrable (fun ω ↦ σ ^ 2 * (1 + c * ‖gradF (x t ω)‖ ^ 2)) P :=
    ((integrable_const (1 : ℝ)).add (hg_sq_int.const_mul c)).const_mul (σ ^ 2)
  have hint := integral_mono_ae integrable_condExp hrhs_int (horacle.2.2 t).2.2
  rw [integral_condExp (ℱ.le t)] at hint
  refine hint.trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) (hg_sq_int.const_mul c),
    integral_const, probReal_univ, one_smul, integral_const_mul]

end AffineVarianceOracle

/-! ### Coordinate-sampling stochastic estimator (Remark after Assumption 1) -/

section CoordinateSampling

/-- Coordinate-sampling stochastic gradient estimator
`O j = d • (e_j ∘ v)` for `v : EuclideanSpace ℝ (Fin d)` and `j : Fin d`. -/
def coordSampleEstimator {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EuclideanSpace ℝ (Fin d) :=
  (d : ℝ) • ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if i = j then v i else 0)

/-- Defining formula for `Papers.«arxiv-2104.14840».coordSampleEstimator`. -/
theorem coordSampleEstimator_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    coordSampleEstimator v j =
      (d : ℝ) • ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ if i = j then v i else 0) := rfl

/-- Coordinatewise evaluation of `Papers.«arxiv-2104.14840».coordSampleEstimator`. -/
@[simp, grind =]
theorem coordSampleEstimator_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (j i : Fin d) :
    coordSampleEstimator v j i = (d : ℝ) * (if i = j then v i else 0) := rfl

/-- Square-integrability of `coordSampleEstimator v` under `uniformFinMeasure d`. -/
theorem memLp_coordSampleEstimator {d : ℕ} [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (coordSampleEstimator v) 2
      (ProbabilityTheory.uniformFinMeasure d (Nat.pos_of_ne_zero (NeZero.ne d))) := by
  let M : ℝ := ∑ j : Fin d, ‖coordSampleEstimator v j‖
  refine MemLp.of_bound (Measurable.of_discrete.aestronglyMeasurable) M
    (Eventually.of_forall fun j ↦ ?_)
  exact Finset.single_le_sum (fun k _ ↦ norm_nonneg (coordSampleEstimator v k)) (Finset.mem_univ j)

/-- Unbiasedness of the coordinate-sampling estimator: `E[O] = v` under `uniformFinMeasure d`. -/
theorem integral_coordSampleEstimator {d : ℕ} [NeZero d] (v : EuclideanSpace ℝ (Fin d)) :
    ∫ j, coordSampleEstimator v j ∂
        (ProbabilityTheory.uniformFinMeasure d (Nat.pos_of_ne_zero (NeZero.ne d))) = v := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [integral_fintype .of_finite]
  ext i
  simp only [ProbabilityTheory.uniformFinMeasure_real_singleton]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hsum : (∑ j : Fin d, ((d : ℝ)⁻¹ • coordSampleEstimator v j).ofLp i) =
      ∑ j : Fin d, (d : ℝ)⁻¹ * coordSampleEstimator v j i := Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hsum]
  simp_rw [coordSampleEstimator_apply, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]
  simp

/-- Exact variance `E‖O - v‖ ^ 2 = ((d : ℝ) - 1) * ‖v‖ ^ 2` under `uniformFinMeasure d`. -/
theorem integral_norm_coordSampleEstimator_sub_sq {d : ℕ} [NeZero d]
    (v : EuclideanSpace ℝ (Fin d)) :
    ∫ j, ‖coordSampleEstimator v j - v‖ ^ 2 ∂
        (ProbabilityTheory.uniformFinMeasure d (Nat.pos_of_ne_zero (NeZero.ne d))) =
      ((d : ℝ) - 1) * ‖v‖ ^ 2 := by
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [ProbabilityTheory.integral_uniformFinMeasure d hd_pos]
  have hterm : ∀ j : Fin d, ‖coordSampleEstimator v j - v‖ ^ 2 =
      ∑ i : Fin d, if i = j then ((d : ℝ) - 1) ^ 2 * v i ^ 2 else v i ^ 2 := fun j ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [PiLp.sub_apply, coordSampleEstimator_apply]; split_ifs <;> ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin d,
      (∑ j : Fin d, if i = j then ((d : ℝ) - 1) ^ 2 * v i ^ 2 else v i ^ 2) =
        (d : ℝ) * ((d : ℝ) - 1) * v i ^ 2 := fun i ↦ by
    have hsum_ite :
        (∑ j : Fin d, if i = j then ((d : ℝ) - 1) ^ 2 * v i ^ 2 else v i ^ 2) =
          ((d : ℝ) - 1) ^ 2 * v i ^ 2 + ∑ j ∈ Finset.univ.erase i, v i ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte, add_right_inj]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.ne_of_mem_erase hj).symm]
    rw [hsum_ite, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd_pos, Nat.cast_one]
    ring
  simp_rw [hinner, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd_ne, one_mul]

/-- The coordinate-sampling estimator satisfies `IsAffineVarOracle` for any `σ > 0` with
`c = max 1 (((d : ℝ) - 1) / σ ^ 2)`. -/
theorem isAffineVarOracle_coordSampleEstimator {d : ℕ} [NeZero d]
    (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) {σ : ℝ} (hσ : 0 < σ) :
    IsAffineVarOracle
      (ProbabilityTheory.uniformFinMeasure d (Nat.pos_of_ne_zero (NeZero.ne d)))
      gradF (fun x j ↦ coordSampleEstimator (gradF x) j) σ
      (max 1 (((d : ℝ) - 1) / σ ^ 2)) := by
  refine ⟨hσ.le, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x ↦ ?_⟩
  refine ⟨memLp_coordSampleEstimator (gradF x), integral_coordSampleEstimator (gradF x), ?_⟩
  rw [integral_norm_coordSampleEstimator_sub_sq (gradF x)]
  have hc_ge : ((d : ℝ) - 1) / σ ^ 2 ≤ max 1 (((d : ℝ) - 1) / σ ^ 2) := le_max_right _ _
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hmul : (d : ℝ) - 1 ≤ σ ^ 2 * max 1 (((d : ℝ) - 1) / σ ^ 2) := by
    calc (d : ℝ) - 1 = σ ^ 2 * (((d : ℝ) - 1) / σ ^ 2) := by field_simp [hσ.ne']
      _ ≤ σ ^ 2 * max 1 (((d : ℝ) - 1) / σ ^ 2) := mul_le_mul_of_nonneg_left hc_ge hσ2.le
  calc ((d : ℝ) - 1) * ‖gradF x‖ ^ 2
      ≤ σ ^ 2 * max 1 (((d : ℝ) - 1) / σ ^ 2) * ‖gradF x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
    _ ≤ σ ^ 2 * (1 + max 1 (((d : ℝ) - 1) / σ ^ 2) * ‖gradF x‖ ^ 2) := by nlinarith [hσ2]

/-- For `d ≥ 2`, the coordinate-sampling estimator violates every gradient-independent variance
bound `E‖O(x) - x‖^2 ≤ σ₀^2` across `x : EuclideanSpace ℝ (Fin d)`. -/
theorem not_bounded_var_coordSampleEstimator {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ σ₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin d),
      ∫ j, ‖coordSampleEstimator x j - x‖ ^ 2 ∂
          (ProbabilityTheory.uniformFinMeasure d (by omega)) ≤ σ₀ ^ 2 := by
  rintro ⟨σ₀, hσ₀⟩
  have hd_pos : 1 ≤ d := by omega
  have : NeZero d := ⟨by omega⟩
  let x : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd_pos⟩ (|σ₀| + 1)
  have hx_norm : ‖x‖ = |σ₀| + 1 := by
    simp [x, PiLp.norm_single, abs_of_nonneg (by positivity : 0 ≤ |σ₀| + 1)]
  have hbound := hσ₀ x
  rw [integral_norm_coordSampleEstimator_sub_sq x, hx_norm] at hbound
  have hd_sub : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hsq : σ₀ ^ 2 + 1 ≤ (|σ₀| + 1) ^ 2 := by
    have hnn : 0 ≤ |σ₀| := abs_nonneg σ₀
    nlinarith [sq_abs σ₀]
  have h1 : (|σ₀| + 1) ^ 2 ≤ ((d : ℝ) - 1) * (|σ₀| + 1) ^ 2 := by nlinarith [sq_nonneg (|σ₀| + 1)]
  linarith

end CoordinateSampling

/-! ### Algorithm 1 (Adam-Style Algorithms) and Assumption 2 -/

section AlgorithmAndAssumptionTwo

section AsaSeq

variable {d : ℕ} (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (β η : ℕ → ℝ)
  (s O : ℕ → EuclideanSpace ℝ (Fin d))

/-- Adam-Style Algorithm (ASA) iterate sequence `(x t, v t)` in `EuclideanSpace ℝ (Fin d)`:
`v (t + 1) = β t • v t + (1 - β t) • O t`, `x (t + 1) = x t - η t • hadamard (s t) (v (t + 1))`. -/
def asaSeq : ℕ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0 => (x₀, v₀)
  | t + 1 =>
    let p := asaSeq t
    let vNext := β t • p.2 + (1 - β t) • O t
    (p.1 - η t • hadamard (s t) vNext, vNext)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».asaSeq`. -/
theorem asaSeq_def (t : ℕ) :
    asaSeq x₀ v₀ β η s O t =
      Nat.casesOn t (x₀, v₀) fun k ↦
        let p := asaSeq x₀ v₀ β η s O k
        let vNext := β k • p.2 + (1 - β k) • O k
        (p.1 - η k • hadamard (s k) vNext, vNext) := by cases t <;> rfl

/-- Initial state `(x₀, v₀)` of `asaSeq`. -/
@[simp, grind =]
theorem asaSeq_zero : asaSeq x₀ v₀ β η s O 0 = (x₀, v₀) := rfl

/-- One-step transition of `asaSeq`. -/
theorem asaSeq_succ (t : ℕ) :
    asaSeq x₀ v₀ β η s O (t + 1) =
      let p := asaSeq x₀ v₀ β η s O t
      let vNext := β t • p.2 + (1 - β t) • O t
      (p.1 - η t • hadamard (s t) vNext, vNext) := rfl

/-- Momentum velocity recurrence `(asaSeq x₀ v₀ β η s O (t + 1)).2`. -/
@[simp, grind =]
theorem asaSeq_succ_snd (t : ℕ) :
    (asaSeq x₀ v₀ β η s O (t + 1)).2 = β t • (asaSeq x₀ v₀ β η s O t).2 + (1 - β t) • O t := rfl

/-- Iterate recurrence `(asaSeq x₀ v₀ β η s O (t + 1)).1` in terms of step `t`. -/
@[simp, grind =]
theorem asaSeq_succ_fst (t : ℕ) :
    (asaSeq x₀ v₀ β η s O (t + 1)).1 =
      (asaSeq x₀ v₀ β η s O t).1 -
        η t • hadamard (s t) (β t • (asaSeq x₀ v₀ β η s O t).2 + (1 - β t) • O t) := rfl

/-- Iterate update `x (t + 1) = x t - η t • hadamard (s t) (v (t + 1))`. -/
theorem asaSeq_fst_succ (t : ℕ) :
    (asaSeq x₀ v₀ β η s O (t + 1)).1 =
      (asaSeq x₀ v₀ β η s O t).1 - η t • hadamard (s t) (asaSeq x₀ v₀ β η s O (t + 1)).2 := rfl

end AsaSeq

/-- Uniform coordinatewise scaling bound (`0 < c_l ≤ c_u` and `∀ t i, c_l ≤ s t i ≤ c_u`). -/
def IsAdaptiveScalingBound {d : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) (c_l c_u : ℝ) : Prop :=
  0 < c_l ∧ c_l ≤ c_u ∧ ∀ t i, c_l ≤ s t i ∧ s t i ≤ c_u

/-- Defining condition for `Papers.«arxiv-2104.14840».IsAdaptiveScalingBound`. -/
theorem isAdaptiveScalingBound_def {d : ℕ} (s : ℕ → EuclideanSpace ℝ (Fin d)) (c_l c_u : ℝ) :
    IsAdaptiveScalingBound s c_l c_u =
      (0 < c_l ∧ c_l ≤ c_u ∧ ∀ t i, c_l ≤ s t i ∧ s t i ≤ c_u) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsAdaptiveScalingBound`. -/
@[simp, grind =]
theorem isAdaptiveScalingBound_iff {d : ℕ} {s : ℕ → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ} :
    IsAdaptiveScalingBound s c_l c_u ↔
      0 < c_l ∧ c_l ≤ c_u ∧ ∀ t i, c_l ≤ s t i ∧ s t i ≤ c_u := Iff.rfl

namespace IsAdaptiveScalingBound
variable {d : ℕ} {s : ℕ → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ}
/-- Strict positivity of the lower scaling bound `c_l`. -/
theorem pos_lower (h : IsAdaptiveScalingBound s c_l c_u) : 0 < c_l := h.1
/-- Ordering `c_l ≤ c_u` of the scaling bounds. -/
theorem lower_le_upper (h : IsAdaptiveScalingBound s c_l c_u) : c_l ≤ c_u := h.2.1
/-- Strict positivity of the upper scaling bound `c_u`. -/
theorem pos_upper (h : IsAdaptiveScalingBound s c_l c_u) : 0 < c_u := h.1.trans_le h.2.1
/-- Coordinatewise bounds `c_l ≤ s t i ∧ s t i ≤ c_u`. -/
theorem coord_bounds (h : IsAdaptiveScalingBound s c_l c_u) (t : ℕ) (i : Fin d) :
    c_l ≤ s t i ∧ s t i ≤ c_u := h.2.2 t i
end IsAdaptiveScalingBound

/-- Step displacement bound along `asaSeq` under `IsAdaptiveScalingBound s c_l c_u`:
`‖x (t + 1) - x t‖ ^ 2 ≤ η t ^ 2 * c_u ^ 2 * ‖v (t + 1)‖ ^ 2`. -/
theorem norm_asaSeq_fst_succ_sub_sq_le {d : ℕ} (x₀ v₀ : EuclideanSpace ℝ (Fin d))
    (β η : ℕ → ℝ) {s : ℕ → EuclideanSpace ℝ (Fin d)} (O : ℕ → EuclideanSpace ℝ (Fin d))
    {c_l c_u : ℝ} (hs : IsAdaptiveScalingBound s c_l c_u) (t : ℕ) :
    ‖(asaSeq x₀ v₀ β η s O (t + 1)).1 - (asaSeq x₀ v₀ β η s O t).1‖ ^ 2 ≤
      η t ^ 2 * c_u ^ 2 * ‖(asaSeq x₀ v₀ β η s O (t + 1)).2‖ ^ 2 := by
  rw [asaSeq_fst_succ, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_hadamard_sq_le hs.1.le (hs.2.2 t) (asaSeq x₀ v₀ β η s O (t + 1)).2) (sq_nonneg _)

/-- Stochastic coordinatewise adaptive scaling bound (`0 < c_l ≤ c_u` and
`∀ t ω i, c_l ≤ s t ω i ∧ s t ω i ≤ c_u`). -/
def IsStochasticAdaptiveBound {Ω : Type*} {d : ℕ} (s : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (c_l c_u : ℝ) : Prop :=
  0 < c_l ∧ c_l ≤ c_u ∧ ∀ t ω i, c_l ≤ s t ω i ∧ s t ω i ≤ c_u

/-- Defining condition for `Papers.«arxiv-2104.14840».IsStochasticAdaptiveBound`. -/
theorem isStochasticAdaptiveBound_def {Ω : Type*} {d : ℕ}
    (s : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (c_l c_u : ℝ) :
    IsStochasticAdaptiveBound s c_l c_u =
      (0 < c_l ∧ c_l ≤ c_u ∧ ∀ t ω i, c_l ≤ s t ω i ∧ s t ω i ≤ c_u) := rfl

/-- Characterization of `Papers.«arxiv-2104.14840».IsStochasticAdaptiveBound`. -/
@[simp, grind =]
theorem isStochasticAdaptiveBound_iff {Ω : Type*} {d : ℕ}
    {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ} :
    IsStochasticAdaptiveBound s c_l c_u ↔
      0 < c_l ∧ c_l ≤ c_u ∧ ∀ t ω i, c_l ≤ s t ω i ∧ s t ω i ≤ c_u := Iff.rfl

/-- Each sample path `ω ↦ (fun t ↦ s t ω)` satisfies `IsAdaptiveScalingBound`. -/
theorem IsStochasticAdaptiveBound.isAdaptiveScalingBound {Ω : Type*} {d : ℕ}
    {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ}
    (h : IsStochasticAdaptiveBound s c_l c_u) (ω : Ω) :
    IsAdaptiveScalingBound (fun t ↦ s t ω) c_l c_u := ⟨h.1, h.2.1, fun t i ↦ h.2.2 t ω i⟩

/-- Under `IsStochasticAdaptiveBound s c_l c_u`, if `s t` is `ℱ (t + 1)`-strongly measurable
and `v ∈ L²(P)`, then `ω ↦ hadamard (s t ω) (v ω)` lies in `L²(P)`. -/
theorem memLp_hadamard_of_isStochasticAdaptiveBound {Ω : Type*} {m : MeasurableSpace Ω}
    {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℕ m}
    {s : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ}
    (hs : IsStochasticAdaptiveBound s c_l c_u) {t : ℕ}
    (hs_meas : StronglyMeasurable[ℱ (t + 1)] (s t))
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ hadamard (s t ω) (v ω)) 2 P :=
  memLp_hadamard hs.1.le (hs_meas.mono (ℱ.le (t + 1))).aestronglyMeasurable
    (Eventually.of_forall fun ω i ↦ hs.2.2 t ω i) hv

/-- Adaptedness (`ℱ t`-strong measurability) of the stochastic `asaSeq` trajectory `(x t, v t)`
when `x₀, v₀` are `ℱ 0`-strongly measurable and `O t, s t` are `ℱ (t + 1)`-strongly measurable. -/
theorem stronglyMeasurable_asaSeq {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {β η : ℕ → ℝ} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hx₀ : StronglyMeasurable[ℱ 0] x₀) (hv₀ : StronglyMeasurable[ℱ 0] v₀)
    (hs : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hO : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t)) (t : ℕ) :
    StronglyMeasurable[ℱ t]
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).1) ∧
      StronglyMeasurable[ℱ t]
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).2) := by
  induction t with
  | zero => exact ⟨hx₀, hv₀⟩
  | succ t ih =>
    have hx_mono : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).1) :=
      ih.1.mono (ℱ.mono (Nat.le_succ t))
    have hv_mono : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).2) :=
      ih.2.mono (ℱ.mono (Nat.le_succ t))
    have hvNext : StronglyMeasurable[ℱ (t + 1)]
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) (t + 1)).2) := by
      simp only [asaSeq_succ_snd]
      exact (hv_mono.const_smul (β t)).add ((hO t).const_smul (1 - β t))
    refine ⟨?_, hvNext⟩
    simp only [asaSeq_fst_succ]
    exact hx_mono.sub ((stronglyMeasurable_hadamard (hs t) hvNext).const_smul (η t))

/-- Square-integrability (`L²(P)`) of the stochastic `asaSeq` trajectory `(x t, v t)` under
`IsStochasticAdaptiveBound`. -/
theorem memLp_asaSeq {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} {ℱ : Filtration ℕ m} {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)}
    {β η : ℕ → ℝ} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {c_l c_u : ℝ}
    (hx₀ : MemLp x₀ 2 P) (hv₀ : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t)) (hO_L2 : ∀ t, MemLp (O t) 2 P) (t : ℕ) :
    MemLp (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).1) 2 P ∧
      MemLp (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) t).2) 2 P := by
  induction t with
  | zero => exact ⟨hx₀, hv₀⟩
  | succ t ih =>
    have hvNext : MemLp
        (fun ω ↦ (asaSeq (x₀ ω) (v₀ ω) β η (fun k ↦ s k ω) (fun k ↦ O k ω) (t + 1)).2) 2 P := by
      simp only [asaSeq_succ_snd]
      exact (ih.2.const_smul (β t)).add ((hO_L2 t).const_smul (1 - β t))
    refine ⟨?_, hvNext⟩
    simp only [asaSeq_fst_succ]
    exact ih.1.sub
      ((memLp_hadamard_of_isStochasticAdaptiveBound hs_bd (hs_meas t) hvNext).const_smul (η t))

end AlgorithmAndAssumptionTwo

/-! ### Table 2 concrete adaptive second-moment and scaling rules -/

section TableTwo

section SHB
variable {d : ℕ}

/-- Constant unit second-moment sequence `u_{t+1} = 1` for SHB (`G₀ = 0`). -/
def shbSecondMoment : ℕ → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1

/-- Defining formula for `Papers.«arxiv-2104.14840».shbSecondMoment`. -/
theorem shbSecondMoment_def (t : ℕ) :
    shbSecondMoment (d := d) t = (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ 1 := rfl

/-- Coordinatewise evaluation of `shbSecondMoment`. -/
@[simp, grind =]
theorem shbSecondMoment_apply (t : ℕ) (i : Fin d) : shbSecondMoment (d := d) t i = 1 := rfl

/-- SHB scaling factor `s_t = adaScaling 0 (shbSecondMoment (t + 1))`. -/
def shbScaling : ℕ → EuclideanSpace ℝ (Fin d) :=
  fun t ↦ adaScaling 0 (shbSecondMoment (d := d) (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».shbScaling`. -/
theorem shbScaling_def (t : ℕ) :
    shbScaling (d := d) t = adaScaling 0 (shbSecondMoment (d := d) (t + 1)) := rfl

/-- Coordinatewise evaluation `shbScaling t i = 1`. -/
@[simp, grind =]
theorem shbScaling_apply (t : ℕ) (i : Fin d) : shbScaling (d := d) t i = 1 := by
  rw [shbScaling_def, adaScaling_apply, shbSecondMoment_apply]; norm_num

/-- SHB satisfies `IsAdaptiveScalingBound` with `c_l = 1` and `c_u = 1`. -/
theorem isAdaptiveScalingBound_shbScaling : IsAdaptiveScalingBound (shbScaling (d := d)) 1 1 :=
  ⟨zero_lt_one, le_rfl, fun t i ↦ by simp⟩

/-- Under constant `β`, `η`, and `shbScaling`, `asaSeq` reduces identically to `smaSeq`. -/
theorem asaSeq_shbScaling_eq_smaSeq (x₀ v₀ : EuclideanSpace ℝ (Fin d)) (β η : ℝ)
    (O : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    asaSeq x₀ v₀ (fun _ ↦ β) (fun _ ↦ η) (shbScaling (d := d)) O t =
      smaSeq x₀ v₀ (1 - β) η O t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ihx := congrArg Prod.fst ih
    have ihv := congrArg Prod.snd ih
    ext i
    · simp only [asaSeq_succ_fst, smaSeq_succ_fst, PiLp.sub_apply, PiLp.smul_apply,
        PiLp.add_apply, hadamard_apply, shbScaling_apply, one_mul, ihx, ihv, smul_eq_mul]
      ring
    · simp only [asaSeq_succ_snd, smaSeq_succ_snd, PiLp.add_apply, PiLp.smul_apply, ihv,
        smul_eq_mul]
      ring

end SHB

section Adam
variable {d : ℕ} (G₀ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (β' : ℕ → ℝ)
  (O : ℕ → EuclideanSpace ℝ (Fin d))

/-- Adam exponential moving average of coordinatewise squared gradients:
`u (t + 1) i = β' t * u t i + (1 - β' t) * O t i ^ 2`. -/
def adamSecondMoment : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₀
  | t + 1 =>
    let u := adamSecondMoment t
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ β' t * u i + (1 - β' t) * O t i ^ 2

/-- Defining recurrence for `Papers.«arxiv-2104.14840».adamSecondMoment`. -/
theorem adamSecondMoment_def (t : ℕ) :
    adamSecondMoment u₀ β' O t = Nat.casesOn t u₀ fun k ↦
      let u := adamSecondMoment u₀ β' O k
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ β' k * u i + (1 - β' k) * O k i ^ 2 := by
  cases t <;> rfl

/-- Initial second-moment vector of `adamSecondMoment`. -/
@[simp, grind =]
theorem adamSecondMoment_zero : adamSecondMoment u₀ β' O 0 = u₀ := rfl

/-- Coordinatewise recurrence of `adamSecondMoment`. -/
@[simp, grind =]
theorem adamSecondMoment_succ_apply (t : ℕ) (i : Fin d) :
    adamSecondMoment u₀ β' O (t + 1) i =
      β' t * adamSecondMoment u₀ β' O t i + (1 - β' t) * O t i ^ 2 := rfl

private lemma adamSecondMoment_bounds {G : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)} {β' : ℕ → ℝ}
    {O : ℕ → EuclideanSpace ℝ (Fin d)} (hβ' : ∀ t, 0 ≤ β' t ∧ β' t ≤ 1)
    (hu₀ : ∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ G ^ 2) (hO : ∀ t i, |O t i| ≤ G) (t : ℕ) (i : Fin d) :
    0 ≤ adamSecondMoment u₀ β' O t i ∧ adamSecondMoment u₀ β' O t i ≤ G ^ 2 := by
  induction t with
  | zero => exact hu₀ i
  | succ t ih =>
    rw [adamSecondMoment_succ_apply]
    have h1β : 0 ≤ 1 - β' t := sub_nonneg.mpr (hβ' t).2
    have hOsq : O t i ^ 2 ≤ G ^ 2 := by
      simpa only [sq_abs] using (by nlinarith [abs_nonneg (O t i), hO t i] : |O t i| ^ 2 ≤ G ^ 2)
    refine ⟨add_nonneg (mul_nonneg (hβ' t).1 ih.1) (mul_nonneg h1β (sq_nonneg _)), ?_⟩
    have hle1 := mul_le_mul_of_nonneg_left ih.2 (hβ' t).1
    have hle2 := mul_le_mul_of_nonneg_left hOsq h1β
    linarith

/-- Adam adaptive step-size scaling factor `adaScaling G₀ (adamSecondMoment u₀ β' O (t + 1))`. -/
def adamScaling (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaScaling G₀ (adamSecondMoment u₀ β' O (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».adamScaling`. -/
theorem adamScaling_def (t : ℕ) :
    adamScaling G₀ u₀ β' O t = adaScaling G₀ (adamSecondMoment u₀ β' O (t + 1)) := rfl

/-- Coordinatewise evaluation of `adamScaling`. -/
@[simp, grind =]
theorem adamScaling_apply (t : ℕ) (i : Fin d) :
    adamScaling G₀ u₀ β' O t i = (Real.sqrt (adamSecondMoment u₀ β' O (t + 1) i) + G₀)⁻¹ := rfl

end Adam

/-- Adam satisfies `IsAdaptiveScalingBound` with `c_l = (G + G₀)⁻¹` and `c_u = G₀⁻¹`. -/
theorem isAdaptiveScalingBound_adamScaling {d : ℕ} {G₀ G : ℝ} {u₀ : EuclideanSpace ℝ (Fin d)}
    {β' : ℕ → ℝ} {O : ℕ → EuclideanSpace ℝ (Fin d)} (hG₀ : 0 < G₀) (hG : 0 ≤ G)
    (hβ' : ∀ t, 0 ≤ β' t ∧ β' t ≤ 1) (hu₀ : ∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ G ^ 2)
    (hO : ∀ t i, |O t i| ≤ G) :
    IsAdaptiveScalingBound (adamScaling G₀ u₀ β' O) (G + G₀)⁻¹ G₀⁻¹ := by
  refine ⟨inv_pos.mpr (by linarith), (inv_le_inv₀ (by linarith) hG₀).mpr (by linarith),
    fun t i ↦ ?_⟩
  have hmem := adaScaling_mem_of_bounds hG₀ (adamSecondMoment_bounds hβ' hu₀ hO (t + 1)) i
  simpa only [Real.sqrt_sq hG, ← adamScaling_def] using hmem

section AMSGrad
variable {d : ℕ} (G₀ : ℝ) (u₀ u'₀ : EuclideanSpace ℝ (Fin d)) (β' : ℕ → ℝ)
  (O : ℕ → EuclideanSpace ℝ (Fin d))

/-- AMSGrad second-moment sequence:
`u (t + 1) i = max (u t i) (adamSecondMoment u'₀ β' O (t + 1) i)`. -/
def amsgradSecondMoment : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => u₀
  | t + 1 =>
    let u := amsgradSecondMoment t
    let u'Next := adamSecondMoment u'₀ β' O (t + 1)
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ max (u i) (u'Next i)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».amsgradSecondMoment`. -/
theorem amsgradSecondMoment_def (t : ℕ) :
    amsgradSecondMoment u₀ u'₀ β' O t = Nat.casesOn t u₀ fun k ↦
      let u := amsgradSecondMoment u₀ u'₀ β' O k
      let u'Next := adamSecondMoment u'₀ β' O (k + 1)
      (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ max (u i) (u'Next i) := by cases t <;> rfl

/-- Initial second-moment vector of `amsgradSecondMoment`. -/
@[simp, grind =]
theorem amsgradSecondMoment_zero : amsgradSecondMoment u₀ u'₀ β' O 0 = u₀ := rfl

/-- Coordinatewise recurrence of `amsgradSecondMoment`. -/
@[simp, grind =]
theorem amsgradSecondMoment_succ_apply (t : ℕ) (i : Fin d) :
    amsgradSecondMoment u₀ u'₀ β' O (t + 1) i =
      max (amsgradSecondMoment u₀ u'₀ β' O t i) (adamSecondMoment u'₀ β' O (t + 1) i) := rfl

/-- AMSGrad adaptive step-size scaling `adaScaling G₀ (amsgradSecondMoment u₀ u'₀ β' O (t + 1))`. -/
def amsgradScaling (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaScaling G₀ (amsgradSecondMoment u₀ u'₀ β' O (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».amsgradScaling`. -/
theorem amsgradScaling_def (t : ℕ) :
    amsgradScaling G₀ u₀ u'₀ β' O t =
      adaScaling G₀ (amsgradSecondMoment u₀ u'₀ β' O (t + 1)) := rfl

/-- Coordinatewise evaluation of `amsgradScaling`. -/
@[simp, grind =]
theorem amsgradScaling_apply (t : ℕ) (i : Fin d) :
    amsgradScaling G₀ u₀ u'₀ β' O t i =
      (Real.sqrt (amsgradSecondMoment u₀ u'₀ β' O (t + 1) i) + G₀)⁻¹ := rfl

end AMSGrad

/-- AMSGrad satisfies `IsAdaptiveScalingBound` with `c_l = (G + G₀)⁻¹` and `c_u = G₀⁻¹`. -/
theorem isAdaptiveScalingBound_amsgradScaling {d : ℕ} {G₀ G : ℝ}
    {u₀ u'₀ : EuclideanSpace ℝ (Fin d)} {β' : ℕ → ℝ} {O : ℕ → EuclideanSpace ℝ (Fin d)}
    (hG₀ : 0 < G₀) (hG : 0 ≤ G) (hβ' : ∀ t, 0 ≤ β' t ∧ β' t ≤ 1)
    (hu₀ : ∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ G ^ 2) (hu'₀ : ∀ i, 0 ≤ u'₀ i ∧ u'₀ i ≤ G ^ 2)
    (hO : ∀ t i, |O t i| ≤ G) :
    IsAdaptiveScalingBound (amsgradScaling G₀ u₀ u'₀ β' O) (G + G₀)⁻¹ G₀⁻¹ := by
  have hbd : ∀ t i, 0 ≤ amsgradSecondMoment u₀ u'₀ β' O t i ∧
      amsgradSecondMoment u₀ u'₀ β' O t i ≤ G ^ 2 := fun t i ↦ by
    induction t with
    | zero => exact hu₀ i
    | succ t ih =>
      have hu' := adamSecondMoment_bounds hβ' hu'₀ hO (t + 1) i
      rw [amsgradSecondMoment_succ_apply]
      exact ⟨le_max_of_le_left ih.1, max_le ih.2 hu'.2⟩
  refine ⟨inv_pos.mpr (by linarith), (inv_le_inv₀ (by linarith) hG₀).mpr (by linarith),
    fun t i ↦ ?_⟩
  have hmem := adaScaling_mem_of_bounds hG₀ (hbd (t + 1)) i
  simpa only [Real.sqrt_sq hG, ← amsgradScaling_def] using hmem

section AdaFom
variable {d : ℕ} (G₀ : ℝ) (O : ℕ → EuclideanSpace ℝ (Fin d))

/-- AdaFom (AdaGrad) averaged squared-gradient second moment:
`u (t + 1) i = (t + 1 : ℝ)⁻¹ * ∑ j ∈ Finset.range (t + 1), O j i ^ 2` (with `u 0 = 0`). -/
def adafomSecondMoment (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (t : ℝ)⁻¹ * ∑ j ∈ Finset.range t, O j i ^ 2

/-- Defining formula for `Papers.«arxiv-2104.14840».adafomSecondMoment`. -/
theorem adafomSecondMoment_def (t : ℕ) : adafomSecondMoment O t =
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ (t : ℝ)⁻¹ * ∑ j ∈ Finset.range t, O j i ^ 2 := rfl

/-- Coordinatewise evaluation of `adafomSecondMoment` at step `t + 1`. -/
@[simp, grind =]
theorem adafomSecondMoment_succ_apply (t : ℕ) (i : Fin d) :
    adafomSecondMoment O (t + 1) i =
      ((t : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (t + 1), O j i ^ 2 := by
  rw [adafomSecondMoment_def]; simp [Nat.cast_add, Nat.cast_one]

/-- AdaFom adaptive step-size scaling factor `adaScaling G₀ (adafomSecondMoment O (t + 1))`. -/
def adafomScaling (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaScaling G₀ (adafomSecondMoment O (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».adafomScaling`. -/
theorem adafomScaling_def (t : ℕ) :
    adafomScaling G₀ O t = adaScaling G₀ (adafomSecondMoment O (t + 1)) := rfl

/-- Coordinatewise evaluation of `adafomScaling`. -/
@[simp, grind =]
theorem adafomScaling_apply (t : ℕ) (i : Fin d) :
    adafomScaling G₀ O t i = (Real.sqrt (adafomSecondMoment O (t + 1) i) + G₀)⁻¹ := rfl

end AdaFom

/-- AdaFom satisfies `IsAdaptiveScalingBound` with `c_l = (G + G₀)⁻¹` and `c_u = G₀⁻¹`. -/
theorem isAdaptiveScalingBound_adafomScaling {d : ℕ} {G₀ G : ℝ} {O : ℕ → EuclideanSpace ℝ (Fin d)}
    (hG₀ : 0 < G₀) (hG : 0 ≤ G) (hO : ∀ t i, |O t i| ≤ G) :
    IsAdaptiveScalingBound (adafomScaling G₀ O) (G + G₀)⁻¹ G₀⁻¹ := by
  have hbd : ∀ t i, 0 ≤ adafomSecondMoment O (t + 1) i ∧
      adafomSecondMoment O (t + 1) i ≤ G ^ 2 := fun t i ↦ by
    rw [adafomSecondMoment_succ_apply]
    have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (t + 1), O j i ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hsum_le : ∑ j ∈ Finset.range (t + 1), O j i ^ 2 ≤ ((t : ℝ) + 1) * G ^ 2 := calc
      ∑ j ∈ Finset.range (t + 1), O j i ^ 2
          ≤ ∑ _ ∈ Finset.range (t + 1), G ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hsq : |O j i| ^ 2 ≤ G ^ 2 := by nlinarith [abs_nonneg (O j i), hO j i]
            simpa only [sq_abs] using hsq
      _ = ((t : ℝ) + 1) * G ^ 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_nonneg (inv_nonneg.mpr ht_pos.le) hsum_nn, ?_⟩
    calc ((t : ℝ) + 1)⁻¹ * ∑ j ∈ Finset.range (t + 1), O j i ^ 2
        ≤ ((t : ℝ) + 1)⁻¹ * (((t : ℝ) + 1) * G ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr ht_pos.le)
      _ = G ^ 2 := by field_simp [ht_pos.ne']
  refine ⟨inv_pos.mpr (by linarith), (inv_le_inv₀ (by linarith) hG₀).mpr (by linarith),
    fun t i ↦ ?_⟩
  have hmem := adaScaling_mem_of_bounds hG₀ (hbd t) i
  simpa only [Real.sqrt_sq hG, ← adafomScaling_def] using hmem

section AdamPlus
variable {d : ℕ} (G₀ : ℝ) (v₀ : EuclideanSpace ℝ (Fin d)) (β : ℕ → ℝ)
  (O : ℕ → EuclideanSpace ℝ (Fin d))

/-- First-order momentum velocity sequence `v (t + 1) = β t • v t + (1 - β t) • O t`. -/
def adamVelocity : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | t + 1 => β t • adamVelocity t + (1 - β t) • O t

/-- Defining recurrence for `Papers.«arxiv-2104.14840».adamVelocity`. -/
theorem adamVelocity_def (t : ℕ) : adamVelocity v₀ β O t =
    Nat.casesOn t v₀ fun k ↦ β k • adamVelocity v₀ β O k + (1 - β k) • O k := by cases t <;> rfl

/-- Initial momentum velocity `adamVelocity v₀ β O 0 = v₀`. -/
@[simp, grind =]
theorem adamVelocity_zero : adamVelocity v₀ β O 0 = v₀ := rfl

/-- One-step recurrence for `adamVelocity`. -/
@[simp, grind =]
theorem adamVelocity_succ (t : ℕ) :
    adamVelocity v₀ β O (t + 1) = β t • adamVelocity v₀ β O t + (1 - β t) • O t := rfl

/-- The second component of `asaSeq` equals `adamVelocity`. -/
theorem asaSeq_snd_eq_adamVelocity (x₀ : EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ)
    (s : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (asaSeq x₀ v₀ β η s O t).2 = adamVelocity v₀ β O t := by
  induction t with | zero => rfl | succ t ih => simp [ih]

/-- Adam$^+$ second moment `u t i = ‖adamVelocity v₀ β O t‖`. -/
def adamPlusSecondMoment (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ ‖adamVelocity v₀ β O t‖

/-- Defining formula for `Papers.«arxiv-2104.14840».adamPlusSecondMoment`. -/
theorem adamPlusSecondMoment_def (t : ℕ) : adamPlusSecondMoment v₀ β O t =
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun _ ↦ ‖adamVelocity v₀ β O t‖ := rfl

/-- Coordinatewise evaluation of `adamPlusSecondMoment`. -/
@[simp, grind =]
theorem adamPlusSecondMoment_apply (t : ℕ) (i : Fin d) :
    adamPlusSecondMoment v₀ β O t i = ‖adamVelocity v₀ β O t‖ := rfl

/-- Adam$^+$ adaptive step-size scaling `adaScaling G₀ (adamPlusSecondMoment v₀ β O (t + 1))`. -/
def adamPlusScaling (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaScaling G₀ (adamPlusSecondMoment v₀ β O (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».adamPlusScaling`. -/
theorem adamPlusScaling_def (t : ℕ) :
    adamPlusScaling G₀ v₀ β O t = adaScaling G₀ (adamPlusSecondMoment v₀ β O (t + 1)) := rfl

/-- Coordinatewise evaluation of `adamPlusScaling`. -/
@[simp, grind =]
theorem adamPlusScaling_apply (t : ℕ) (i : Fin d) :
    adamPlusScaling G₀ v₀ β O t i = (Real.sqrt ‖adamVelocity v₀ β O (t + 1)‖ + G₀)⁻¹ := rfl

end AdamPlus

/-- Adam$^+$ satisfies `IsAdaptiveScalingBound` with `c_l = (Real.sqrt G + G₀)⁻¹` and
`c_u = G₀⁻¹`. -/
theorem isAdaptiveScalingBound_adamPlusScaling {d : ℕ} {G₀ G : ℝ} {v₀ : EuclideanSpace ℝ (Fin d)}
    {β : ℕ → ℝ} {O : ℕ → EuclideanSpace ℝ (Fin d)} (hG₀ : 0 < G₀)
    (hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 1) (hv₀ : ‖v₀‖ ≤ G) (hO : ∀ t, ‖O t‖ ≤ G) :
    IsAdaptiveScalingBound (adamPlusScaling G₀ v₀ β O) (Real.sqrt G + G₀)⁻¹ G₀⁻¹ := by
  have hv_le : ∀ t, ‖adamVelocity v₀ β O t‖ ≤ G := fun t ↦ by
    induction t with
    | zero => exact hv₀
    | succ t ih =>
      rw [adamVelocity_succ]
      have h1β : 0 ≤ 1 - β t := sub_nonneg.mpr (hβ t).2
      calc ‖β t • adamVelocity v₀ β O t + (1 - β t) • O t‖
          ≤ ‖β t • adamVelocity v₀ β O t‖ + ‖(1 - β t) • O t‖ := norm_add_le _ _
        _ = β t * ‖adamVelocity v₀ β O t‖ + (1 - β t) * ‖O t‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (hβ t).1, Real.norm_of_nonneg h1β]
        _ ≤ β t * G + (1 - β t) * G := by
            gcongr
            · exact (hβ t).1
            · exact hO t
        _ = G := by ring
  have hsqrt_nn : 0 ≤ Real.sqrt G := Real.sqrt_nonneg G
  refine ⟨inv_pos.mpr (by linarith), (inv_le_inv₀ (by linarith) hG₀).mpr (by linarith),
    fun t i ↦ ?_⟩
  exact adaScaling_mem_of_bounds hG₀ (fun _ ↦ ⟨norm_nonneg _, hv_le (t + 1)⟩) i

section AdaBound
variable {d : ℕ} (c_l c_u : ℝ) (u'₀ : EuclideanSpace ℝ (Fin d)) (β' : ℕ → ℝ)
  (O : ℕ → EuclideanSpace ℝ (Fin d))

/-- AdaBound clipped second moment:
`u (t + 1) i = min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (adamSecondMoment u'₀ β' O (t + 1) i))`. -/
def adaBoundSecondMoment : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (u'₀ i))
  | t + 1 =>
    let u'Next := adamSecondMoment u'₀ β' O (t + 1)
    (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (u'Next i))

/-- Defining formula for `Papers.«arxiv-2104.14840».adaBoundSecondMoment`. -/
theorem adaBoundSecondMoment_def (t : ℕ) :
    adaBoundSecondMoment c_l c_u u'₀ β' O t = Nat.casesOn t
      ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦ min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (u'₀ i)))
      fun k ↦
        let u'Next := adamSecondMoment u'₀ β' O (k + 1)
        (WithLp.equiv 2 (Fin d → ℝ)).symm fun i ↦
          min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (u'Next i)) := by cases t <;> rfl

/-- Coordinatewise formula of `adaBoundSecondMoment` at step `t + 1`. -/
@[simp, grind =]
theorem adaBoundSecondMoment_succ_apply (t : ℕ) (i : Fin d) :
    adaBoundSecondMoment c_l c_u u'₀ β' O (t + 1) i =
      min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (adamSecondMoment u'₀ β' O (t + 1) i)) := rfl

/-- AdaBound adaptive step-size scaling factor (`G₀ = 0`):
`adaScaling 0 (adaBoundSecondMoment c_l c_u u'₀ β' O (t + 1))`. -/
def adaBoundScaling (t : ℕ) : EuclideanSpace ℝ (Fin d) :=
  adaScaling 0 (adaBoundSecondMoment c_l c_u u'₀ β' O (t + 1))

/-- Defining formula for `Papers.«arxiv-2104.14840».adaBoundScaling`. -/
theorem adaBoundScaling_def (t : ℕ) :
    adaBoundScaling c_l c_u u'₀ β' O t =
      adaScaling 0 (adaBoundSecondMoment c_l c_u u'₀ β' O (t + 1)) := rfl

/-- Coordinatewise evaluation of `adaBoundScaling`. -/
@[simp, grind =]
theorem adaBoundScaling_apply (t : ℕ) (i : Fin d) :
    adaBoundScaling c_l c_u u'₀ β' O t i =
      (Real.sqrt (adaBoundSecondMoment c_l c_u u'₀ β' O (t + 1) i))⁻¹ := by
  rw [adaBoundScaling_def, adaScaling_apply, add_zero]

end AdaBound

/-- AdaBound satisfies `IsAdaptiveScalingBound` with parameters `(c_l, c_u)` unconditionally
for `0 < c_l ≤ c_u`. -/
theorem isAdaptiveScalingBound_adaBoundScaling {d : ℕ} {c_l c_u : ℝ} (hc_l : 0 < c_l)
    (hlu : c_l ≤ c_u) (u'₀ : EuclideanSpace ℝ (Fin d)) (β' : ℕ → ℝ)
    (O : ℕ → EuclideanSpace ℝ (Fin d)) :
    IsAdaptiveScalingBound (adaBoundScaling c_l c_u u'₀ β' O) c_l c_u := by
  have hc_u : 0 < c_u := hc_l.trans_le hlu
  have hinv_le : c_u⁻¹ ≤ c_l⁻¹ := (inv_le_inv₀ hc_u hc_l).mpr hlu
  have hinv_sq_le : c_u⁻¹ ^ 2 ≤ c_l⁻¹ ^ 2 := by
    nlinarith [inv_nonneg.mpr hc_u.le, inv_nonneg.mpr hc_l.le]
  refine ⟨hc_l, hlu, fun t i ↦ ?_⟩
  rw [adaBoundScaling_apply, adaBoundSecondMoment_succ_apply]
  set u : ℝ := min (c_l⁻¹ ^ 2) (max (c_u⁻¹ ^ 2) (adamSecondMoment u'₀ β' O (t + 1) i))
  have hu_ge : c_u⁻¹ ^ 2 ≤ u := le_min hinv_sq_le (le_max_left _ _)
  have hu_le : u ≤ c_l⁻¹ ^ 2 := min_le_left _ _
  have hsqrt_ge : c_u⁻¹ ≤ Real.sqrt u := by
    simpa only [Real.sqrt_sq (inv_nonneg.mpr hc_u.le)] using Real.sqrt_le_sqrt hu_ge
  have hsqrt_le : Real.sqrt u ≤ c_l⁻¹ := by
    simpa only [Real.sqrt_sq (inv_nonneg.mpr hc_l.le)] using Real.sqrt_le_sqrt hu_le
  have hsqrt_pos : 0 < Real.sqrt u := (inv_pos.mpr hc_u).trans_le hsqrt_ge
  exact ⟨by simpa only [inv_inv] using (inv_le_inv₀ (inv_pos.mpr hc_l) hsqrt_pos).mpr hsqrt_le,
    by simpa only [inv_inv] using (inv_le_inv₀ hsqrt_pos (inv_pos.mpr hc_u)).mpr hsqrt_ge⟩

end TableTwo

/-! ### Coordinatewise smooth descent inequality (Lemma 2 and Appendix B) -/

section SmoothHadamardDescent

/-- **Coordinatewise smooth descent inequality (Lemma 2):** for `L_F`-smooth `(F, gradF)` on
`EuclideanSpace ℝ (Fin d)`, `0 < c_l ≤ c_u`, `0 ≤ η`, coordinatewise step sizes
`η * c_l ≤ teta i ≤ η * c_u`, and `η * L_F ≤ c_l / (2 * c_u ^ 2)`:
`F (x - hadamard teta v_next) ≤ F x + (η * c_u / 2) * ‖gradF x - v_next‖ ^ 2 -
(η * c_l / 2) * ‖gradF x‖ ^ 2 - (η * c_l / 4) * ‖v_next‖ ^ 2`. -/
theorem smooth_hadamard_descent_le {d : ℕ} {L_F c_l c_u η : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη : 0 ≤ η)
    {x v_next teta : EuclideanSpace ℝ (Fin d)}
    (hteta : ∀ i, η * c_l ≤ teta i ∧ teta i ≤ η * c_u) (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) :
    F (x - hadamard teta v_next) ≤
      F x + (η * c_u / 2) * ‖gradF x - v_next‖ ^ 2 -
        (η * c_l / 2) * ‖gradF x‖ ^ 2 - (η * c_l / 4) * ‖v_next‖ ^ 2 := by
  have hc_u : 0 < c_u := hc_l.trans_le hcu
  have hdesc := hF.apply_le_add_inner_add_div_norm_sq x (x - hadamard teta v_next)
  rw [sub_sub_cancel_left, inner_neg_right, norm_neg] at hdesc
  have hpol :
      -⟪gradF x, hadamard teta v_next⟫ =
        (1 / 2 : ℝ) * ∑ i : Fin d, teta i * (gradF x i - v_next i) ^ 2 -
          (1 / 2 : ℝ) * ∑ i : Fin d, teta i * gradF x i ^ 2 -
          (1 / 2 : ℝ) * ∑ i : Fin d, teta i * v_next i ^ 2 := by
    rw [inner_hadamard_eq_sum]
    have hsum : (-∑ i : Fin d, teta i * (gradF x i * v_next i)) =
        ∑ i : Fin d, ((1 / 2 : ℝ) * (teta i * (gradF x i - v_next i) ^ 2) -
          (1 / 2 : ℝ) * (teta i * gradF x i ^ 2) - (1 / 2 : ℝ) * (teta i * v_next i ^ 2)) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]; simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 :
      ∑ i : Fin d, teta i * (gradF x i - v_next i) ^ 2 ≤ (η * c_u) * ‖gradF x - v_next‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      rw [PiLp.sub_apply]; exact mul_le_mul_of_nonneg_right (hteta i).2 (sq_nonneg _)
  have hterm2 : (η * c_l) * ‖gradF x‖ ^ 2 ≤ ∑ i : Fin d, teta i * gradF x i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hteta i).1 (sq_nonneg _)
  have hterm3 : (η * c_l) * ‖v_next‖ ^ 2 ≤ ∑ i : Fin d, teta i * v_next i ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hteta i).1 (sq_nonneg _)
  have hquad : L_F / 2 * ‖hadamard teta v_next‖ ^ 2 ≤
      L_F / 2 * ((η * c_u) ^ 2 * ‖v_next‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (norm_hadamard_sq_le (mul_nonneg hη hc_l.le) hteta v_next)
      (div_nonneg hF.nonneg zero_le_two)
  have hstep_sq : η ^ 2 * c_u ^ 2 * L_F ≤ η * c_l / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hηL (mul_nonneg hη (sq_nonneg c_u))
    have hsimp : c_l / (2 * c_u ^ 2) * (η * c_u ^ 2) = η * c_l / 2 := by field_simp [hc_u.ne']
    linarith [show (η * L_F) * (η * c_u ^ 2) = η ^ 2 * c_u ^ 2 * L_F by ring]
  have hv_coeff : L_F / 2 * (η * c_u) ^ 2 - (1 / 2 : ℝ) * (η * c_l) ≤ -(η * c_l / 4) := by
    have hrew : L_F / 2 * (η * c_u) ^ 2 = (η ^ 2 * c_u ^ 2 * L_F) / 2 := by ring
    linarith
  have hv_term :
      (L_F / 2 * (η * c_u) ^ 2 - (1 / 2 : ℝ) * (η * c_l)) * ‖v_next‖ ^ 2 ≤
        -(η * c_l / 4) * ‖v_next‖ ^ 2 := mul_le_mul_of_nonneg_right hv_coeff (sq_nonneg ‖v_next‖)
  linarith

/-- Specialization of `smooth_hadamard_descent_le` to `teta = η • s` with
`∀ i, c_l ≤ s i ∧ s i ≤ c_u`. -/
theorem smooth_adaptive_descent_le {d : ℕ} {L_F c_l c_u η : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη : 0 ≤ η)
    {x v_next s : EuclideanSpace ℝ (Fin d)}
    (hs : ∀ i, c_l ≤ s i ∧ s i ≤ c_u) (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) :
    F (x - η • hadamard s v_next) ≤
      F x + (η * c_u / 2) * ‖gradF x - v_next‖ ^ 2 -
        (η * c_l / 2) * ‖gradF x‖ ^ 2 - (η * c_l / 4) * ‖v_next‖ ^ 2 := by
  rw [← hadamard_smul_left]
  refine smooth_hadamard_descent_le hF hc_l hcu hη (fun i ↦ ?_) hηL
  rw [PiLp.smul_apply, smul_eq_mul]
  exact ⟨mul_le_mul_of_nonneg_left (hs i).1 hη, mul_le_mul_of_nonneg_left (hs i).2 hη⟩

private lemma hadamard_descent_integrables {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {L_F c_l c_u η : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hη : 0 ≤ η)
    {x x_next v_next teta : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_L2 : MemLp x 2 P) (hv_L2 : MemLp v_next 2 P) (hteta_meas : AEStronglyMeasurable teta P)
    (hteta : ∀ᵐ ω ∂P, ∀ i, η * c_l ≤ teta ω i ∧ teta ω i ≤ η * c_u)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - hadamard (teta ω) (v_next ω)) :
    Integrable (fun ω ↦ F (x ω)) P ∧ Integrable (fun ω ↦ F (x_next ω)) P ∧
      Integrable (fun ω ↦ ‖gradF (x ω)‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖gradF (x ω) - v_next ω‖ ^ 2) P ∧
      Integrable (fun ω ↦ ‖v_next ω‖ ^ 2) P := by
  have hstep_L2 := memLp_hadamard (mul_nonneg hη hc_l.le) hteta_meas hteta hv_L2
  have hx_next_L2 : MemLp x_next 2 P := (hx_L2.sub hstep_L2).ae_eq hx_next.symm
  have hg_L2 := memLp_grad_of_hasLipschitzGrad hF hx_L2
  exact ⟨integrable_comp_of_hasLipschitzGrad hF hx_L2,
    integrable_comp_of_hasLipschitzGrad hF hx_next_L2, hg_L2.integrable_norm_pow (by norm_num),
    (hg_L2.sub hv_L2).integrable_norm_pow (by norm_num), hv_L2.integrable_norm_pow (by norm_num)⟩

/-- Conditional expectation form of Lemma 2: if `x` is `ℱ t`-strongly measurable and
`x_next =ᵐ[P] x - hadamard teta v_next`, then `P[F (x_next) | ℱ t]` satisfies the coordinatewise
smooth descent bound a.e. -/
theorem condExp_smooth_hadamard_descent_le {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ m} {t : ℕ}
    {L_F c_l c_u η : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη : 0 ≤ η)
    (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) {x x_next v_next teta : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_meas : StronglyMeasurable[ℱ t] x) (hx_L2 : MemLp x 2 P) (hv_L2 : MemLp v_next 2 P)
    (hteta_meas : AEStronglyMeasurable teta P)
    (hteta : ∀ᵐ ω ∂P, ∀ i, η * c_l ≤ teta ω i ∧ teta ω i ≤ η * c_u)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - hadamard (teta ω) (v_next ω)) :
    P[fun ω ↦ F (x_next ω) | ℱ t] ≤ᵐ[P]
      fun ω ↦ F (x ω) + (η * c_u / 2) * P[fun ω' ↦ ‖gradF (x ω') - v_next ω'‖ ^ 2 | ℱ t] ω -
        (η * c_l / 2) * ‖gradF (x ω)‖ ^ 2 -
        (η * c_l / 4) * P[fun ω' ↦ ‖v_next ω'‖ ^ 2 | ℱ t] ω := by
  obtain ⟨hFx_int, hFx_next_int, hg_sq_int, herr_sq_int, hv_sq_int⟩ :=
    hadamard_descent_integrables hF hc_l hη hx_L2 hv_L2 hteta_meas hteta hx_next
  let c₁ : ℝ := η * c_u / 2
  let c₂ : ℝ := η * c_l / 2
  let c₃ : ℝ := η * c_l / 4
  let rhs : Ω → ℝ :=
    (((fun ω ↦ F (x ω)) + c₁ • fun ω ↦ ‖gradF (x ω) - v_next ω‖ ^ 2) -
      c₂ • fun ω ↦ ‖gradF (x ω)‖ ^ 2) - c₃ • fun ω ↦ ‖v_next ω‖ ^ 2
  have hrhs_int : Integrable rhs P :=
    ((hFx_int.add (herr_sq_int.smul c₁)).sub (hg_sq_int.smul c₂)).sub (hv_sq_int.smul c₃)
  have hae_le : (fun ω ↦ F (x_next ω)) ≤ᵐ[P] rhs := by
    filter_upwards [hteta, hx_next] with ω hω hxn
    rw [hxn]
    simpa only [rhs, c₁, c₂, c₃, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      smooth_hadamard_descent_le hF hc_l hcu hη hω hηL
  have hcond_F : P[fun ω ↦ F (x ω) | ℱ t] = fun ω ↦ F (x ω) :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hF.continuous.comp_stronglyMeasurable hx_meas) hFx_int
  have hg_meas : StronglyMeasurable[ℱ t] (fun ω ↦ ‖gradF (x ω)‖ ^ 2) :=
    ((hF.continuous_grad.comp_stronglyMeasurable hx_meas).norm).pow 2
  have hcond_g : P[c₂ • fun ω ↦ ‖gradF (x ω)‖ ^ 2 | ℱ t] = fun ω ↦ c₂ * ‖gradF (x ω)‖ ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hg_meas.const_mul c₂) (hg_sq_int.const_mul c₂)
  filter_upwards [condExp_mono hFx_next_int hrhs_int hae_le (m := ℱ t),
    condExp_sub ((hFx_int.add (herr_sq_int.smul c₁)).sub (hg_sq_int.smul c₂))
      (hv_sq_int.smul c₃) (ℱ t),
    condExp_sub (hFx_int.add (herr_sq_int.smul c₁)) (hg_sq_int.smul c₂) (ℱ t),
    condExp_add hFx_int (herr_sq_int.smul c₁) (ℱ t),
    condExp_smul c₁ (fun ω ↦ ‖gradF (x ω) - v_next ω‖ ^ 2) (ℱ t),
    condExp_smul c₃ (fun ω ↦ ‖v_next ω‖ ^ 2) (ℱ t)] with ω hm h1 h2 h3 hs1 hs3
  simp only [rhs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm h1 h2 h3 hs1 hs3
  rw [h1, h2, h3, hcond_F, hcond_g, hs1, hs3] at hm; exact hm

/-- **Expectation form of Lemma 2:** unconditional expectation descent inequality ready to chain
with `Preliminaries.integral_sema_step_le`. -/
theorem integral_smooth_hadamard_descent_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {L_F c_l c_u η : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη : 0 ≤ η)
    (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) {x x_next v_next teta : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_L2 : MemLp x 2 P) (hv_L2 : MemLp v_next 2 P) (hteta_meas : AEStronglyMeasurable teta P)
    (hteta : ∀ᵐ ω ∂P, ∀ i, η * c_l ≤ teta ω i ∧ teta ω i ≤ η * c_u)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - hadamard (teta ω) (v_next ω)) :
    ∫ ω, F (x_next ω) ∂P ≤
      ∫ ω, F (x ω) ∂P + (η * c_u / 2) * ∫ ω, ‖gradF (x ω) - v_next ω‖ ^ 2 ∂P -
        (η * c_l / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P -
        (η * c_l / 4) * ∫ ω, ‖v_next ω‖ ^ 2 ∂P := by
  obtain ⟨hFx_int, hFx_next_int, hg_sq_int, herr_sq_int, hv_sq_int⟩ :=
    hadamard_descent_integrables hF hc_l hη hx_L2 hv_L2 hteta_meas hteta hx_next
  let c₁ : ℝ := η * c_u / 2
  let c₂ : ℝ := η * c_l / 2
  let c₃ : ℝ := η * c_l / 4
  let rhs : Ω → ℝ := fun ω ↦
    F (x ω) + c₁ * ‖gradF (x ω) - v_next ω‖ ^ 2 - c₂ * ‖gradF (x ω)‖ ^ 2 - c₃ * ‖v_next ω‖ ^ 2
  have hrhs_int : Integrable rhs P :=
    ((hFx_int.add (herr_sq_int.const_mul c₁)).sub (hg_sq_int.const_mul c₂)).sub
      (hv_sq_int.const_mul c₃)
  have hae_le : (fun ω ↦ F (x_next ω)) ≤ᵐ[P] rhs := by
    filter_upwards [hteta, hx_next] with ω hω hxn
    rw [hxn]; exact smooth_hadamard_descent_le hF hc_l hcu hη hω hηL
  have hint := integral_mono_ae hFx_next_int hrhs_int hae_le
  refine hint.trans_eq ?_
  rw [integral_sub
        (f := fun ω ↦ F (x ω) + c₁ * ‖gradF (x ω) - v_next ω‖ ^ 2 - c₂ * ‖gradF (x ω)‖ ^ 2)
        (g := fun ω ↦ c₃ * ‖v_next ω‖ ^ 2)
        ((hFx_int.add (herr_sq_int.const_mul c₁)).sub (hg_sq_int.const_mul c₂))
        (hv_sq_int.const_mul c₃),
    integral_sub (f := fun ω ↦ F (x ω) + c₁ * ‖gradF (x ω) - v_next ω‖ ^ 2)
        (g := fun ω ↦ c₂ * ‖gradF (x ω)‖ ^ 2)
        (hFx_int.add (herr_sq_int.const_mul c₁)) (hg_sq_int.const_mul c₂),
    integral_add (f := fun ω ↦ F (x ω)) (g := fun ω ↦ c₁ * ‖gradF (x ω) - v_next ω‖ ^ 2)
        hFx_int (herr_sq_int.const_mul c₁),
    integral_const_mul, integral_const_mul, integral_const_mul]

/-- Unconditional expectation descent inequality specialized to
`x_next =ᵐ[P] fun ω ↦ x ω - η • hadamard (s ω) (v_next ω)` with `c_l ≤ s ω i ≤ c_u`. -/
theorem integral_smooth_adaptive_descent_le {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {L_F c_l c_u η : ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hc_l : 0 < c_l) (hcu : c_l ≤ c_u) (hη : 0 ≤ η)
    (hηL : η * L_F ≤ c_l / (2 * c_u ^ 2)) {x x_next v_next s : Ω → EuclideanSpace ℝ (Fin d)}
    (hx_L2 : MemLp x 2 P) (hv_L2 : MemLp v_next 2 P) (hs_meas : AEStronglyMeasurable s P)
    (hs : ∀ᵐ ω ∂P, ∀ i, c_l ≤ s ω i ∧ s ω i ≤ c_u)
    (hx_next : x_next =ᵐ[P] fun ω ↦ x ω - η • hadamard (s ω) (v_next ω)) :
    ∫ ω, F (x_next ω) ∂P ≤
      ∫ ω, F (x ω) ∂P + (η * c_u / 2) * ∫ ω, ‖gradF (x ω) - v_next ω‖ ^ 2 ∂P -
        (η * c_l / 2) * ∫ ω, ‖gradF (x ω)‖ ^ 2 ∂P -
        (η * c_l / 4) * ∫ ω, ‖v_next ω‖ ^ 2 ∂P := by
  refine integral_smooth_hadamard_descent_le hF hc_l hcu hη hηL hx_L2 hv_L2
    (hs_meas.const_smul η) ?_ ?_
  · filter_upwards [hs] with ω hω i
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hω i).1 hη, mul_le_mul_of_nonneg_left (hω i).2 hη⟩
  · filter_upwards [hx_next] with ω hω
    simp only [Pi.smul_apply, hω, hadamard_smul_left]

end SmoothHadamardDescent

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma norm_sq_fin2 (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- **Non-vacuity and separation witness for the coordinate-sampling oracle:** on
`EuclideanSpace ℝ (Fin 2)` with `F x = ‖x‖ ^ 2 / 2` (`1`-Lipschitz gradient `id`),
`coordSampleEstimator` satisfies `IsAffineVarOracle` with `σ = 1, c = 1` under
`uniformFinMeasure 2`, yet violates any gradient-independent variance bound `σ₀ ^ 2`. -/
theorem exists_coordSampleOracle_witness :
    TauCeti.HasLipschitzGrad 1 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id ∧
      IsAffineVarOracle (ProbabilityTheory.uniformFinMeasure 2 (by omega)) id
        (fun x j ↦ coordSampleEstimator x j) 1 1 ∧
      ¬ ∃ σ₀ : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
        ∫ j, ‖coordSampleEstimator x j - x‖ ^ 2 ∂
          (ProbabilityTheory.uniformFinMeasure 2 (by omega)) ≤ σ₀ ^ 2 := by
  refine ⟨TauCeti.hasLipschitzGrad_half_norm_sq, ?_, not_bounded_var_coordSampleEstimator le_rfl⟩
  have hor := isAffineVarOracle_coordSampleEstimator
    (gradF := (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))) one_pos
  rw [show max (1 : ℝ) ((((2 : ℕ) : ℝ) - 1) / (1 : ℝ) ^ 2) = 1 by norm_num] at hor
  exact hor

/-- **Joint non-vacuity witness for Table 2 adaptive scaling rules:** on `EuclideanSpace ℝ (Fin 2)`
with unit-norm gradient stream `O t = !₂[3 / 5, 4 / 5]` (`G = 1`, `G₀ = 1`, `β = 1 / 2`), all six
Table 2 rules satisfy `IsAdaptiveScalingBound` with the stated `(c_l, c_u)` constants. -/
theorem exists_table2_scaling_witnesses :
    let O : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[3 / 5, 4 / 5]
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    IsAdaptiveScalingBound (shbScaling (d := 2)) 1 1 ∧
      IsAdaptiveScalingBound (adamScaling 1 u₀ β O) (1 + 1)⁻¹ 1⁻¹ ∧
      IsAdaptiveScalingBound (amsgradScaling 1 u₀ u₀ β O) (1 + 1)⁻¹ 1⁻¹ ∧
      IsAdaptiveScalingBound (adafomScaling 1 O) (1 + 1)⁻¹ 1⁻¹ ∧
      IsAdaptiveScalingBound (adamPlusScaling 1 u₀ β O) (Real.sqrt 1 + 1)⁻¹ 1⁻¹ ∧
      IsAdaptiveScalingBound (adaBoundScaling (1 / 2) 1 u₀ β O) (1 / 2) 1 := by
  intro O β u₀
  have hβ : ∀ t, 0 ≤ β t ∧ β t ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  have hO_coord : ∀ t i, |O t i| ≤ 1 := fun _ i ↦ by fin_cases i <;> simp [O] <;> norm_num
  have hu₀ : ∀ i, 0 ≤ u₀ i ∧ u₀ i ≤ (1 : ℝ) ^ 2 := fun i ↦ by simp [u₀]
  have hO_norm : ∀ t, ‖O t‖ ≤ 1 := fun _ ↦ by
    have hsq : ‖O 0‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [O]; norm_num
    nlinarith [norm_nonneg (O 0)]
  refine ⟨isAdaptiveScalingBound_shbScaling,
    isAdaptiveScalingBound_adamScaling one_pos zero_le_one hβ hu₀ hO_coord,
    isAdaptiveScalingBound_amsgradScaling one_pos zero_le_one hβ hu₀ hu₀ hO_coord,
    isAdaptiveScalingBound_adafomScaling one_pos zero_le_one hO_coord,
    isAdaptiveScalingBound_adamPlusScaling one_pos hβ (by simp [u₀]) hO_norm,
    isAdaptiveScalingBound_adaBoundScaling (by norm_num) (by norm_num) u₀ β O⟩

/-- **Positive non-vacuity witness for Lemma 2:** on `EuclideanSpace ℝ (Fin 2)` with
`F x = ‖x‖ ^ 2 / 2` (`L_F = 1`), `c_l = 1 / 2`, `c_u = 1`, `η = 1 / 4`, distinct step sizes
`teta = !₂[1 / 8, 1 / 4]`, `x = !₂[2, 0]`, and `v_next = !₂[1, 1]`, all hypotheses of
`smooth_hadamard_descent_le` hold with strict objective decrease. -/
theorem exists_smooth_hadamard_descent_witness :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let v_next : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let teta : EuclideanSpace ℝ (Fin 2) := !₂[1 / 8, 1 / 4]
    F (x - hadamard teta v_next) < F x ∧
      F (x - hadamard teta v_next) ≤
        F x + ((1 / 4 : ℝ) * 1 / 2) * ‖x - v_next‖ ^ 2 -
          ((1 / 4 : ℝ) * (1 / 2) / 2) * ‖x‖ ^ 2 -
          ((1 / 4 : ℝ) * (1 / 2) / 4) * ‖v_next‖ ^ 2 := by
  intro F x v_next teta
  have hteta : ∀ i : Fin 2, (1 / 4 : ℝ) * (1 / 2) ≤ teta i ∧ teta i ≤ (1 / 4 : ℝ) * 1 :=
    fun i ↦ by fin_cases i <;> simp [teta] <;> norm_num
  have hdesc := smooth_hadamard_descent_le
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)))
    (c_l := 1 / 2) (c_u := 1) (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num)
    hteta (by norm_num) (x := x) (v_next := v_next)
  have h1 : ‖x - hadamard teta v_next‖ ^ 2 = 229 / 64 := by
    rw [norm_sq_fin2]; simp [x, teta, v_next]; norm_num
  have h2 : ‖x‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [x]; norm_num
  exact ⟨by dsimp only [F]; linarith, hdesc⟩

/-- **Sharpness witness for `0 ≤ η` in Lemma 2:** dropping `0 ≤ η` (taking `η = -1`,
`c_l = c_u = 1`, `L_F = 1 / 2`) satisfies `η * L_F ≤ c_l / (2 * c_u ^ 2)` and
`η * c_l ≤ teta i ≤ η * c_u`, yet violates `smooth_hadamard_descent_le`. -/
theorem exists_neg_step_violating_hadamard_descent :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 4
    let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (1 / 2 : ℝ) • z
    let x : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let v_next : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let teta : EuclideanSpace ℝ (Fin 2) := !₂[-1, -1]
    (∀ i, (-1 : ℝ) * 1 ≤ teta i ∧ teta i ≤ (-1 : ℝ) * 1) ∧
      (-1 : ℝ) * (1 / 2 : ℝ) ≤ (1 : ℝ) / (2 * (1 : ℝ) ^ 2) ∧
      ¬ (F (x - hadamard teta v_next) ≤
        F x + ((-1 : ℝ) * 1 / 2) * ‖gradF x - v_next‖ ^ 2 -
          ((-1 : ℝ) * 1 / 2) * ‖gradF x‖ ^ 2 -
          ((-1 : ℝ) * 1 / 4) * ‖v_next‖ ^ 2) := by
  intro F gradF x v_next teta
  refine ⟨fun i ↦ by fin_cases i <;> simp [teta], by norm_num, fun hle ↦ ?_⟩
  have h1 : ‖x - hadamard teta v_next‖ ^ 2 = 9 := by
    rw [norm_sq_fin2]; simp [x, teta, v_next]; norm_num
  have h2 : ‖x‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [x]; norm_num
  have h3 : ‖gradF x - v_next‖ ^ 2 = 0 := by rw [norm_sq_fin2]; simp [gradF, x, v_next]
  have h4 : ‖gradF x‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [gradF, x]
  have h5 : ‖v_next‖ ^ 2 = 1 := by rw [norm_sq_fin2]; simp [v_next]
  dsimp only [F] at hle; linarith

/-- **Sharpness witness for `η * L_F ≤ c_l / (2 * c_u ^ 2)` in Lemma 2:** taking `L_F = 1`,
`c_l = 1 / 2`, `c_u = 1`, `η = 1` (violating `1 ≤ 1 / 4`) invalidates `smooth_hadamard_descent_le`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_large_step_violating_hadamard_descent :
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let v_next : EuclideanSpace ℝ (Fin 2) := !₂[2, 0]
    let teta : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    (∀ i, (1 : ℝ) * (1 / 2) ≤ teta i ∧ teta i ≤ (1 : ℝ) * 1) ∧
      ¬ (F (x - hadamard teta v_next) ≤
        F x + ((1 : ℝ) * 1 / 2) * ‖x - v_next‖ ^ 2 -
          ((1 : ℝ) * (1 / 2) / 2) * ‖x‖ ^ 2 -
          ((1 : ℝ) * (1 / 2) / 4) * ‖v_next‖ ^ 2) := by
  intro F x v_next teta
  refine ⟨fun i ↦ by fin_cases i <;> simp [teta] <;> norm_num, fun hle ↦ ?_⟩
  have h1 : ‖x - hadamard teta v_next‖ ^ 2 = 4 := by
    rw [norm_sq_fin2]; simp [x, teta, v_next]; norm_num
  have h2 : ‖x‖ ^ 2 = 0 := by rw [norm_sq_fin2]; simp [x]
  have h3 : ‖x - v_next‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [x, v_next]; norm_num
  have h4 : ‖v_next‖ ^ 2 = 4 := by rw [norm_sq_fin2]; simp [v_next]; norm_num
  dsimp only [F] at hle; linarith

end Witnesses

end Papers.arxiv_2104_14840

end
