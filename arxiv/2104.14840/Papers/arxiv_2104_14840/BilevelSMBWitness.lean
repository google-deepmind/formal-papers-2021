module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2104_14840.BilevelSMB

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Appendix H (SMB) Errata Counterexamples and Concrete 2D Witness

Provides four compiling counterexamples for Appendix H of Guo–Xu–Yin–Jin–Yang
(`arXiv:2104.14840v7`: Algorithm 4 / Lemma 13 sign & step size, Lemma 15 missing `C_{fy}^2`,
and Theorem 5 missing `E[δ_{y,0}]`) together with a concrete 2D intended-domain witness
satisfying every hypothesis of `smb_convergence` (Theorem 5).
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Papers.arxiv_2104_14840

local notation "Eu[" n "]" => EuclideanSpace ℝ (Fin n)

/-! ### Appendix H Errata Counterexamples and Concrete 2D Witness -/

section CounterexampleAndWitness

private lemma stronglyMeasurable_of_finite {Ω β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [TopologicalSpace β] (f : Ω → β) : StronglyMeasurable f :=
  (SimpleFunc.mk f (fun _ ↦ MeasurableSet.of_discrete) (Set.toFinite _)).stronglyMeasurable

private lemma memLp_of_finite {Ω β : Type*} [Finite Ω] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [NormedAddCommGroup β] {P : Measure Ω} [IsFiniteMeasure P]
    (f : Ω → β) : MemLp f 2 P := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun ω ↦ ‖f ω‖).bddAbove
  exact (memLp_const C).mono' (stronglyMeasurable_of_finite f).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ hC ⟨ω, rfl⟩)

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrongConvexOn Set.univ 1 (fun y : E ↦ ‖y‖ ^ 2 / 2) :=
  ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ by
    have h1 : ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
        real_inner_smul_left, real_inner_smul_right]; ring
    have h3 : a * ‖u‖ ^ 2 + b * ‖v‖ ^ 2 - ‖a • u + b • v‖ ^ 2 = a * b * ‖u - v‖ ^ 2 := by
      rw [h1, norm_sub_sq_real u v, show a = 1 - b by linarith]; ring
    simp only [smul_eq_mul]; linarith only [h3]⟩

private lemma sbo_1d_quad_props {a lam : ℝ} (hlam : 0 < lam) (hla : lam ≤ a) :
    let g : Eu[1] → Eu[1] → ℝ := fun _ y ↦ (a / 2) * ‖y‖ ^ 2
    let gy : Eu[1] → Eu[1] → Eu[1] := fun _ y ↦ a • y
    (∀ x, StrongConvexOn Set.univ lam (g x)) ∧ (∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ a * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ a * ‖y₁ - y₂‖) ∧ (∀ x, bilevelArgmin g Set.univ x = 0) := by
  intro g gy; have ha : 0 < a := hlam.trans_le hla
  have hconv : ∀ x, StrongConvexOn Set.univ lam (g x) := fun _ ↦ ⟨convex_univ,
    fun u _ v _ s t hs ht hst ↦ by
      have hm := mul_le_mul_of_nonneg_left ((strongConvexOn_half_norm_sq (E := Eu[1])).2
        (mem_univ u) (mem_univ v) hs ht hst) ha.le
      simp only [smul_eq_mul] at hm ⊢; dsimp only [g]
      nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg ‖u - v‖)]⟩
  have hdy : ∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y := fun _ y ↦
    (((TauCeti.hasLipschitzGrad_half_norm_sq (E := Eu[1])).2.1 y).const_mul a
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp only [g]; ring)).congr_fderiv
        (by ext z; simp [gy])
  exact ⟨hconv, hdy, fun _ _ _ ↦ by simp only [gy, sub_self, norm_zero]; positivity,
    fun _ y₁ y₂ ↦ by simp only [gy, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le, le_rfl],
    fun x ↦ (smul_eq_zero.mp (grad_bilevelArgmin_eq_zero hlam hconv hdy x)).resolve_left ha.ne'⟩

private lemma sbo_shifted_props {n : ℕ} :
    let g : Eu[n] → Eu[n] → ℝ := fun x y ↦ ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ
    let gy : Eu[n] → Eu[n] → Eu[n] := fun x y ↦ x + y
    (∀ x, StrongConvexOn Set.univ 1 (g x)) ∧ (∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x, bilevelArgmin g Set.univ x = -x) := by
  intro g gy
  have hconv : ∀ x, StrongConvexOn Set.univ 1 (g x) := fun x ↦ ⟨convex_univ,
    fun u _ v _ s t hs ht hst ↦ by
      have h1 := (strongConvexOn_half_norm_sq (E := Eu[n])).2 (mem_univ u) (mem_univ v) hs ht hst
      simp only [smul_eq_mul] at h1 ⊢
      have hlin : ⟪x, s • u + t • v⟫_ℝ = s * ⟪x, u⟫_ℝ + t * ⟪x, v⟫_ℝ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      dsimp only [g]; linarith only [h1, hlin]⟩
  have hdy : ∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y := fun x y ↦
    (((TauCeti.hasLipschitzGrad_half_norm_sq (E := Eu[n])).2.1 y).add
      (innerSL ℝ x).hasFDerivAt).congr_fderiv (by
        ext z; simp only [gy, add_apply, innerSL_apply_apply, inner_add_left, id_eq]; ring)
  exact ⟨hconv, hdy, fun x ↦ eq_neg_of_add_eq_zero_right
    (by simpa only [gy, add_comm] using grad_bilevelArgmin_eq_zero zero_lt_one hconv hdy x)⟩

/-- **Counterexample to the `+` sign in Algorithm 4 (`alg:smb` L1617) and Lemma 13
(`lem:sbo_y_recursion` L1695)**: on `Eu[1]` with `g x y = ‖y‖ ^ 2 / 2`, `lam = L_gy = η_y = 1`,
`σ = 0`, the `+ η_y • O_gy` update yields `4 > 1 / 2`. -/
theorem exists_sbo_y_sign_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ inferInstance := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let g : Eu[1] → Eu[1] → ℝ := fun _ y ↦ (1 / 2) * ‖y‖ ^ 2
    let gy : Eu[1] → Eu[1] → Eu[1] := fun _ y ↦ (1 : ℝ) • y
    let x_curr : Unit → Eu[1] := fun _ ↦ 0; let y_curr : Unit → Eu[1] := fun _ ↦ WithLp.toLp 2 ![1]
    let y_next : Unit → Eu[1] :=
      fun ω ↦ Optimization.metricProj Set.univ (y_curr ω + (1 : ℝ) • y_curr ω)
    (∀ x, StrongConvexOn Set.univ 1 (g x)) ∧ (∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
      (P[y_curr | ℱ 0] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω)) ∧
      (∫ ω, ‖y_curr ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ (0 : ℝ) ^ 2) ∧
      (1 - (1 : ℝ) * 1 / 2) * ∫ ω, ‖y_curr ω - bilevelArgmin g Set.univ (x_curr ω)‖ ^ 2 ∂P +
          2 * (1 : ℝ) ^ 2 * 0 ^ 2 + (4 * ((1 : ℝ) / 1) ^ 2 / (1 * 1)) *
            ∫ ω, ‖x_curr ω - x_curr ω‖ ^ 2 ∂P <
        ∫ ω, ‖y_next ω - bilevelArgmin g Set.univ (x_curr ω)‖ ^ 2 ∂P := by
  intro P ℱ g gy x_curr y_curr y_next
  obtain ⟨hc, hd, hlx, hly, harg⟩ := sbo_1d_quad_props (a := 1) (lam := 1) zero_lt_one le_rfl
  refine ⟨hc, hd, hlx, hly,
    by rw [condExp_const le_rfl]; exact Eventually.of_forall fun _ ↦ by simp [gy, y_curr],
    by simp [gy], ?_⟩
  have harg' : ∀ x, bilevelArgmin g Set.univ x = 0 := harg
  simp only [harg', sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, integral_const,
    probReal_univ, one_smul, y_next, Optimization.metricProj_eq_self (Set.mem_univ _),
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.add_apply, y_curr]
  norm_num

/-- **Counterexample to `η_y ≤ lam` in Lemma 13 (`lem:sbo_y_recursion` L1695)**: on `Eu[1]` with
`g x y = 2 * ‖y‖ ^ 2`, `lam = 1`, `L_gy = 4`, `σ = 0`, `η_y = 1 ≤ lam` yields `9 > 1 / 2`. -/
theorem exists_sbo_y_stepsize_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ inferInstance := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let g : Eu[1] → Eu[1] → ℝ := fun _ y ↦ (4 / 2) * ‖y‖ ^ 2
    let gy : Eu[1] → Eu[1] → Eu[1] := fun _ y ↦ (4 : ℝ) • y
    let x_curr : Unit → Eu[1] := fun _ ↦ 0; let y_curr : Unit → Eu[1] := fun _ ↦ WithLp.toLp 2 ![1]
    let O_gy : Unit → Eu[1] := fun ω ↦ gy (x_curr ω) (y_curr ω)
    let y_next : Unit → Eu[1] :=
      fun ω ↦ Optimization.metricProj Set.univ (y_curr ω - (1 : ℝ) • O_gy ω)
    (∀ x, StrongConvexOn Set.univ 1 (g x)) ∧ (∀ x y, HasFDerivAt (g x) (innerSL ℝ (gy x y)) y) ∧
      (∀ x₁ x₂ y, ‖gy x₁ y - gy x₂ y‖ ≤ 4 * ‖x₁ - x₂‖) ∧
      (∀ x y₁ y₂, ‖gy x y₁ - gy x y₂‖ ≤ 4 * ‖y₁ - y₂‖) ∧ ((1 : ℝ) ≤ 1) ∧
      (P[O_gy | ℱ 0] =ᵐ[P] fun ω ↦ gy (x_curr ω) (y_curr ω)) ∧
      (∫ ω, ‖O_gy ω - gy (x_curr ω) (y_curr ω)‖ ^ 2 ∂P ≤ (0 : ℝ) ^ 2) ∧
      (1 - (1 : ℝ) * 1 / 2) * ∫ ω, ‖y_curr ω - bilevelArgmin g Set.univ (x_curr ω)‖ ^ 2 ∂P +
          2 * (1 : ℝ) ^ 2 * 0 ^ 2 + (4 * ((4 : ℝ) / 1) ^ 2 / (1 * 1)) *
            ∫ ω, ‖x_curr ω - x_curr ω‖ ^ 2 ∂P <
        ∫ ω, ‖y_next ω - bilevelArgmin g Set.univ (x_curr ω)‖ ^ 2 ∂P := by
  intro P ℱ g gy x_curr y_curr O_gy y_next
  obtain ⟨hc, hd, hlx, hly, harg⟩ := sbo_1d_quad_props (a := 4) (lam := 1) zero_lt_one (by norm_num)
  refine ⟨hc, hd, hlx, hly, le_rfl, by dsimp only [O_gy, gy, y_curr]; rw [condExp_const le_rfl],
    by simp [O_gy], ?_⟩
  have harg' : ∀ x, bilevelArgmin g Set.univ x = 0 := harg
  simp only [harg', sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, integral_const,
    probReal_univ, one_smul, y_next, Optimization.metricProj_eq_self (Set.mem_univ _), O_gy, gy,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, y_curr]
  norm_num

/-- **Counterexample to omitting `C_{fy} ^ 2` in Lemma 15 (`lem:sbo_var_1` L1739)**: on the 2D
quadratic `f x y = ⟪100 • e₁, y⟫_ℝ`, `g x y = ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ` with `C_fy = 100`,
`C_gxy = lam = 1`, `C_gyy = 2`, `k = 1`, `σ = 0`, `γ = 1 / 1000`, `z_curr = -75 • e₁`, the
un-repaired RHS omitting `C_fy ^ 2` equals `624.7495 < 626.250625`. -/
theorem exists_sbo_var_missing_Cfy_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ inferInstance := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let e₁ : Eu[2] := WithLp.toLp 2 ![1, 0]
    let g : Eu[2] → Eu[2] → ℝ := fun x y ↦ ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ
    let gx_f : Eu[2] → Eu[2] → Eu[2] := fun _ _ ↦ 0
    let gy_f : Eu[2] → Eu[2] → Eu[2] := fun _ _ ↦ (100 : ℝ) • e₁
    let Gxy : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2]) := fun _ _ ↦ 1
    let Gyy : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2]) := fun _ _ ↦ 1
    let gradF : Eu[2] → Eu[2] := fun _ ↦ (-100 : ℝ) • e₁; let x : Unit → Eu[2] := fun _ ↦ 0
    let z_curr : Unit → Eu[2] := fun _ ↦ (-75 : ℝ) • e₁
    let G_est : Unit → Eu[2] := fun _ ↦ smbHypergradEst 2 1 0 0 ((100 : ℝ) • e₁) 1 (fun _ ↦ 1)
    let z_next : Unit → Eu[2] := fun ω ↦ (1 - (1 / 1000 : ℝ)) • z_curr ω + (1 / 1000 : ℝ) • G_est ω
    (∀ x' y', IsLoewnerBounds (Gyy x' y') 1 2) ∧ (∀ x' y', ‖gy_f x' y'‖ ≤ 100) ∧
      (∀ x' y', ‖Gxy x' y'‖ ≤ 1) ∧
      (∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy (bilevelArgmin g Set.univ) x') ∧
      (P[G_est | ℱ 0] =ᵐ[P] fun ω ↦ bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum 2 1 (Gyy x' y')) (x ω) (x ω)) ∧
      (∫ ω, ‖G_est ω - bilevelApproxGrad gx_f gy_f Gxy
        (fun x' y' ↦ neumannPartialSum 2 1 (Gyy x' y')) (x ω) (x ω)‖ ^ 2 ∂P ≤ smbC1 0 100 1 2 1) ∧
      (1 - (1 / 1000 : ℝ) / 2) * ∫ ω, ‖z_curr ω - gradF (x ω)‖ ^ 2 ∂P +
          8 * (1 / 1000 : ℝ) * (1 : ℝ) ^ 2 / 1 ^ 2 * (1 - 1 / 2) ^ (2 * 1) +
          8 * (1 / 1000 : ℝ) * bilevelC0 0 0 0 0 100 1 1 *
            ∫ ω, ‖x ω - bilevelArgmin g Set.univ (x ω)‖ ^ 2 ∂P +
          (1 / 1000 : ℝ) ^ 2 * smbC1 0 100 1 2 1 +
          (2 / (1 / 1000 : ℝ)) * bilevelLF 0 0 0 0 100 1 1 1 ^ 2 *
            ∫ ω, ‖x ω - x ω‖ ^ 2 ∂P <
        ∫ ω, ‖z_next ω - gradF (x ω)‖ ^ 2 ∂P := by
  intro P ℱ e₁ g gx_f gy_f Gxy Gyy gradF x z_curr G_est z_next
  obtain ⟨_, _, harg⟩ := sbo_shifted_props (n := 2)
  have he₁ : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hGeq : ∀ ω, G_est ω = bilevelApproxGrad gx_f gy_f Gxy
      (fun x' y' ↦ neumannPartialSum 2 1 (Gyy x' y')) (x ω) (x ω) := fun _ ↦ by
    simp [G_est, smbHypergradEst_def, bilevelApproxGrad_def, neumannInvEst_zero,
      neumannPartialSum_def, Gxy, Gyy, gx_f, gy_f]
  refine ⟨fun _ _ ↦ ⟨IsSelfAdjoint.one _, fun v ↦ by
      simp only [Gyy, one_apply_eq_self, real_inner_self_eq_norm_sq, one_mul, le_rfl, true_and]
      nlinarith [sq_nonneg ‖v‖]⟩,
    fun _ _ ↦ by simp [gy_f, norm_smul, he₁], fun _ _ ↦ ContinuousLinearMap.norm_id_le,
    fun _ ↦ by simp [gradF, bilevelHypergrad_def, bilevelApproxGrad_def, gx_f, gy_f, Gxy, Gyy],
    by rw [condExp_const le_rfl]; exact Eventually.of_forall hGeq,
    by simp only [hGeq, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero, smbC1_nonneg], ?_⟩
  have hval : G_est () = (-50 : ℝ) • e₁ := by
    ext i; fin_cases i <;> simp [G_est, smbHypergradEst_def, neumannInvEst_zero, e₁]; norm_num
  have hzc : z_curr () - gradF (x ()) = (25 : ℝ) • e₁ := by dsimp only [z_curr, gradF]; module
  have hzn : z_next () - gradF (x ()) = (25025 / 1000 : ℝ) • e₁ := by
    dsimp only [z_next, z_curr, gradF]; rw [hval]; module
  simp only [g, harg, x, neg_zero, sub_self, norm_zero, zero_pow two_ne_zero, integral_const,
    probReal_univ, one_smul, smbC1_def, bilevelC0_def, hzc, hzn, norm_smul, he₁, mul_one,
    Real.norm_eq_abs]
  norm_num

private def smbRamp (u : ℝ) : ℝ :=
  (max 0 u) ^ 2 / 2 - (max 0 (u - 1)) ^ 2 + (max 0 (u - 2)) ^ 2 / 2
private def smbRampDeriv (u : ℝ) : ℝ := max 0 u - 2 * max 0 (u - 1) + max 0 (u - 2)

private lemma hasDerivAt_half_max_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (max 0 s) ^ 2 / 2) (max 0 t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · exact ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ((gt_mem_nhds hlt).mono fun s hs ↦ by
      simp [max_eq_left hs.le])).congr_deriv (by rw [max_eq_left hlt.le])
  · rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < 2 * c by linarith)] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [max_self, sub_zero, zero_pow two_ne_zero, zero_div, smul_zero, Real.norm_eq_abs,
      abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hms : |max 0 s| ≤ |s| := by rcases le_total 0 s with h | h <;> simp [h, abs_of_nonneg]
    nlinarith [pow_le_pow_left₀ (abs_nonneg _) hms 2, abs_nonneg s]
  · exact (((((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2).congr_deriv
      (by simp only [id]; ring)).congr_of_eventuallyEq ((lt_mem_nhds hgt).mono fun s hs ↦ by
        simp [max_eq_right hs.le, pow_two])).congr_deriv (by rw [max_eq_right hgt.le])

private lemma hasDerivAt_smbRamp (u : ℝ) : HasDerivAt smbRamp (smbRampDeriv u) u :=
  (((hasDerivAt_half_max_sq u).sub (((hasDerivAt_half_max_sq (u - 1)).comp u
    ((hasDerivAt_id u).sub_const 1)).const_mul 2)).add ((hasDerivAt_half_max_sq (u - 2)).comp u
      ((hasDerivAt_id u).sub_const 2))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
        simp only [smbRamp, Function.comp_def, id, Pi.add_apply, Pi.sub_apply]; ring)
    |>.congr_deriv (by dsimp only [smbRampDeriv]; ring)

private lemma smbRamp_props (u : ℝ) :
    (0 ≤ smbRamp u ∧ smbRamp u ≤ 1) ∧ (0 ≤ smbRampDeriv u ∧ smbRampDeriv u ≤ 1) ∧
      (u ≤ 0 → smbRamp u = 0 ∧ smbRampDeriv u = 0) ∧
      (2 ≤ u → smbRamp u = 1 ∧ smbRampDeriv u = 0) ∧ smbRampDeriv u = max 0 (1 - |u - 1|) := by
  dsimp only [smbRamp, smbRampDeriv]; rcases le_total u 0 with h0 | h0
  · rw [max_eq_left h0, max_eq_left (by linarith), max_eq_left (by linarith),
      abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    exact ⟨by norm_num, by norm_num, fun _ ↦ by norm_num, fun _ ↦ by linarith, by ring⟩
  · rcases le_total u 1 with h1 | h1
    · rw [max_eq_right h0, max_eq_left (by linarith), max_eq_left (by linarith),
        abs_of_nonpos (by linarith), max_eq_right (by linarith)]
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩,
        fun _ ↦ by rw [show u = 0 by linarith]; norm_num, fun _ ↦ by linarith, by ring⟩
    · rcases le_total u 2 with h2 | h2
      · rw [max_eq_right h0, max_eq_right (by linarith), max_eq_left (by linarith),
          abs_of_nonneg (by linarith), max_eq_right (by linarith)]
        exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by linarith, by linarith⟩,
          fun _ ↦ by linarith, fun _ ↦ by rw [show u = 2 by linarith]; norm_num, by ring⟩
      · rw [max_eq_right h0, max_eq_right (by linarith), max_eq_right (by linarith),
          abs_of_nonneg (by linarith), max_eq_left (by linarith)]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          fun _ ↦ by linarith, fun _ ↦ ⟨by ring, by ring⟩, by ring⟩

private lemma smbRamp_lip (u v : ℝ) :
    |smbRamp u - smbRamp v| ≤ |u - v| ∧ |smbRampDeriv u - smbRampDeriv v| ≤ |u - v| :=
  ⟨by have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun w _ ↦ (hasDerivAt_smbRamp w).hasDerivWithinAt) (fun w _ ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (smbRamp_props w).2.1.1]
          exact (smbRamp_props w).2.1.2)
        convex_univ (mem_univ v) (mem_univ u)
      simpa only [Real.norm_eq_abs, one_mul] using h,
   by rw [(smbRamp_props u).2.2.2.2, (smbRamp_props v).2.2.2.2, max_comm 0, max_comm 0]
      exact (abs_max_sub_max_le_abs _ _ _).trans <| by
        rw [show (1 - |u - 1|) - (1 - |v - 1|) = |v - 1| - |u - 1| by ring]
        exact (abs_abs_sub_abs_le_abs_sub (v - 1) (u - 1)).trans_eq (by
          rw [show (v - 1) - (u - 1) = -(u - v) by ring, abs_neg])⟩

/-- **Counterexample to omitting `E[δ_{y,0}]` from the third `T` branch of Theorem 5 (`thm:5`
L1656)**: on `Eu[1]` with `f x y = ‖x‖ ^ 2 / 2 - 16 * smbRamp (x 0 / 4) * smbRamp (y 0 / 128)`,
`g x y = ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ`, `ε = σ = 1`, `T = 320000000`, `x₀ = !₂[4]`, `z₀ = 0`, and
`y₀ = !₂[260 / (1 - η_y) ^ T]`, every hypothesis of `smb_convergence` holds with the un-repaired
`T` bound `320 * C₀ / (η_y * lam * ε ^ 2) ≤ T + 1`, yet `x_t = !₂[4]` and `z_t = 0` for all
`t ≤ T`, violating both conclusions of Theorem 5 (`16 > 1` and `16 > 5`). -/
theorem exists_thm5_missing_delta_y0_counterexample :
    let P : Measure Unit := Measure.dirac ()
    let ℱ : Filtration ℕ inferInstance := ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    let η_y : ℝ := 1 / 10000; let η_x : ℝ := 1 / 2000000
    let γ : ℝ := 1 / 1000; let β : ℝ := 1 - γ
    let C₀ := bilevelC0 2 1 0 0 (1 / 8) 1 1; let L_F := bilevelLF 2 1 0 0 (1 / 8) 1 1 1
    ∃ (T : ℕ) (f g : Eu[1] → Eu[1] → ℝ) (gradF : Eu[1] → Eu[1])
      (gx_f gy_f gy : Eu[1] → Eu[1] → Eu[1]) (Gxy Gyy Gyy_inv : Eu[1] → Eu[1] → (Eu[1] →L[ℝ] Eu[1]))
      (x z O_fx y O_fy O_gy : ℕ → Unit → Eu[1])
      (O_gxy : ℕ → Unit → (Eu[1] →L[ℝ] Eu[1])) (O_gyy : ℕ → ℕ → Unit → (Eu[1] →L[ℝ] Eu[1])),
      (∀ x' y', HasFDerivAt (fun u ↦ f u y') (innerSL ℝ (gx_f x' y')) x') ∧
      (∀ x' y', HasFDerivAt (f x') (innerSL ℝ (gy_f x' y')) y') ∧
      (∀ x', StrongConvexOn Set.univ 1 (g x')) ∧
      (∀ x' y', HasFDerivAt (g x') (innerSL ℝ (gy x' y')) y') ∧
      (∀ x' y', IsLoewnerBounds (Gyy x' y') 1 1) ∧
      (∀ x' y', (Gyy x' y').comp (Gyy_inv x' y') = 1 ∧ (Gyy_inv x' y').comp (Gyy x' y') = 1) ∧
      (∀ x' y', ‖gy_f x' y'‖ ≤ 1 / 8 ∧ ‖Gxy x' y'‖ ≤ 1) ∧
      (∀ x₁ x₂ y', ‖gx_f x₁ y' - gx_f x₂ y'‖ ≤ 2 * ‖x₁ - x₂‖ ∧
        ‖gy_f x₁ y' - gy_f x₂ y'‖ ≤ 1 * ‖x₁ - x₂‖ ∧ ‖gy x₁ y' - gy x₂ y'‖ ≤ 1 * ‖x₁ - x₂‖) ∧
      (∀ x' y₁ y₂, ‖gx_f x' y₁ - gx_f x' y₂‖ ≤ 2 * ‖y₁ - y₂‖ ∧
        ‖gy_f x' y₁ - gy_f x' y₂‖ ≤ 1 * ‖y₁ - y₂‖ ∧ ‖gy x' y₁ - gy x' y₂‖ ≤ 1 * ‖y₁ - y₂‖) ∧
      (∀ x', gradF x' = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) x') ∧
      TauCeti.HasLipschitzGrad L_F (fun x' ↦ f x' (bilevelArgmin g Set.univ x')) gradF ∧
      (∀ x', (0 : ℝ) ≤ f x' (bilevelArgmin g Set.univ x')) ∧
      (∫ ω, f (x 0 ω) (bilevelArgmin g Set.univ (x 0 ω)) ∂P - 0 ≤ 8) ∧
      IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy 1 (fun _ ↦ 1) (fun _ _ ↦ 0)
        x O_fx y O_fy O_gy O_gxy O_gyy 1 ∧
      (∀ t ω, (x t ω, z t ω, y t ω) = smbSeq Set.univ (x 0 ω) (z 0 ω) (y 0 ω) β η_x η_y 1
        (fun _ ↦ 1) (fun _ ↦ 0) (fun n ↦ O_fx n ω) (fun n ↦ O_fy n ω) (fun n ↦ O_gy n ω)
        (fun n ↦ O_gxy n ω) (fun n i ↦ O_gyy n i ω) t) ∧
      ((1 / (2 * 1) : ℝ) * Real.log (64 * 1 ^ 2 * (1 / 8 : ℝ) ^ 2 / (1 ^ 2 * 1 ^ 2)) ≤ 1) ∧
      (γ ≤ 1 ^ 2 / (20 * smbC1 1 (1 / 8) 1 1 1) ∧ η_y ≤ 1 * 1 ^ 2 / (640 * C₀ * 1 ^ 2) ∧
        η_x ≤ η_y * 1 / (32 * Real.sqrt C₀ * 1) ∧ η_x ≤ γ / (8 * L_F) ∧ η_x ≤ 1 / (2 * L_F)) ∧
      (20 * 8 / (η_x * 1 ^ 2) ≤ (T : ℝ) + 1 ∧
        20 * (∫ ω, ‖z 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / (γ * 1 ^ 2) ≤ (T : ℝ) + 1 ∧
        320 * C₀ / (η_y * 1 * 1 ^ 2) ≤ (T : ℝ) + 1) ∧
      ((1 : ℝ) ^ 2 < ((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P) ∧
      (5 * (1 : ℝ) ^ 2 < ((T : ℝ) + 1)⁻¹ *
        ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P) := by
  intro P ℱ η_y η_x γ β C₀ L_F
  obtain ⟨T, hT_eq⟩ : ∃ T : ℕ, T = 320000000 := ⟨320000000, rfl⟩
  obtain ⟨R, hR_ge⟩ : ∃ R : ℝ, 260 / (1 - η_y) ^ T ≤ R := ⟨_, le_rfl⟩
  let e₁ : Eu[1] := WithLp.toLp 2 ![1]; let x₀ : Eu[1] := WithLp.toLp 2 ![4]
  let y₀ : Eu[1] := WithLp.toLp 2 ![R]
  let f : Eu[1] → Eu[1] → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 - 16 * smbRamp (x 0 / 4) * smbRamp (y 0 / 128)
  let g : Eu[1] → Eu[1] → ℝ := fun x y ↦ ‖y‖ ^ 2 / 2 + ⟪x, y⟫_ℝ
  let gx_f : Eu[1] → Eu[1] → Eu[1] :=
    fun x y ↦ x - (4 * smbRampDeriv (x 0 / 4) * smbRamp (y 0 / 128)) • e₁
  let gy_f : Eu[1] → Eu[1] → Eu[1] :=
    fun x y ↦ (-(1 / 8 : ℝ) * smbRamp (x 0 / 4) * smbRampDeriv (y 0 / 128)) • e₁
  let gy : Eu[1] → Eu[1] → Eu[1] := fun x y ↦ x + y
  let Gxy : Eu[1] → Eu[1] → (Eu[1] →L[ℝ] Eu[1]) := fun _ _ ↦ 1
  let Gyy : Eu[1] → Eu[1] → (Eu[1] →L[ℝ] Eu[1]) := fun _ _ ↦ 1
  let step : Eu[1] × Eu[1] × Eu[1] → Eu[1] × Eu[1] × Eu[1] := fun st ↦
    let zN := β • st.2.1 + γ • (gx_f st.1 st.2.2 - gy_f st.1 st.2.2)
    (st.1 - η_x • zN, zN, st.2.2 - η_y • gy st.1 st.2.2)
  let tr : ℕ → _ := fun t ↦ step^[t] (x₀, 0, y₀)
  let x : ℕ → Unit → _ := fun t _ ↦ (tr t).1; let z : ℕ → Unit → _ := fun t _ ↦ (tr t).2.1
  let y : ℕ → Unit → _ := fun t _ ↦ (tr t).2.2
  let O_fx : ℕ → Unit → _ := fun t ω ↦ gx_f (x t ω) (y t ω)
  let O_fy : ℕ → Unit → _ := fun t ω ↦ gy_f (x t ω) (y t ω)
  let O_gy : ℕ → Unit → _ := fun t ω ↦ gy (x t ω) (y t ω)
  obtain ⟨hg_conv, hg_dy, harg⟩ := sbo_shifted_props (n := 1)
  have hnorm1 : ∀ v : Eu[1], ‖v‖ = |v 0| := fun v ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; simp [Real.sqrt_sq_eq_abs]
  have he₁ : ‖e₁‖ = 1 := by simp [hnorm1, e₁]
  have hsc : ∀ (d_s : ℝ) (v : Eu[1]), HasFDerivAt (fun w : Eu[1] ↦ smbRamp (w 0 / d_s))
      ((smbRampDeriv (v 0 / d_s) * d_s⁻¹) • innerSL ℝ e₁) v := fun d_s v ↦ by
    have hc : HasFDerivAt (fun u : Eu[1] ↦ u 0) (innerSL ℝ e₁) v :=
      (EuclideanSpace.proj (0 : Fin 1) : Eu[1] →L[ℝ] ℝ).hasFDerivAt.congr_fderiv
        (by ext u; simp [PiLp.inner_apply, e₁])
    have hc' : HasFDerivAt (fun w : Eu[1] ↦ w 0 / d_s) (d_s⁻¹ • innerSL ℝ e₁) v :=
      (hc.const_mul d_s⁻¹).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by ring)
    exact ((hasDerivAt_smbRamp (v 0 / d_s)).comp_hasFDerivAt v hc').congr_fderiv (by rw [smul_smul])
  have hF_eq : ∀ u : Eu[1], f u (bilevelArgmin g Set.univ u) = ‖u‖ ^ 2 / 2 := fun u ↦ by
    dsimp only [g]; rw [harg]; dsimp only [f]; rcases le_total (u 0) 0 with h | h
    · rw [((smbRamp_props (u 0 / 4)).2.2.1 (by linarith)).1]; ring
    · simp only [PiLp.neg_apply]; rw [((smbRamp_props (-u 0 / 128)).2.2.1 (by linarith)).1]; ring
  have hgrad_eq : ∀ u, u = bilevelHypergrad gx_f gy_f Gxy Gyy (bilevelArgmin g Set.univ) u :=
    fun u ↦ by
      rw [bilevelHypergrad_def, bilevelApproxGrad_def]; dsimp only [g]; rw [harg]
      dsimp only [gx_f, gy_f, Gxy, Gyy]; rcases le_total (u 0) 0 with h | h
      · have hp := (smbRamp_props (u 0 / 4)).2.2.1 (by linarith); simp [hp.1, hp.2]
      · simp only [PiLp.neg_apply]
        have hp := (smbRamp_props (-u 0 / 128)).2.2.1 (by linarith); simp [hp.1, hp.2]
  have hC₀_eq : C₀ = 14 := by dsimp only [C₀]; rw [bilevelC0_def]; norm_num
  have hLF_sq : L_F ^ 2 = 28 := by dsimp only [L_F]; rw [bilevelLF_sq, bilevelC0_def]; norm_num
  have hLF_ge1 : 1 ≤ L_F := by nlinarith [bilevelLF_nonneg 2 1 0 0 (1 / 8) 1 1 1]
  have hLF_le6 : L_F ≤ 6 := by nlinarith [bilevelLF_nonneg 2 1 0 0 (1 / 8) 1 1 1]
  have hsqC₀ : Real.sqrt C₀ ≤ 4 := by
    rw [hC₀_eq]; exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1η_pos : (0 : ℝ) < 1 - η_y := by norm_num [η_y]
  have h1η_le : 1 - η_y ≤ 1 := by norm_num [η_y]
  have hzero_st : ∀ v : Eu[1], 256 ≤ v 0 → gx_f x₀ v = 0 ∧ gy_f x₀ v = 0 := fun v hv ↦ by
    have hry := (smbRamp_props (v 0 / 128)).2.2.2.1 (by linarith)
    have hrx : smbRampDeriv (x₀ 0 / 4) = 1 := by dsimp only [smbRampDeriv, x₀]; norm_num
    exact ⟨by ext i; fin_cases i; dsimp only [gx_f]; rw [hrx, hry.1]; simp [x₀, e₁],
      by dsimp only [gy_f]; rw [hry.2]; simp⟩
  have htr_inv : ∀ t ≤ T, (tr t).1 = x₀ ∧ (tr t).2.1 = 0 ∧
      (tr t).2.2 0 = (1 - η_y) ^ t * (R + 4) - 4 ∧ 256 ≤ (tr t).2.2 0 := by
    intro t ht; induction t with
    | zero =>
      have hR : 260 ≤ R := ((le_div_iff₀ (pow_pos h1η_pos T)).mpr
        (by linarith only [pow_le_one₀ h1η_pos.le h1η_le (n := T)])).trans hR_ge
      exact ⟨rfl, rfl, by simp [tr, y₀], by simp [tr, y₀]; linarith only [hR]⟩
    | succ n ih =>
      obtain ⟨hx, hz, hy, hy256⟩ := ih (Nat.le_of_succ_le ht)
      have hsp : tr (n + 1) = step (tr n) := Function.iterate_succ_apply' step n (x₀, 0, y₀)
      obtain ⟨hgx0, hgy0⟩ := hzero_st (tr n).2.2 hy256
      have hzN : β • (tr n).2.1 + γ • (gx_f (tr n).1 (tr n).2.2 - gy_f (tr n).1 (tr n).2.2) = 0 :=
        by rw [hx, hz, hgx0, hgy0]; simp
      have hR_pos : 0 < (1 - η_y) ^ T := pow_pos h1η_pos T
      have hy_val : (tr (n + 1)).2.2 0 = (1 - η_y) ^ (n + 1) * (R + 4) - 4 := by
        rw [hsp]; dsimp only [step, gy]; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
          smul_eq_mul, hx, hy, x₀, Matrix.cons_val_zero]; ring
      refine ⟨by rw [hsp]; dsimp only [step]; rw [hzN, hx]; simp,
        by rw [hsp]; dsimp only [step]; exact hzN, hy_val, ?_⟩
      have h1 : 260 ≤ (1 - η_y) ^ (n + 1) * R := by
        have hpw := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h1η_pos.le h1η_le ht)
          (div_nonneg (by norm_num : (0 : ℝ) ≤ 260) hR_pos.le)
        rw [mul_div_cancel₀ 260 hR_pos.ne'] at hpw
        exact hpw.trans (mul_le_mul_of_nonneg_left hR_ge (pow_nonneg h1η_pos.le (n + 1)))
      have h4 := mul_nonneg (pow_nonneg h1η_pos.le (n + 1)) (by norm_num : (0 : ℝ) ≤ 4)
      linarith only [hy_val, h1, h4]
  have hbd : ∀ {c d_s q M r : ℝ} {u v : Eu[1]}, 0 < c → 0 < d_s → 0 ≤ q → q ≤ 1 →
      |r| ≤ |u 0 / d_s - v 0 / d_s| → c / d_s ≤ M → ‖(c * r * q) • e₁‖ ≤ M * ‖u - v‖ :=
    fun {c d_s q M r u v} hc hd hq0 hq1 hr hM ↦ by
      rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc,
        abs_of_nonneg hq0]
      have hdu : |u 0 / d_s - v 0 / d_s| ≤ ‖u - v‖ / d_s := by
        rw [hnorm1, PiLp.sub_apply, ← sub_div, abs_div, abs_of_pos hd]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hr.trans hdu) hc.le) hq1 hq0 (by positivity)
        ).trans (by rw [show c * (‖u - v‖ / d_s) * 1 = (c / d_s) * ‖u - v‖ by ring]
                    exact mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hint : ∀ φ : Unit → ℝ, ∫ ω, φ ω ∂P = φ () := fun φ ↦ by
    rw [show φ = fun _ ↦ φ () from funext fun u ↦ congrArg φ (Subsingleton.elim u ()),
      integral_const, probReal_univ, one_smul]
  have havg : ∀ φ : ℕ → ℝ, (∀ t ∈ Finset.range (T + 1), φ t = 16) →
      ((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), φ t = 16 := fun φ hφ ↦ by
    rw [Finset.sum_congr rfl hφ, Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
      Nat.cast_one, inv_mul_cancel_left₀ (by positivity : (T : ℝ) + 1 ≠ 0)]
  refine ⟨T, f, g, id, gx_f, gy_f, gy, Gxy, Gyy, Gyy, x, z, O_fx, y, O_fy, O_gy, fun _ _ ↦ 1,
    fun _ _ _ ↦ 1, ?_, ?_, hg_conv, hg_dy,
    fun _ _ ↦ ⟨IsSelfAdjoint.one _, fun v ↦ by simp [Gyy]⟩,
    fun _ _ ↦ ⟨by ext; simp [Gyy], by ext; simp [Gyy]⟩, ?_, ?_, ?_, hgrad_eq, ?_,
    fun u ↦ by rw [hF_eq]; positivity,
    by rw [hint]; simp [hF_eq, x, tr, x₀, hnorm1]; norm_num, ?_, ?_, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro u v
    exact (((TauCeti.hasLipschitzGrad_half_norm_sq (E := Eu[1])).2.1 u).sub
      ((hsc 4 u).const_mul (16 * smbRamp (v 0 / 128))) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp only [f, Pi.sub_apply]; ring)).congr_fderiv
      (by ext w; simp [gx_f]; ring)
  · intro u v
    exact ((hasFDerivAt_const (‖u‖ ^ 2 / 2) v).sub ((hsc 128 v).const_mul (16 * smbRamp (u 0 / 4)))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp only [f, Pi.sub_apply])
      ).congr_fderiv (by ext w; simp [gy_f]; ring)
  · intro u v; refine ⟨?_, ContinuousLinearMap.norm_id_le⟩
    rw [show ‖gy_f u v‖ = (1 / 8) * (smbRamp (u 0 / 4) * smbRampDeriv (v 0 / 128)) by
      dsimp only [gy_f]; rw [norm_smul, he₁, mul_one, Real.norm_eq_abs, abs_of_nonpos
        (by nlinarith [(smbRamp_props (u 0 / 4)).1.1, (smbRamp_props (v 0 / 128)).2.1.1])]; ring]
    nlinarith [(smbRamp_props (u 0 / 4)).1.1, (smbRamp_props (u 0 / 4)).1.2,
      (smbRamp_props (v 0 / 128)).2.1.1, (smbRamp_props (v 0 / 128)).2.1.2]
  · intro x₁ x₂ v
    have hq := smbRamp_props (v 0 / 128); have hl := smbRamp_lip (x₁ 0 / 4) (x₂ 0 / 4)
    refine ⟨?_, ?_, by simp [gy]⟩
    · rw [show gx_f x₁ v - gx_f x₂ v = (x₁ - x₂) -
          (4 * (smbRampDeriv (x₁ 0 / 4) - smbRampDeriv (x₂ 0 / 4)) * smbRamp (v 0 / 128)) • e₁
        by dsimp only [gx_f]; module]
      have htr := norm_sub_le (x₁ - x₂)
        ((4 * (smbRampDeriv (x₁ 0 / 4) - smbRampDeriv (x₂ 0 / 4)) * smbRamp (v 0 / 128)) • e₁)
      linarith [htr,
        hbd (by norm_num) (by norm_num) hq.1.1 hq.1.2 hl.2 (by norm_num : (4 : ℝ) / 4 ≤ 1)]
    · rw [show gy_f x₁ v - gy_f x₂ v =
          -((1 / 8 * (smbRamp (x₁ 0 / 4) - smbRamp (x₂ 0 / 4)) * smbRampDeriv (v 0 / 128)) • e₁)
        by dsimp only [gy_f]; module, norm_neg]
      exact hbd (by norm_num) (by norm_num) hq.2.1.1 hq.2.1.2 hl.1 (by norm_num)
  · intro u y₁ y₂
    have hq := smbRamp_props (u 0 / 4); have hl := smbRamp_lip (y₁ 0 / 128) (y₂ 0 / 128)
    refine ⟨?_, ?_, by simp [gy]⟩
    · rw [show gx_f u y₁ - gx_f u y₂ =
          -((4 * (smbRamp (y₁ 0 / 128) - smbRamp (y₂ 0 / 128)) * smbRampDeriv (u 0 / 4)) • e₁)
        by dsimp only [gx_f]; module, norm_neg]
      exact hbd (by norm_num) (by norm_num) hq.2.1.1 hq.2.1.2 hl.1 (by norm_num)
    · rw [show gy_f u y₁ - gy_f u y₂ =
          -((1 / 8 * (smbRampDeriv (y₁ 0 / 128) - smbRampDeriv (y₂ 0 / 128)) * smbRamp (u 0 / 4))
            • e₁) by dsimp only [gy_f]; module, norm_neg]
      exact hbd (by norm_num) (by norm_num) hq.1.1 hq.1.2 hl.2 (by norm_num)
  · exact ⟨by linarith, fun u ↦ ((TauCeti.hasLipschitzGrad_half_norm_sq (E := Eu[1])).2.1 u)
      |>.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ hF_eq w),
      fun a b ↦ by dsimp only [id]; nlinarith [norm_nonneg (a - b)]⟩
  · refine ⟨by norm_num, by norm_num, fun t ↦ ?_⟩
    have hce : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] (φ : Unit → α),
        P[φ | ℱ t] = φ := fun φ ↦ by
      rw [show φ = fun _ ↦ φ () from funext fun u ↦ congrArg φ (Subsingleton.elim u ()),
        condExp_const le_rfl]
    refine ⟨memLp_of_finite _, memLp_of_finite _, memLp_of_finite _, memLp_of_finite _,
      memLp_of_finite _, .of_finite, by rw [hce], by rw [hce], by rw [hce], by rw [hce],
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by
           simp [neumannInvEst_zero, neumannPartialSum_def, Gyy],
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fx],
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fy],
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gy],
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [Gxy],
      Eventually.of_forall fun _ _ hi ↦ absurd hi (Nat.not_lt_zero _),
      by rw [hce]; exact Eventually.of_forall fun _ ↦ by
           simp [neumannInvEst_zero, neumannPartialSum_def, Gxy, Gyy, O_fy],
      by rw [hce, hce, hce]⟩
  · intro t ω; induction t with | zero => rfl | succ n ih =>
      have hsp : tr (n + 1) = step (tr n) := Function.iterate_succ_apply' step n (x₀, 0, y₀)
      simp only [smbSeq_succ, ← ih, x, z, y, hsp, step, smbHypergradEst_def, neumannInvEst_zero,
        O_fx, O_fy, O_gy, show 1 - β = γ by ring, Optimization.metricProj_eq_self (Set.mem_univ _)]
      simp
  · refine ⟨by rw [smbC1_def]; norm_num [γ], by rw [hC₀_eq]; norm_num [η_y],
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [η_x, η_y]; nlinarith [hsqC₀]),
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [η_x, γ]; nlinarith [hLF_le6]),
      (le_div_iff₀ (by positivity)).mpr (by dsimp only [η_x]; nlinarith [hLF_le6])⟩
  · refine ⟨by rw [hT_eq]; norm_num [η_x], ?_, by rw [hC₀_eq, hT_eq]; norm_num [η_y]⟩
    rw [hint, show z 1 () = 0 from (htr_inv 1 (by omega)).2.1, zero_sub, norm_neg, hT_eq]
    simp [x, tr, x₀, hnorm1, γ]; norm_num
  · rw [havg _ fun t ht ↦ by rw [hint]; simp [x,
      (htr_inv t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).1, x₀, hnorm1]; norm_num]
    norm_num
  · rw [havg _ fun t ht ↦ by
      obtain ⟨hx, hz, _, hy⟩ := htr_inv t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
      obtain ⟨hgx0, hgy0⟩ := hzero_st (tr t).2.2 hy
      have hzn : z (t + 1) () = 0 := by
        dsimp only [z, tr]; rw [Function.iterate_succ_apply' step t (x₀, 0, y₀)]
        dsimp only [step]; rw [hx, hz, hgx0, hgy0]; simp
      rw [hint, hzn, zero_sub, norm_neg]; simp [x, hx, x₀, hnorm1]; norm_num]
    norm_num

private def smbDiagCLM (a b : ℝ) : Eu[2] →L[ℝ] Eu[2] := LinearMap.toContinuousLinearMap
  ⟨⟨fun u ↦ WithLp.toLp 2 ![a * u 0, b * u 1], fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]⟩,
   fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm]⟩

private lemma smbDiagCLM_apply (a b : ℝ) (u : Eu[2]) :
    smbDiagCLM a b u = WithLp.toLp 2 ![a * u 0, b * u 1] := rfl

private def smbSwapCLM (a b : ℝ) : Eu[2] →L[ℝ] Eu[2] := LinearMap.toContinuousLinearMap
  ⟨⟨fun u ↦ WithLp.toLp 2 ![a * u 1, b * u 0], fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_add]⟩,
   fun _ _ ↦ by ext i; fin_cases i <;> simp [mul_left_comm]⟩

private lemma smbSwapCLM_apply (a b : ℝ) (u : Eu[2]) :
    smbSwapCLM a b u = WithLp.toLp 2 ![a * u 1, b * u 0] := rfl

private lemma isLoewnerBounds_smbDiagCLM {a b lam C : ℝ}
    (hla : lam ≤ a) (haC : a ≤ C) (hlb : lam ≤ b) (hbC : b ≤ C) :
    IsLoewnerBounds (smbDiagCLM a b) lam C :=
  ⟨(ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric).mpr fun u v ↦ by
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [smbDiagCLM_apply]; ring, fun v ↦ by
    rw [PiLp.inner_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, smbDiagCLM_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]⟩

private lemma opNorm_smbSwapCLM_le {a b M : ℝ} (hM : 0 ≤ M)
    (ha : a ^ 2 ≤ M ^ 2) (hb : b ^ 2 ≤ M ^ 2) : ‖smbSwapCLM a b‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun u ↦ by
    have hsq : ‖smbSwapCLM a b u‖ ^ 2 ≤ (M * ‖u‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [smbSwapCLM_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    nlinarith [norm_nonneg (smbSwapCLM a b u), mul_nonneg hM (norm_nonneg u)]

private lemma integral_fin2_triple {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Fin 2 × Fin 2 × Fin 2 → F) :
    let μ₂ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    ∫ ω, φ ω ∂(μ₂.prod (μ₂.prod μ₂)) =
      (8 : ℝ)⁻¹ • ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2, φ (a, b, c) := by
  intro μ₂
  have h1 : ∀ ψ : Fin 2 → F, ∫ a, ψ a ∂μ₂ = (2 : ℝ)⁻¹ • ∑ a : Fin 2, ψ a := fun ψ ↦ by
    rw [integral_fintype .of_finite, Finset.smul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [μ₂, ProbabilityTheory.uniformFinMeasure_real_singleton]
  rw [MeasureTheory.integral_prod _ .of_finite, h1]
  simp only [show ∀ a, ∫ q, φ (a, q) ∂(μ₂.prod μ₂) =
      (2 : ℝ)⁻¹ • ∑ b, (2 : ℝ)⁻¹ • ∑ c, φ (a, b, c) from fun a ↦ by
    rw [MeasureTheory.integral_prod _ .of_finite, h1]
    congr 1; exact Finset.sum_congr rfl fun b _ ↦ h1 _]
  simp only [← Finset.smul_sum, smul_smul]; norm_num

private abbrev SMBWitΩ := Fin 2 × Fin 2 × Fin 2
private def smbWitR (u : Fin 2) : ℝ := if u = 0 then 1 else -1
private def smbWitE0 : Eu[2] := WithLp.toLp 2 ![(1 : ℝ), 0]
private def smbWitY0 : Eu[2] := WithLp.toLp 2 ![(0 : ℝ), 1]
private def smbWitC : Eu[2] := WithLp.toLp 2 ![(3 : ℝ), 4]
private def smbWitGy (x y : Eu[2]) : Eu[2] := smbSwapCLM 1 2 x + smbDiagCLM 2 4 y
private def smbWitOfx0 (ω : SMBWitΩ) : Eu[2] := smbWitE0 + smbWitR ω.1 • smbWitE0
private def smbWitOfy0 (ω : SMBWitΩ) : Eu[2] := smbWitC + smbWitR ω.1 • smbWitE0
private def smbWitOgy0 (ω : SMBWitΩ) : Eu[2] :=
  smbWitGy smbWitE0 smbWitY0 + smbWitR ω.1 • smbWitE0
private def smbWitOgxy0 (ω : SMBWitΩ) : Eu[2] →L[ℝ] Eu[2] :=
  smbSwapCLM 2 1 + smbWitR ω.2.1 • (1 : Eu[2] →L[ℝ] Eu[2])

private def smbWitTr : ℕ → SMBWitΩ → Eu[2] × Eu[2] × Eu[2]
  | 0, _ => (smbWitE0, 0, smbWitY0)
  | n + 1, ω =>
    let st := smbWitTr n ω
    let zN := (9 / 10 : ℝ) • st.2.1 + (1 - 9 / 10 : ℝ) • smbHypergradEst 4 2
      (if n = 0 then ω.2.2.1 else 1) (if n = 0 then smbWitOfx0 ω else st.1)
      (if n = 0 then smbWitOfy0 ω else smbWitC)
      (if n = 0 then smbWitOgxy0 ω else smbSwapCLM 2 1)
      (fun _ ↦ if n = 0 then smbDiagCLM 2 4 else smbDiagCLM 1 2)
    (st.1 - (1 / 1000 : ℝ) • zN, zN, Optimization.metricProj Set.univ
      (st.2.2 - (1 / 8 : ℝ) • (if n = 0 then smbWitOgy0 ω else smbWitGy st.1 st.2.2)))

/-- **Concrete 2D intended-domain witness for Theorem 5 (`smb_convergence`)**: on `Eu[2] × Eu[2]`
with `f x y = ‖x‖ ^ 2 / 2 + ⟪!₂[3, 4], y⟫_ℝ`, `g x y = (1 / 2) * ⟪y, diag(2, 4) y⟫_ℝ +
⟪swap(1, 2) x, y⟫_ℝ`, `y₀ ≠ y*(x₀)`, and non-constant stochastic oracles on `Fin 2 × Fin 2 × Fin 2`,
every hypothesis and conclusion of `smb_convergence` holds jointly. -/
theorem exists_bilevelSMB_witness :
    let μ₂ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    let P := μ₂.prod (μ₂.prod μ₂)
    ∃ (T : ℕ) (f g : Eu[2] → Eu[2] → ℝ) (gradF : Eu[2] → Eu[2])
      (gx_f gy_f gy : Eu[2] → Eu[2] → Eu[2])
      (Gxy Gyy Gyy_inv : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2])) (p : ℕ → Fin 2 × Fin 2 × Fin 2 → ℕ)
      (x z O_fx y O_fy O_gy : ℕ → Fin 2 × Fin 2 × Fin 2 → Eu[2])
      (O_gxy : ℕ → Fin 2 × Fin 2 × Fin 2 → (Eu[2] →L[ℝ] Eu[2]))
      (O_gyy : ℕ → ℕ → Fin 2 × Fin 2 × Fin 2 → (Eu[2] →L[ℝ] Eu[2])),
      Gxy 0 0 ≠ 0 ∧ Gyy 0 0 ≠ 1 ∧ O_fx 0 (0, 0, 0) ≠ O_fx 0 (1, 0, 0) ∧
      O_gxy 0 (0, 0, 0) ≠ O_gxy 0 (0, 1, 0) ∧
      y 0 (0, 0, 0) ≠ bilevelArgmin g Set.univ (x 0 (0, 0, 0)) ∧
      (∀ t ω, (x t ω, z t ω, y t ω) = smbSeq Set.univ (x 0 ω) (z 0 ω) (y 0 ω) (9 / 10)
        (1 / 1000) (1 / 8) 4 (fun _ ↦ 2) (fun n ↦ p n ω) (fun n ↦ O_fx n ω) (fun n ↦ O_fy n ω)
        (fun n ↦ O_gy n ω) (fun n ↦ O_gxy n ω) (fun n i ↦ O_gyy n i ω) t) ∧
      (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1), ∫ ω, ‖gradF (x t ω)‖ ^ 2 ∂P ≤ 40 ^ 2) ∧
      (((T : ℝ) + 1)⁻¹ * ∑ t ∈ Finset.range (T + 1),
        (∫ ω, ‖z (t + 1) ω - gradF (x t ω)‖ ^ 2 ∂P +
          bilevelC0 1 0 0 0 5 2 2 * ∫ ω, ‖y t ω - bilevelArgmin g Set.univ (x t ω)‖ ^ 2 ∂P) ≤
        5 * 40 ^ 2) ∧
      IsEpsStationary (P.prod (uniformFinMeasure (T + 1) (Nat.succ_pos T))) gradF
        (fun q : (Fin 2 × Fin 2 × Fin 2) × Fin (T + 1) ↦ x q.2.1 q.1) 40 := by
  intro μ₂ P
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace SMBWitΩ) :=
    ⟨fun t ↦ if t = 0 then ⊥ else inferInstance,
     fun i j hij ↦ by dsimp only; split_ifs <;> first | exact bot_le | exact le_rfl | omega,
     fun t ↦ by split_ifs <;> first | exact bot_le | exact le_rfl⟩
  let v₀ : Eu[2] := WithLp.toLp 2 ![(2 : ℝ), 3 / 2]
  let Gyx := smbSwapCLM 1 2; let Gxy₀ := smbSwapCLM 2 1
  let Gyy₀ := smbDiagCLM 2 4; let Gyy_inv₀ := smbDiagCLM (1 / 2) (1 / 4)
  let f : Eu[2] → Eu[2] → ℝ := fun x y ↦ ‖x‖ ^ 2 / 2 + ⟪smbWitC, y⟫_ℝ
  let g : Eu[2] → Eu[2] → ℝ := fun x y ↦ (1 / 2 : ℝ) * ⟪y, Gyy₀ y⟫_ℝ + ⟪Gyx x, y⟫_ℝ
  let gx_f : Eu[2] → Eu[2] → Eu[2] := fun x _ ↦ x
  let gy_f : Eu[2] → Eu[2] → Eu[2] := fun _ _ ↦ smbWitC
  let gy : Eu[2] → Eu[2] → Eu[2] := smbWitGy
  let Gxy : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2]) := fun _ _ ↦ Gxy₀
  let Gyy : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2]) := fun _ _ ↦ Gyy₀
  let Gyy_inv : Eu[2] → Eu[2] → (Eu[2] →L[ℝ] Eu[2]) := fun _ _ ↦ Gyy_inv₀
  let gradF : Eu[2] → Eu[2] := fun x ↦ x - v₀
  let x : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ (smbWitTr t ω).1
  let z : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ (smbWitTr t ω).2.1
  let y : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ (smbWitTr t ω).2.2
  let p : ℕ → SMBWitΩ → ℕ := fun t ω ↦ if t = 0 then ω.2.2.1 else 1
  let O_fx : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ if t = 0 then smbWitOfx0 ω else gx_f (x t ω) (y t ω)
  let O_fy : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ if t = 0 then smbWitOfy0 ω else smbWitC
  let O_gy : ℕ → SMBWitΩ → Eu[2] := fun t ω ↦ if t = 0 then smbWitOgy0 ω else gy (x t ω) (y t ω)
  let O_gxy : ℕ → SMBWitΩ → (Eu[2] →L[ℝ] Eu[2]) := fun t ω ↦ if t = 0 then smbWitOgxy0 ω else Gxy₀
  let O_gyy : ℕ → ℕ → SMBWitΩ → (Eu[2] →L[ℝ] Eu[2]) := fun t _ _ ↦
    if t = 0 then Gyy₀ else smbDiagCLM 1 2
  have hGyy_loew := isLoewnerBounds_smbDiagCLM (a := 2) (b := 4) (lam := 2) (C := 4) le_rfl
    (by norm_num) (by norm_num) le_rfl
  have hGyy_right : Gyy₀.comp Gyy_inv₀ = 1 := by
    ext v i; fin_cases i <;> simp [Gyy₀, Gyy_inv₀, smbDiagCLM_apply]
  have hGyy_left : Gyy_inv₀.comp Gyy₀ = 1 := by
    ext v i; fin_cases i <;> simp [Gyy₀, Gyy_inv₀, smbDiagCLM_apply]
  have hg_eq : ∀ u v, g u v = (v 0) ^ 2 + 2 * (v 1) ^ 2 + ⟪Gyx u, v⟫_ℝ := fun u v ↦ by
    dsimp only [g]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Gyy₀, smbDiagCLM_apply]; ring
  have hconv : ∀ u, StrongConvexOn Set.univ 2 (g u) := fun u ↦ ⟨convex_univ,
    fun a _ b _ s t hs ht hst ↦ by
      simp only [hg_eq, smul_eq_mul, inner_add_right, real_inner_smul_right,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply]
      have hs' : s = 1 - t := by linarith
      have hge : 0 ≤ s * t * (a 1 - b 1) ^ 2 := mul_nonneg (mul_nonneg hs ht) (sq_nonneg _)
      have hid : s * (a 0 ^ 2 + 2 * a 1 ^ 2 + ⟪Gyx u, a⟫_ℝ) +
          t * (b 0 ^ 2 + 2 * b 1 ^ 2 + ⟪Gyx u, b⟫_ℝ) -
          s * t * (2 / 2 * ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2)) -
          ((s * a 0 + t * b 0) ^ 2 + 2 * (s * a 1 + t * b 1) ^ 2 +
            (s * ⟪Gyx u, a⟫_ℝ + t * ⟪Gyx u, b⟫_ℝ)) = s * t * (a 1 - b 1) ^ 2 := by
        rw [hs']; ring
      linarith only [hge, hid]⟩
  have hdy : ∀ u v, HasFDerivAt (g u) (innerSL ℝ (gy u v)) v := fun u v ↦
    let p0 : Eu[2] →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    let p1 : Eu[2] →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    ((((p0.hasFDerivAt.mul p0.hasFDerivAt).add
      ((p1.hasFDerivAt.mul p1.hasFDerivAt).const_mul 2)).add
      (innerSL ℝ (Gyx u)).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ by rw [hg_eq u w]; simp only [p0, p1, pow_two]; rfl))
      |>.congr_fderiv
      (by ext w; simp [gy, smbWitGy, PiLp.inner_apply, Fin.sum_univ_two, smbDiagCLM_apply,
        p0, p1]; ring)
  have harg : ∀ u, bilevelArgmin g Set.univ u = -Gyy_inv₀ (Gyx u) := fun u ↦ by
    have h1 := congrArg Gyy_inv₀
      (grad_bilevelArgmin_eq_zero (by norm_num : (0 : ℝ) < 2) hconv hdy u)
    simp only [gy, smbWitGy, map_add, map_zero, ← ContinuousLinearMap.comp_apply] at h1
    change Gyy_inv₀ (Gyx u) + (Gyy_inv₀.comp Gyy₀) (bilevelArgmin g Set.univ u) = 0 at h1
    rw [hGyy_left, one_apply_eq_self] at h1
    exact eq_neg_of_add_eq_zero_right h1
  have hF_eq : ∀ u, f u (bilevelArgmin g Set.univ u) = ‖u‖ ^ 2 / 2 - ⟪v₀, u⟫_ℝ := fun u ↦ by
    rw [harg]; dsimp only [f]; congr 1
    rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [smbWitC, v₀, Gyy_inv₀, Gyx, smbDiagCLM_apply, smbSwapCLM_apply]; ring
  have hgrad_eq : ∀ u,
      gradF u = bilevelHypergrad gx_f gy_f Gxy Gyy_inv (bilevelArgmin g Set.univ) u :=
    fun u ↦ by
      rw [bilevelHypergrad_def, bilevelApproxGrad_def]; ext i
      fin_cases i <;>
        simp [gradF, gx_f, gy_f, Gxy, Gyy_inv, Gxy₀, Gyy_inv₀, smbWitC, v₀, smbDiagCLM_apply,
          smbSwapCLM_apply]
      ring
  have hC₀_eq : bilevelC0 1 0 0 0 5 2 2 = 2 := by rw [bilevelC0_def]; norm_num
  have hLF_sq : bilevelLF 1 0 0 0 5 2 2 2 ^ 2 = 10 := by rw [bilevelLF_sq, hC₀_eq]; norm_num
  have hLF_ge1 : 1 ≤ bilevelLF 1 0 0 0 5 2 2 2 := by nlinarith [bilevelLF_nonneg 1 0 0 0 5 2 2 2]
  have hLF_le4 : bilevelLF 1 0 0 0 5 2 2 2 ≤ 4 := by nlinarith [bilevelLF_nonneg 1 0 0 0 5 2 2 2]
  have hF_lip : TauCeti.HasLipschitzGrad (bilevelLF 1 0 0 0 5 2 2 2)
      (fun u ↦ f u (bilevelArgmin g Set.univ u)) gradF :=
    ⟨by linarith, fun u ↦ (((TauCeti.hasLipschitzGrad_half_norm_sq (E := Eu[2])).2.1 u).sub
      (innerSL ℝ v₀).hasFDerivAt |>.congr_of_eventuallyEq
        (Eventually.of_forall fun w ↦ hF_eq w)).congr_fderiv
        (by ext w; simp only [gradF, sub_apply, innerSL_apply_apply, inner_sub_left, id_eq]),
      fun a b ↦ by simp only [gradF, sub_sub_sub_cancel_right]; nlinarith [norm_nonneg (a - b)]⟩
  have hF_low : ∀ u, -(25 / 8 : ℝ) ≤ f u (bilevelArgmin g Set.univ u) := fun u ↦ by
    rw [hF_eq]; have h1 := sq_nonneg ‖u - v₀‖; rw [norm_sub_sq_real, real_inner_comm] at h1
    have hv : ‖v₀‖ ^ 2 = 25 / 4 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [v₀]; norm_num
    linarith only [h1, hv]
  have hseq : ∀ t ω, (x t ω, z t ω, y t ω) = smbSeq Set.univ (x 0 ω) (z 0 ω) (y 0 ω) (9 / 10)
      (1 / 1000) (1 / 8) 4 (fun _ ↦ 2) (fun n ↦ p n ω) (fun n ↦ O_fx n ω) (fun n ↦ O_fy n ω)
      (fun n ↦ O_gy n ω) (fun n ↦ O_gxy n ω) (fun n i ↦ O_gyy n i ω) t := fun t ω ↦ by
    induction t with
    | zero => rfl
    | succ n ih =>
      rw [smbSeq_succ, ← ih]
      simp only [x, z, y, smbWitTr, p, O_fx, O_fy, O_gy, O_gxy, O_gyy, gx_f, gy, Gxy₀, Gyy₀]
  have he₀ : ‖smbWitE0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [smbWitE0]
  have hr_sq : ∀ u : Fin 2, |smbWitR u| = 1 := fun u ↦ by fin_cases u <;> simp [smbWitR]
  have hGxy_diff : ∀ ω, ‖smbWitOgxy0 ω - Gxy₀‖ ^ 2 = 1 := fun ω ↦ by
    simp [smbWitOgxy0, Gxy₀, norm_smul, hr_sq]
  have hNeum1 : neumannInvEst 4 2 1 (fun _ ↦ smbDiagCLM 1 2) = neumannPartialSum 4 2 Gyy₀ := by
    ext v i; fin_cases i <;> simp [neumannInvEst_def, neumannPartialSum_def, neumannProd_succ,
      neumannProd_zero, Finset.sum_range_succ, Gyy₀, smbDiagCLM_apply] <;> ring
  have hhor : IsFilteredBilevelOracle P ℱ gx_f gy_f gy Gxy Gyy 4 (fun _ ↦ 2) p x O_fx y O_fy O_gy
      O_gxy O_gyy 1 := by
    refine ⟨by norm_num, by norm_num, fun t ↦ ⟨memLp_of_finite _, memLp_of_finite _,
      memLp_of_finite _, memLp_of_finite _, memLp_of_finite _, .of_finite, ?_⟩⟩
    cases t with
    | zero =>
      have hce : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          (φ : SMBWitΩ → F), P[φ | ℱ 0] = fun _ ↦ ∫ ω, φ ω ∂P := fun φ ↦ by
        change P[φ | ⊥] = _; rw [condExp_bot', probReal_univ, inv_one, one_smul]
      have hsum : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          (u v : F), (∫ ω : SMBWitΩ, (u + smbWitR ω.1 • v) ∂P = u) ∧
            (∫ ω : SMBWitΩ, (u + smbWitR ω.2.1 • v) ∂P = u) :=
        fun u v ↦ ⟨by rw [integral_fin2_triple]; simp only [Fin.sum_univ_two, smbWitR, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_smul, neg_smul]; module,
          by rw [integral_fin2_triple]; simp only [Fin.sum_univ_two, smbWitR, ↓reduceIte,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, one_smul, neg_smul]; module⟩
      have hvar_a : ∀ u : Eu[2], ∫ ω : SMBWitΩ, ‖(u + smbWitR ω.1 • smbWitE0) - u‖ ^ 2 ∂P = 1 :=
        fun u ↦ by
          simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hr_sq, he₀, mul_one,
            one_pow, integral_const, probReal_univ, smul_eq_mul]
      refine ⟨by rw [hce]; exact Eventually.of_forall fun _ ↦ (hsum _ _).1,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ (hsum _ _).1,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ (hsum _ _).1,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ (hsum _ _).2,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             rw [integral_fin2_triple]; ext v i; fin_cases i <;>
               simp [p, O_gyy, Gyy, Gyy₀, Fin.sum_univ_two, neumannInvEst_def,
                 neumannPartialSum_def, neumannProd_succ, neumannProd_zero, Finset.sum_range_succ,
                 smbDiagCLM_apply] <;> ring,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             simp only [O_fx, smbWitOfx0, ↓reduceIte, x, y, smbWitTr, gx_f]
             rw [hvar_a]; norm_num,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             simp only [O_fy, smbWitOfy0, ↓reduceIte, gy_f]
             rw [hvar_a]; norm_num,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             simp only [O_gy, smbWitOgy0, ↓reduceIte, x, y, smbWitTr, gy]
             rw [hvar_a]; norm_num,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             simp [O_gxy, Gxy, hGxy_diff, probReal_univ],
        Eventually.of_forall fun _ _ _ ↦ isLoewnerBounds_smbDiagCLM (by norm_num) (by norm_num)
          (by norm_num) le_rfl,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by
             rw [integral_fin2_triple]; ext i; fin_cases i <;>
               simp [O_gxy, smbWitOgxy0, O_fy, smbWitOfy0, O_gyy, p, Gxy, Gyy, Gxy₀, Gyy₀, gy_f,
                 smbWitC, smbWitE0, smbWitR, Fin.sum_univ_two, neumannInvEst_def,
                 neumannPartialSum_def, neumannProd_succ, neumannProd_zero, Finset.sum_range_succ,
                 smbDiagCLM_apply, smbSwapCLM_apply] <;> norm_num,
        by simp only [O_gxy, Gxy, ↓reduceIte, hGxy_diff, one_mul, hce, integral_const,
             probReal_univ, one_smul]
           exact Eventually.of_forall fun _ ↦ rfl⟩
    | succ n =>
      have hce : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          (φ : SMBWitΩ → F), P[φ | ℱ (n + 1)] = φ := fun φ ↦ by
        have hF : ℱ (n + 1) = (inferInstance : MeasurableSpace SMBWitΩ) := by simp [ℱ]
        rw [hF]
        exact condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_of_finite φ) .of_finite
      refine ⟨by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fx],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fy, gy_f],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gy],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gxy, Gxy],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ hNeum1,
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fx],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_fy, gy_f],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gy],
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gxy, Gxy],
        Eventually.of_forall fun _ _ _ ↦ isLoewnerBounds_smbDiagCLM (by norm_num) (by norm_num)
          (by norm_num) (by norm_num),
        by rw [hce]; exact Eventually.of_forall fun _ ↦ by simp [O_gxy, O_fy, O_gyy, p, Gxy, Gyy,
          gy_f, hNeum1],
        by simp only [O_gxy, Gxy, Nat.succ_ne_zero, ↓reduceIte, sub_self, norm_zero,
             zero_pow two_ne_zero, zero_mul, hce]
           exact Eventually.of_forall fun _ ↦ rfl⟩
  let M_T : ℝ := max (20 * 2 / ((1 / 1000 : ℝ) * 40 ^ 2))
    (max (20 * (∫ ω, ‖z 1 ω - gradF (x 0 ω)‖ ^ 2 ∂P) / ((1 / 10 : ℝ) * 40 ^ 2))
      (320 * 2 * (∫ ω, ‖y 0 ω - bilevelArgmin g Set.univ (x 0 ω)‖ ^ 2 ∂P) /
        ((1 / 8 : ℝ) * 2 * 40 ^ 2)))
  let T : ℕ := Nat.ceil M_T
  have hT_le : ∀ {a : ℝ}, a ≤ M_T → a ≤ (T : ℝ) + 1 := fun h ↦
    h.trans ((Nat.le_ceil _).trans (by linarith))
  have hmeas : ∀ (u : ℕ → SMBWitΩ → Eu[2]), (∀ ω, u 0 ω = u 0 (0, 0, 0)) →
      ∀ t, StronglyMeasurable[ℱ t] (u t) := fun u hu t ↦ by
    cases t with
    | zero => rw [show u 0 = fun _ ↦ u 0 (0, 0, 0) from funext hu]; exact stronglyMeasurable_const
    | succ n =>
      have hF : ℱ (n + 1) = (inferInstance : MeasurableSpace SMBWitΩ) := by simp [ℱ]
      rw [hF]; exact stronglyMeasurable_of_finite _
  have hconv_out := smb_convergence (P := P) (ℱ := ℱ) (Y := Set.univ) (f := f) (g := g)
    (gradF := gradF) (gx_f := gx_f) (gy_f := gy_f) (gy := gy) (Gxy := Gxy) (Gyy := Gyy)
    (Gyy_inv := Gyy_inv) (L_fx := 1) (L_fy := 0) (L_gy := 4) (L_gxy := 0) (L_gyy := 0) (C_fy := 5)
    (C_gxy := 2) (lam := 2) (C_gyy := 4) (L_y := 2) (σ := 1) (F_star := -(25 / 8)) (Δ_F := 2)
    (β := 9 / 10) (η_x := 1 / 1000) (η_y := 1 / 8) (γ := 1 / 10) (ε := 40) (k := fun _ ↦ 2)
    (p := p) (x := x) (z := z) (O_fx := O_fx) (y := y) (O_fy := O_fy) (O_gy := O_gy)
    (O_gxy := O_gxy) (O_gyy := O_gyy) T ⟨0, mem_univ 0⟩ isClosed_univ convex_univ (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) le_rfl le_rfl (by norm_num) hconv hdy
    (fun _ _ ↦ hGyy_loew) (fun _ _ ↦ hGyy_right) (fun _ _ ↦ hGyy_left)
    (fun _ _ ↦ by
      have : ‖smbWitC‖ ^ 2 = 25 := by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [smbWitC]; norm_num
      nlinarith [norm_nonneg smbWitC])
    (fun _ _ ↦ opNorm_smbSwapCLM_le (by norm_num) (by norm_num) (by norm_num))
    (fun _ _ _ ↦ by simp [gx_f]) (fun _ _ _ ↦ by simp [gx_f])
    (fun _ _ _ ↦ by simp [gy_f]) (fun _ _ _ ↦ by simp [gy_f])
    (fun x₁ x₂ _ ↦ by
      rw [show gy x₁ _ - gy x₂ _ = Gyx (x₁ - x₂) by simp only [gy, smbWitGy, map_sub]; abel]
      exact (ContinuousLinearMap.le_opNorm Gyx _).trans (mul_le_mul_of_nonneg_right
        ((opNorm_smbSwapCLM_le (M := 2) (by norm_num) (by norm_num) (by norm_num)).trans
          (by norm_num)) (norm_nonneg _)))
    (fun _ y₁ y₂ ↦ by
      rw [show gy _ y₁ - gy _ y₂ = Gyy₀ (y₁ - y₂) by simp only [gy, smbWitGy, map_sub]; abel]
      exact (ContinuousLinearMap.le_opNorm Gyy₀ _).trans (mul_le_mul_of_nonneg_right
        (opNorm_le_of_isLoewnerBounds hGyy_loew (by norm_num) (by norm_num)) (norm_nonneg _)))
    (fun _ _ _ ↦ by simp [Gxy]) (fun _ _ _ ↦ by simp [Gxy])
    (fun _ _ _ ↦ by simp [Gyy]) (fun _ _ _ ↦ by simp [Gyy]) hgrad_eq hF_lip hF_low
    (by rw [show (fun ω ↦ f (x 0 ω) (bilevelArgmin g Set.univ (x 0 ω))) =
            fun _ ↦ ‖smbWitE0‖ ^ 2 / 2 - ⟪v₀, smbWitE0⟫_ℝ from funext fun _ ↦ hF_eq smbWitE0,
          integral_const, probReal_univ, one_smul, EuclideanSpace.real_norm_sq_eq, PiLp.inner_apply,
          Fin.sum_univ_two, Fin.sum_univ_two]; simp [smbWitE0, v₀]; norm_num)
    (fun _ ↦ mem_univ _) (hmeas x fun _ ↦ rfl) (hmeas z fun _ ↦ rfl) (hmeas y fun _ ↦ rfl)
    (fun _ ↦ memLp_of_finite _) (fun _ ↦ memLp_of_finite _) (fun _ ↦ memLp_of_finite _)
    hhor hseq (by norm_num) ⟨2, fun _ ↦ rfl, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ by rw [smbC1_def]; norm_num) (by norm_num) (by norm_num) (by rw [hC₀_eq]; norm_num)
    (by norm_num)
    (by rw [hC₀_eq]; have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        exact (le_div_iff₀ (by positivity)).mpr (by nlinarith))
    ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hLF_le4]))
    ((le_div_iff₀ (by positivity)).mpr (by nlinarith [hLF_le4]))
    (hT_le (le_max_left _ _)) (hT_le ((le_max_left _ _).trans (le_max_right _ _)))
    (by rw [hC₀_eq]; exact hT_le ((le_max_right _ _).trans (le_max_right _ _)))
  exact ⟨T, f, g, gradF, gx_f, gy_f, gy, Gxy, Gyy, Gyy_inv, p, x, z, O_fx, y, O_fy, O_gy, O_gxy,
    O_gyy,
    fun h ↦ by
      have h' := congrArg (fun M : Eu[2] →L[ℝ] Eu[2] ↦ M smbWitE0 1) h
      simp [Gxy, Gxy₀, smbSwapCLM_apply, smbWitE0] at h',
    fun h ↦ by
      have h' := congrArg (fun M : Eu[2] →L[ℝ] Eu[2] ↦ M smbWitE0 0) h
      simp [Gyy, Gyy₀, smbDiagCLM_apply, smbWitE0] at h',
    fun h ↦ by
      have h' := congrArg (fun v : Eu[2] ↦ v 0) h
      simp [O_fx, smbWitOfx0, smbWitR, smbWitE0] at h',
    fun h ↦ by
      have h' := congrArg (fun M : Eu[2] →L[ℝ] Eu[2] ↦ M smbWitE0 0) h
      simp [O_gxy, smbWitOgxy0, smbWitR, Gxy₀, smbSwapCLM_apply, smbWitE0] at h'
      norm_num at h',
    fun h ↦ by
      rw [harg] at h
      have h' := congrArg (fun v : Eu[2] ↦ v 1) h
      simp [x, y, smbWitTr, smbWitE0, smbWitY0, Gyy_inv₀, Gyx, smbDiagCLM_apply,
        smbSwapCLM_apply] at h'
      norm_num at h',
    hseq, hconv_out.1, hconv_out.2.1, hconv_out.2.2.2⟩

end CounterexampleAndWitness

end Papers.arxiv_2104_14840

end
