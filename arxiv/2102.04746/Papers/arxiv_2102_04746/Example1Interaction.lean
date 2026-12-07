module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mats K. Brun, Elyes Ahmed, Jan Martin
   Nordbotten, Nils Christian Stenseth, "Modeling the process of speciation using a multi-scale
   framework including error estimates", arXiv:2102.04746 (v2),
   https://arxiv.org/abs/2102.04746. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04746.Example1
public import Papers.arxiv_2102_04746.TimeDiscreteWellPosed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Benchmark Example 1: Admissible Rank-One Interaction Operator and Initial Witness

This module formalizes the total-population functional, the admissible rank-one nonlocal
interaction operator satisfying Assumption 3.2 (`NonlinearAssum`) on $\Omega = (0,1)^3$, the
resulting single-step well-posedness and residual-error identity, and the positive initial density
witness for Benchmark Example 1 (Section 7.2) of Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten,
and Nils Christian Stenseth, *Modeling the process of speciation using a multi-scale framework
including error estimates* (`arXiv:2102.04746v2`), under standard Lean axioms. The exact eq. (2.3)
operator and its Assumption 3.2 refutation are formalized in
`Papers/arxiv-2102.04746/Example1Refutation.lean`.

## Main declarations

* `Papers.«arxiv-2102.04746».unitCube3DOneL2` and
  `Papers.«arxiv-2102.04746».ex1MeanFunctional`: constant function $1 \in L^2((0,1)^3)$ and
  total-population functional $M(u) = \int_\Omega u(x)\,\mathrm{d}x$ on $H_0^1((0,1)^3)$.
* `Papers.«arxiv-2102.04746».rankOneInteractionOp`,
  `Papers.«arxiv-2102.04746».rankOneNonlinearAssum`,
  `Papers.«arxiv-2102.04746».rankOne_existsUnique_weakTimeDiscreteStepSol`, and
  `Papers.«arxiv-2102.04746».rankOne_residual_error_identity`: non-vacuity witness on
  $\Omega = (0,1)^3$ via the admissible rank-one operator
  $\langle \Phi_{\mathrm{rk1}}(u)v, w\rangle = |M(u)| M(v) M(w)$, satisfying `NonlinearAssum`.
* `Papers.«arxiv-2102.04746».exists_ex1_positive_initial_witness`: non-degenerate initial density
  witness in $H_{0,+}^1(\Omega)$ with $\int_\Omega u_0 = n_0 = 1/5$.

## Source correspondence

* Section 7.2 (`\label{sec:ex}`, `\label{assum:analysis}`, `\label{res_error}`):
  `ex1MeanFunctional`, `rankOneInteractionOp`, `rankOneNonlinearAssum`,
  `rankOne_existsUnique_weakTimeDiscreteStepSol`, `rankOne_residual_error_identity`, and
  `exists_ex1_positive_initial_witness`.
-/

public section
noncomputable section
namespace Papers.arxiv_2102_04746

open MeasureTheory Set Filter TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace Topology NNReal

/-! ### Intended-domain verification of `NonlinearAssum` and non-vacuity on $\Omega = (0,1)^3$ -/

private lemma l2Paired_comp_apply {d : ℕ} {Ω : Opens (Euc d)}
    (f : L2Scalar d Ω) (u : H01 d Ω) :
    ((innerSL ℝ f).comp (h01ValueL (d := d) (Ω := Ω))) u = ⟪f, h01ValueL u⟫_ℝ := rfl

private lemma l2_inner_eq_integral_mul {d : ℕ} {Ω : Opens (Euc d)}
    (f g : L2Scalar d Ω) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂(domainMeasure Ω) := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only; rw [RCLike.inner_apply, conj_trivial, mul_comm]

private instance instIsFiniteMeasureUnitCube3D :
    IsFiniteMeasure (domainMeasure unitCube3D) :=
  ⟨by simp [isBounded_unitCube3D.measure_lt_top]⟩

private theorem real_inner_one_left_eq (y : ℝ) : ⟪(1 : ℝ), y⟫_ℝ = y := mul_one y

/-- The constant function $1 \in L^2(\Omega)$ on $\Omega = (0,1)^3$. -/
def unitCube3DOneL2 : L2Scalar 3 unitCube3D :=
  (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))

/-- Almost-everywhere evaluation of `unitCube3DOneL2` as $1$ on $\Omega = (0,1)^3$. -/
lemma unitCube3DOneL2_ae :
    ∀ᵐ x ∂domainMeasure unitCube3D, unitCube3DOneL2 x = 1 := by
  dsimp only [unitCube3DOneL2]
  exact MemLp.coeFn_toLp (μ := domainMeasure unitCube3D) (memLp_const (1 : ℝ))

/-- Continuous linear total-population functional $M(u) := \int_\Omega u(x)\,\mathrm{d}x$ on
$H_0^1(\Omega)$ for $\Omega = (0,1)^3$. -/
def ex1MeanFunctional : H01 3 unitCube3D →L[ℝ] ℝ :=
  (innerSL ℝ unitCube3DOneL2).comp h01ValueL

/-- Evaluation of `ex1MeanFunctional` as the spatial integral $\int_\Omega u(x)\,\mathrm{d}x$. -/
theorem ex1MeanFunctional_apply (u : H01 3 unitCube3D) :
    ex1MeanFunctional u = ∫ x, h01ValueL u x ∂(domainMeasure unitCube3D) := by
  refine (l2Paired_comp_apply unitCube3DOneL2 u).trans ?_
  refine (l2_inner_eq_integral_mul unitCube3DOneL2 (h01ValueL u)).trans ?_
  refine integral_congr_ae ?_
  filter_upwards [unitCube3DOneL2_ae] with x hx
  rw [hx, one_mul]

/-- $L^1(\Omega)$ bound $|M(u)| \le \|u\|_{L^1(\Omega)}$ for `ex1MeanFunctional`. -/
theorem abs_ex1MeanFunctional_le_l1Norm (u : H01 3 unitCube3D) :
    |ex1MeanFunctional u| ≤ l1Norm u := by
  rw [ex1MeanFunctional_apply, l1Norm_def, ← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

/-- Energy-norm bound $|M(u)| \le \|\mathbf{1}\|_{L^2(\Omega)} C_k \vertiii{u}_k$. -/
theorem abs_ex1MeanFunctional_le_energyNorm (c : StepCoeff 3 unitCube3D) (u : H01 3 unitCube3D) :
    |ex1MeanFunctional u| ≤ ‖unitCube3DOneL2‖ * embeddingConst c * energyNorm c u := by
  change |⟪unitCube3DOneL2, h01ValueL u⟫_ℝ| ≤ _
  calc |⟪unitCube3DOneL2, h01ValueL u⟫_ℝ|
      ≤ ‖unitCube3DOneL2‖ * ‖h01ValueL u‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖unitCube3DOneL2‖ * (embeddingConst c * energyNorm c u) :=
        mul_le_mul_of_nonneg_left
          (norm_h01ValueL_le_embeddingConst_mul_energyNorm c u) (norm_nonneg _)
    _ = ‖unitCube3DOneL2‖ * embeddingConst c * energyNorm c u := by ring

/-- Non-negativity of $M(u)$ on the cone $H_{0,+}^1(\Omega)$. -/
theorem ex1MeanFunctional_nonneg_of_mem_H01Nonneg {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) : 0 ≤ ex1MeanFunctional u := by
  rw [ex1MeanFunctional_apply]; exact integral_nonneg_of_ae (mem_H01Nonneg_iff.mp hu)

/-- Concrete rank-one nonlocal interaction operator
$\Phi_{\mathrm{rk1}} : H_0^1(\Omega) \to (H_0^1(\Omega) \toL[\mathbb{R}] H^{-1}(\Omega))$ given
by $\langle \Phi_{\mathrm{rk1}}(u)v, w\rangle = |M(u)| M(v) M(w)$. -/
def rankOneInteractionOp (u : H01 3 unitCube3D) :
    H01 3 unitCube3D →L[ℝ] HMinus1 3 unitCube3D :=
  |ex1MeanFunctional u| • ex1MeanFunctional.smulRight ex1MeanFunctional

/-- Evaluation of `rankOneInteractionOp` on a triple of states in $H_0^1(\Omega)$. -/
@[simp, grind =] theorem rankOneInteractionOp_apply (u v w : H01 3 unitCube3D) :
    rankOneInteractionOp u v w =
      |ex1MeanFunctional u| * (ex1MeanFunctional v * ex1MeanFunctional w) := by
  dsimp only [rankOneInteractionOp]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]

/-- On $H_{0,+}^1(\Omega)$, $\langle \Phi_{\mathrm{rk1}}(u)v, w\rangle = M(u) M(v) M(w)$. -/
theorem rankOneInteractionOp_apply_of_mem_H01Nonneg {u : H01 3 unitCube3D}
    (hu : u ∈ H01Nonneg 3 unitCube3D) (v w : H01 3 unitCube3D) :
    rankOneInteractionOp u v w =
      ex1MeanFunctional u * (ex1MeanFunctional v * ex1MeanFunctional w) :=
  (rankOneInteractionOp_apply u v w).trans
    (congrArg (· * (ex1MeanFunctional v * ex1MeanFunctional w))
      (abs_of_nonneg (ex1MeanFunctional_nonneg_of_mem_H01Nonneg hu)))

/-- Monotonicity inequality $(|a|a - |b|b)(a - b) \ge 0$ for $a, b \in \mathbb{R}$. -/
theorem mul_abs_self_sub_mul_sub_nonneg (a b : ℝ) :
    0 ≤ (|a| * a - |b| * b) * (a - b) := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    have h : (a * a - b * b) * (a - b) = (a - b) ^ 2 * (a + b) := by ring
    rw [h]; exact mul_nonneg (sq_nonneg _) (add_nonneg ha hb)
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    exact mul_nonneg (by nlinarith) (by linarith)
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by linarith)
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    have h : (-a * a - -b * b) * (a - b) = (a - b) ^ 2 * (-(a + b)) := by ring
    rw [h]; exact mul_nonneg (sq_nonneg _) (by linarith)

/-- Operator norm bound $\vertiii{\Phi_{\mathrm{rk1}}(u) - \Phi_{\mathrm{rk1}}(v)}_{k,k^*} \le
(\|\mathbf{1}\|_{L^2(\Omega)}^2 C_k^2 + 1) \|u - v\|_{L^1(\Omega)}$. -/
theorem energyOpNorm_rankOneInteractionOp_sub_le (c : StepCoeff 3 unitCube3D)
    (u v : H01 3 unitCube3D) :
    energyOpNorm c (rankOneInteractionOp u - rankOneInteractionOp v) ≤
      (‖unitCube3DOneL2‖ ^ 2 * embeddingConst c ^ 2 + 1) * l1Norm (u - v) := by
  let K_sq := ‖unitCube3DOneL2‖ ^ 2 * embeddingConst c ^ 2
  have hL_pos : 0 < K_sq + 1 := by positivity
  rw [energyOpNorm_def]
  refine csSup_le ⟨0, ⟨0, by simp, by simp [energyDualNorm_eq_energyNorm_rieszRep]⟩⟩ ?_
  rintro r ⟨z, hz, rfl⟩
  refine energyDualNorm_le_of_forall_le c _ (mul_nonneg hL_pos.le (l1Norm_nonneg _)) fun w => ?_
  have hval :
      ((rankOneInteractionOp u - rankOneInteractionOp v) z) w =
        (|ex1MeanFunctional u| - |ex1MeanFunctional v|) *
          (ex1MeanFunctional z * ex1MeanFunctional w) := by
    simp only [sub_apply, rankOneInteractionOp_apply]; ring
  have hdiff :
      |(|ex1MeanFunctional u| - |ex1MeanFunctional v|)| ≤ l1Norm (u - v) := by
    calc |(|ex1MeanFunctional u| - |ex1MeanFunctional v|)|
        ≤ |ex1MeanFunctional u - ex1MeanFunctional v| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |ex1MeanFunctional (u - v)| := congrArg abs (ex1MeanFunctional.map_sub u v).symm
      _ ≤ l1Norm (u - v) := abs_ex1MeanFunctional_le_l1Norm (u - v)
  have hz_bound : |ex1MeanFunctional z| ≤ ‖unitCube3DOneL2‖ * embeddingConst c := by
    calc |ex1MeanFunctional z|
        ≤ ‖unitCube3DOneL2‖ * embeddingConst c * energyNorm c z :=
          abs_ex1MeanFunctional_le_energyNorm c z
      _ ≤ ‖unitCube3DOneL2‖ * embeddingConst c * 1 :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg _) (embeddingConst_pos c).le)
      _ = ‖unitCube3DOneL2‖ * embeddingConst c := mul_one _
  have hw_bound := abs_ex1MeanFunctional_le_energyNorm c w
  calc ((rankOneInteractionOp u - rankOneInteractionOp v) z) w
      ≤ |((rankOneInteractionOp u - rankOneInteractionOp v) z) w| := le_abs_self _
    _ = |(|ex1MeanFunctional u| - |ex1MeanFunctional v|)| *
          (|ex1MeanFunctional z| * |ex1MeanFunctional w|) :=
        (congrArg abs hval).trans ((abs_mul _ _).trans (congrArg (_ * ·) (abs_mul _ _)))
    _ ≤ l1Norm (u - v) *
          ((‖unitCube3DOneL2‖ * embeddingConst c) *
            (‖unitCube3DOneL2‖ * embeddingConst c * energyNorm c w)) := by
        refine mul_le_mul hdiff (mul_le_mul hz_bound hw_bound (abs_nonneg _) ?_)
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (l1Norm_nonneg _)
        exact mul_nonneg (norm_nonneg _) (embeddingConst_pos c).le
    _ = K_sq * l1Norm (u - v) * energyNorm c w := by dsimp only [K_sq]; ring
    _ ≤ (K_sq + 1) * l1Norm (u - v) * energyNorm c w :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (l1Norm_nonneg _))
          (energyNorm_nonneg c w)

/-- Concrete verification of `NonlinearAssum` for `rankOneInteractionOp` on $\Omega = (0,1)^3$. -/
def rankOneNonlinearAssum (c : StepCoeff 3 unitCube3D) : NonlinearAssum c where
  Φ := rankOneInteractionOp
  nonneg := fun u v => by
    rw [rankOneInteractionOp_apply, ← sq]; exact mul_nonneg (abs_nonneg _) (sq_nonneg _)
  L := fun _ => ‖unitCube3DOneL2‖ ^ 2 * embeddingConst c ^ 2 + 1
  L_pos := fun _ _ => by positivity
  lipschitz := fun _ _ u v _ _ => energyOpNorm_rankOneInteractionOp_sub_le c u v
  monotone := fun u v => by
    have h :
        (rankOneInteractionOp u u - rankOneInteractionOp v v) (u - v) =
          (|ex1MeanFunctional u| * ex1MeanFunctional u -
            |ex1MeanFunctional v| * ex1MeanFunctional v) *
            (ex1MeanFunctional u - ex1MeanFunctional v) := by
      simp only [sub_apply, rankOneInteractionOp_apply, map_sub]; ring
    rw [h]
    exact mul_abs_self_sub_mul_sub_nonneg (ex1MeanFunctional u) (ex1MeanFunctional v)

/-- Nonlinear operator field of `rankOneNonlinearAssum`. -/
@[simp, grind =] theorem rankOneNonlinearAssum_Φ (c : StepCoeff 3 unitCube3D) :
    (rankOneNonlinearAssum c).Φ = rankOneInteractionOp := by rfl

/-- **Unique solvability and energy stability of the weak time-discrete step for
`rankOneInteractionOp`** on $\Omega = (0,1)^3$ at any time $t \ge 0$. -/
theorem rankOne_existsUnique_weakTimeDiscreteStepSol (t : ℝ) (ht : 0 ≤ t)
    (n_prev : H01 3 unitCube3D) :
    ∃! n_curr : H01 3 unitCube3D,
      IsWeakTimeDiscreteStepSol (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht))
        n_prev n_curr ∧
      energyNorm (ex1StepCoeff t ht) n_curr ≤
        (ex1StepCoeff t ht).τ * energyDualNorm (ex1StepCoeff t ht) (ex1StepCoeff t ht).f +
          embeddingConst (ex1StepCoeff t ht) * ‖h01ValueL n_prev‖ :=
  existsUnique_isWeakTimeDiscreteStepSol isBounded_unitCube3D
    (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht)) n_prev

/-- **Exact residual-error identity for `rankOneInteractionOp`** on $\Omega = (0,1)^3$ at any time
$t \ge 0$. -/
theorem rankOne_residual_error_identity (t : ℝ) (ht : 0 ≤ t)
    {n_prev n_curr : H01 3 unitCube3D}
    (hn : IsWeakTimeDiscreteStepSol (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht))
      n_prev n_curr)
    (ψ : H01 3 unitCube3D) :
    energyDualNorm (ex1StepCoeff t ht)
        (residualFunctional (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht))
          n_prev ψ) ^ 2 =
      energyNorm (ex1StepCoeff t ht) (n_curr - ψ) ^ 2 +
        errorSemiMetric (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht))
          n_curr ψ :=
  residual_error_identity (ex1StepCoeff t ht) (rankOneNonlinearAssum (ex1StepCoeff t ht)) hn ψ

/-- Existence of a non-degenerate initial density $u_0 \in H_{0,+}^1(\Omega)$ on $\Omega = (0,1)^3$
supported around $x_0 = (0.2, 0.2, 0.2)$ with exact initial abundance $\int_\Omega u_0 = n_0 = 1/5$
and strictly positive Sobolev, $L^2$, and step energy norms. -/
theorem exists_ex1_positive_initial_witness :
    ∃ u₀ ∈ H01Nonneg 3 unitCube3D,
      0 < ‖u₀‖ ∧
      0 < ‖h01ValueL u₀‖ ∧
      ex1MeanFunctional u₀ = ex1InitialState.abundance ∧
      ∀ (t : ℝ) (ht : 0 ≤ t), 0 < energyNorm (ex1StepCoeff t ht) u₀ := by
  have hx₀ : ex1InitialState.meanTrait ∈ (unitCube3D : Set (Euc 3)) :=
    ex1InitialState_meanTrait_mem_unitCube3D
  obtain ⟨g, hgs, hgc, hg, hg_Icc, hgx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (unitCube3D.isOpen.mem_nhds hx₀)
  let phi : 𝓓(unitCube3D, ℝ) := ⟨g, hg, hgc, hgs⟩
  let w : H01 3 unitCube3D := h01OfTestFunction phi
  have hw_ae : ∀ᵐ x ∂domainMeasure unitCube3D, h01ValueL w x = g x :=
    h01ValueL_h01OfTestFunction_ae phi
  have hw_cone : w ∈ H01Nonneg 3 unitCube3D := by
    rw [mem_H01Nonneg_iff]
    filter_upwards [hw_ae] with y hy
    rw [hy]; exact (hg_Icc (Set.mem_range_self y)).1
  have hw_ne : w ≠ 0 := h01OfTestFunction_ne_zero (x₀ := ex1InitialState.meanTrait)
    ((show (phi : Euc 3 → ℝ) ex1InitialState.meanTrait = 1 from hgx) ▸ one_ne_zero)
  have hw_val_pos : 0 < ‖h01ValueL w‖ :=
    norm_pos_iff.mpr fun h0 => hw_ne (h01ValueL_injective (h0.trans h01ValueL.map_zero.symm))
  have hw_sq_le_mean : ‖h01ValueL w‖ ^ 2 ≤ ex1MeanFunctional w := by
    have h1 : ⟪h01ValueL w, h01ValueL w⟫_ℝ = ‖h01ValueL w‖ ^ 2 :=
      real_inner_self_eq_norm_sq (h01ValueL w)
    rw [L2.inner_def] at h1
    rw [← h1, ex1MeanFunctional_apply]
    have hint1 : Integrable (fun x => ⟪h01ValueL w x, h01ValueL w x⟫_ℝ)
        (domainMeasure unitCube3D) :=
      L2.integrable_inner (𝕜 := ℝ) (h01ValueL w) (h01ValueL w)
    have hint2 : Integrable (fun x => h01ValueL w x) (domainMeasure unitCube3D) :=
      (L2.integrable_inner (𝕜 := ℝ) unitCube3DOneL2 (h01ValueL w)).congr
        (by
          filter_upwards [unitCube3DOneL2_ae] with x hx
          rw [hx, real_inner_one_left_eq])
    refine integral_mono_ae hint1 hint2 ?_
    filter_upwards [hw_ae] with x hx
    rw [real_inner_self_eq_norm_mul_norm, hx, Real.norm_eq_abs, abs_mul_abs_self]
    have hgb : g x ∈ Set.Icc (0 : ℝ) 1 := hg_Icc (Set.mem_range_self x)
    nlinarith [hgb.1, hgb.2]
  have hw_mean_pos : 0 < ex1MeanFunctional w :=
    lt_of_lt_of_le (sq_pos_of_pos hw_val_pos) hw_sq_le_mean
  let s : ℝ := ex1InitialState.abundance / ex1MeanFunctional w
  have hs_pos : 0 < s := div_pos ex1InitialState_abundance_pos hw_mean_pos
  let u₀ : H01 3 unitCube3D := s • w
  have hu₀_ne : u₀ ≠ 0 := smul_ne_zero hs_pos.ne' hw_ne
  have hu₀_mean : ex1MeanFunctional u₀ = ex1InitialState.abundance := by
    dsimp only [u₀, s]; rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw_mean_pos.ne']
  refine ⟨u₀, smul_mem_H01Nonneg hs_pos.le hw_cone, norm_pos_iff.mpr hu₀_ne, ?_, hu₀_mean, ?_⟩
  · exact norm_pos_iff.mpr fun h0 =>
      hu₀_ne (h01ValueL_injective (h0.trans h01ValueL.map_zero.symm))
  · intro t ht
    exact energyNorm_pos_of_ne_zero (ex1StepCoeff t ht) hu₀_ne

end Papers.arxiv_2102_04746
