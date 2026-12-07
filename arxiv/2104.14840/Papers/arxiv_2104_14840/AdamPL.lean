module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhishuai Guo, Yi Xu, Wotao Yin, Rong Jin, and Tianbao Yang, "A Novel Convergence Analysis for
Algorithms of the Adam Family and Beyond", arXiv:2104.14840 (v7),
https://arxiv.org/abs/2104.14840. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2104_14840.AdamConvergenceConst
public import Papers.arxiv_2104_14840.DualSidePL

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Double-Loop Adam-Style Algorithms under the Polyak–Łojasiewicz Condition

Formalizes Section 4's double-loop Polyak–Łojasiewicz (`PL`) analysis from Guo–Xu–Yin–Jin–Yang
(`arXiv:2104.14840v7`), Algorithm 2 (`\label{alg:adam_PL}`), Theorem 3 (`\label{thm:min_PL}`),
the accompanying iteration-complexity remark, and Appendix E, under standard Lean axioms.

## Main declarations

* **Smoothness, PL reduction, and initial SEMA step**:
  `Papers.«arxiv-2104.14840».norm_grad_sq_le_two_mul_L_mul_sub`,
  `Papers.«arxiv-2104.14840».isPolyakLojasiewicz_min_one`,
  `Papers.«arxiv-2104.14840».integral_asa_gradErr_zero_eq`,
  `Papers.«arxiv-2104.14840».integral_asa_gradErr_zero_le`,
  `Papers.«arxiv-2104.14840».integral_asa_gradErr_zero_le_of_smooth`.
* **Single-stage halving (Algorithm 2 inner stage / Appendix E)**:
  `Papers.«arxiv-2104.14840».asa_pl_single_stage_halving`,
  `Papers.«arxiv-2104.14840».asa_pl_single_stage_halving_prod`,
  `Papers.«arxiv-2104.14840».asa_pl_single_stage_halving_general_mu`.
* **Algorithm 2 (Double Loop ASA), multi-stage convergence, and `Õ(1 / (μ ^ 2 * ε))` scaling**:
  `Papers.«arxiv-2104.14840».plStageEps`, `Papers.«arxiv-2104.14840».plStageGamma`,
  `Papers.«arxiv-2104.14840».plStageEta`, `Papers.«arxiv-2104.14840».plStageHorizon`,
  `Papers.«arxiv-2104.14840».doubleLoopState`, `Papers.«arxiv-2104.14840».doubleLoopX`,
  `Papers.«arxiv-2104.14840».doubleLoopV`,
  `Papers.«arxiv-2104.14840».doubleLoop_pl_stage_decay`,
  `Papers.«arxiv-2104.14840».doubleLoop_pl_convergence`,
  `Papers.«arxiv-2104.14840».pl_total_iterations_scaling`.
* **Erratum counterexample and intended-domain witness**:
  `Papers.«arxiv-2104.14840».exists_thm3_small_Tk_counterexample`,
  `Papers.«arxiv-2104.14840».exists_adamPL_witness`.

## Source correspondence

From `main.tex` (`arXiv:2104.14840v7`):

* Section 4, Algorithm 2 (`\label{alg:adam_PL}`, `lines 598–609`):
  `Papers.«arxiv-2104.14840».doubleLoopState`, `Papers.«arxiv-2104.14840».doubleLoopX`,
  `Papers.«arxiv-2104.14840».doubleLoopV`.
* Section 4, Theorem 3 (`\label{thm:min_PL}`, `lines 612–622`) and Appendix E (`lines 1002–1021`):
  `Papers.«arxiv-2104.14840».asa_pl_single_stage_halving`,
  `Papers.«arxiv-2104.14840».asa_pl_single_stage_halving_prod`,
  `Papers.«arxiv-2104.14840».doubleLoop_pl_stage_decay`,
  `Papers.«arxiv-2104.14840».doubleLoop_pl_convergence`.
* Section 4, Remark after Theorem 3 (`line 623`):
  `Papers.«arxiv-2104.14840».pl_total_iterations_scaling`.

## Formalization notes

* Theorem 3 (`\label{thm:min_PL}`, `line 615`) and Appendix E (`line 1013`) state the second branch
  of `T_k` as `1 / (6 * μ * η_k * c_l)`, which is too small to halve the function gap even on a
  noiseless strongly convex quadratic (`exists_thm3_small_Tk_counterexample`). The repaired horizon
  requires `24 / (μ * η_k * c_l) ≤ T_k + 1`.
* Theorem 3 omits Assumption 2 (`IsStochasticAdaptiveBound`), `γ_k ≤ 1`,
  `γ_k ≤ c_l / (16 * c_u * σ ^ 2 * c)`, `η_k ≤ c_l / (2 * L_F * c_u ^ 2)`, and the WLOG reduction
  `μ ≤ 1` (noted only in Appendix E `line 1014`, justified by `isPolyakLojasiewicz_min_one`), writes
  `L_f` for `L_F`, and tightens the `γ_k`, `η_k` constants by `2` to match the repaired Theorem 1
  variance bound.
* Algorithm 1 (`line 537`) returns `(x_τ, v_τ)` and Algorithm 2 (`line 604`) omits `v_{k+1}` from
  the stage output; pairing `x_τ` with `v_{τ+1}` aligns the output velocity with
  `Δ_τ = ‖v_{τ+1} - ∇F(x_τ)‖ ^ 2`, and `K` stages with `Real.log (ε₀ / ε) / Real.log 2 ≤ K`
  (base-2 logarithm) yield `E[F(x_K) - F_*] ≤ ε` and `E‖v_K - ∇F(x_K)‖ ^ 2 ≤ ε`.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2104_14840

/-! ### Smoothness gradient-gap upper bound, PL reduction, and initial SEMA error -/

section PLPreliminaries

/-- **Smoothness gradient-gap upper bound:** for any `L_F`-smooth function `F` (`0 < L_F`) bounded
below by `F_star`, evaluating the quadratic upper bound at `x - L_F⁻¹ • gradF x` yields
`‖gradF x‖ ^ 2 ≤ 2 * L_F * (F x - F_star)`. -/
theorem norm_grad_sq_le_two_mul_L_mul_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {L_F F_star : ℝ} {F : H → ℝ} {gradF : H → H}
    (hF : TauCeti.HasLipschitzGrad L_F F gradF) (hLF : 0 < L_F) (hF_min : ∀ z, F_star ≤ F z)
    (x : H) : ‖gradF x‖ ^ 2 ≤ 2 * L_F * (F x - F_star) := by
  have hq := hF.apply_le_add_inner_add_div_norm_sq x (x - L_F⁻¹ • gradF x)
  have hmin := hF_min (x - L_F⁻¹ • gradF x)
  have hdiff : x - L_F⁻¹ • gradF x - x = -(L_F⁻¹ • gradF x) := by abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hLF.le), mul_pow] at hq
  have halg : -(L_F⁻¹ * ‖gradF x‖ ^ 2) + L_F / 2 * ((L_F⁻¹) ^ 2 * ‖gradF x‖ ^ 2) =
      -(‖gradF x‖ ^ 2 / (2 * L_F)) := by field_simp [hLF.ne']; ring
  have hdiv : ‖gradF x‖ ^ 2 / (2 * L_F) ≤ F x - F_star := by linarith
  exact (div_le_iff₀ (by positivity : 0 < 2 * L_F)).mp hdiv |>.trans_eq (by ring)

/-- **WLOG `μ ≤ 1` reduction for Polyak–Łojasiewicz:** if `F` satisfies the `μ`-PL condition, then
it satisfies the `(min μ 1)`-PL condition (Appendix E, `line 1014`). -/
theorem isPolyakLojasiewicz_min_one {E : Type*} [SeminormedAddCommGroup E]
    {μ F_star : ℝ} {F : E → ℝ} {gradF : E → E}
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF) :
    TauCeti.IsPolyakLojasiewicz (min μ 1) F_star F gradF :=
  hpl.mono (lt_min hpl.pos zero_lt_one) (min_le_left μ 1)

section InitialSEMA

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {L_F σ c γ η F_star : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- **Exact initial SEMA variance identity (`t = 0`):** by conditional orthogonality of
`(1 - γ) • (v₀ - gradF x₀)` and `γ • (O 0 - gradF x₀)` given `ℱ 0`,
`E[Δ 0] = (1 - γ) ^ 2 * E‖v₀ - gradF x₀‖ ^ 2 + γ ^ 2 * E‖O 0 - gradF x₀‖ ^ 2`. -/
theorem integral_asa_gradErr_zero_eq (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hO₀_L2 : MemLp (O 0) 2 P)
    (hO₀_cond : P[O 0 | ℱ 0] =ᵐ[P] fun ω ↦ gradF (x₀ ω)) :
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P =
      (1 - γ) ^ 2 * ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P +
        γ ^ 2 * ∫ ω, ‖O 0 ω - gradF (x₀ ω)‖ ^ 2 ∂P := by
  have hg₀_meas : StronglyMeasurable[ℱ 0] (fun ω ↦ gradF (x₀ ω)) :=
    hF.continuous_grad.comp_stronglyMeasurable hx₀_meas
  have hg₀_L2 : MemLp (fun ω ↦ gradF (x₀ ω)) 2 P := memLp_grad_of_hasLipschitzGrad hF hx₀_L2
  let A : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ (1 - γ) • (v₀ ω - gradF (x₀ ω))
  let D : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ O 0 ω - gradF (x₀ ω)
  let B : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ γ • D ω
  have hA_meas : StronglyMeasurable[ℱ 0] A := (hv₀_meas.sub hg₀_meas).const_smul (1 - γ)
  have hA_L2 : MemLp A 2 P := (hv₀_L2.sub hg₀_L2).const_smul (1 - γ)
  have hD_L2 : MemLp D 2 P := hO₀_L2.sub hg₀_L2
  have hB_L2 : MemLp B 2 P := hD_L2.const_smul γ
  have hA_sq_int : Integrable (fun ω ↦ ‖A ω‖ ^ 2) P := hA_L2.integrable_norm_pow (by norm_num)
  have hB_sq_int : Integrable (fun ω ↦ ‖B ω‖ ^ 2) P := hB_L2.integrable_norm_pow (by norm_num)
  have hAD_int : Integrable (fun ω ↦ ⟪A ω, D ω⟫) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hA_L2 hD_L2)
  have h2AB_int : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫) P := by
    have hfun : (fun ω ↦ 2 * ⟪A ω, B ω⟫) = fun ω ↦ (2 * γ) * ⟪A ω, D ω⟫ := by
      ext ω; simp only [B, real_inner_smul_right]; ring
    rw [hfun]; exact hAD_int.const_mul (2 * γ)
  have hD_cond : P[D | ℱ 0] =ᵐ[P] 0 := by
    have hcond_g : P[fun ω ↦ gradF (x₀ ω) | ℱ 0] = fun ω ↦ gradF (x₀ ω) :=
      condExp_of_stronglyMeasurable (ℱ.le 0) hg₀_meas (hg₀_L2.integrable one_le_two)
    filter_upwards [condExp_sub (hO₀_L2.integrable one_le_two) (hg₀_L2.integrable one_le_two)
        (ℱ 0), hO₀_cond] with ω hsub hO
    change P[D | ℱ 0] ω = (P[O 0 | ℱ 0] - P[fun ω ↦ gradF (x₀ ω) | ℱ 0]) ω at hsub
    rw [hsub, Pi.sub_apply, hO, hcond_g, sub_self, Pi.zero_apply]
  have hcross_int : ∫ ω, 2 * ⟪A ω, B ω⟫ ∂P = 0 := by
    have hfun : (fun ω ↦ 2 * ⟪A ω, B ω⟫) = fun ω ↦ (2 * γ) * ⟪A ω, D ω⟫ := by
      ext ω; simp only [B, real_inner_smul_right]; ring
    rw [hfun, integral_const_mul, ← integral_condExp (ℱ.le 0)]
    have hpull : P[fun ω ↦ ⟪A ω, D ω⟫ | ℱ 0] =ᵐ[P] fun ω ↦ ⟪A ω, P[D | ℱ 0] ω⟫ :=
      condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hA_meas hAD_int
        (hD_L2.integrable one_le_two)
    have hzero : P[fun ω ↦ ⟪A ω, D ω⟫ | ℱ 0] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hpull, hD_cond] with ω hp hz
      rw [hp, hz, Pi.zero_apply, inner_zero_right]
    rw [integral_congr_ae hzero, integral_zero, mul_zero]
  have hsplit : (fun ω ↦ asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω) =
      fun ω ↦ (‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫) + ‖B ω‖ ^ 2 := by
    ext ω
    rw [asaGradErr_apply, asaV_succ, asaV_zero, asaX_zero]
    have hdiff : (1 - γ) • v₀ ω + (1 - (1 - γ)) • O 0 ω - gradF (x₀ ω) = A ω + B ω := by
      simp only [A, B, D, sub_sub_cancel]; module
    rw [hdiff, norm_add_sq_real]
  rw [hsplit, integral_add (f := fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫) (g := fun ω ↦ ‖B ω‖ ^ 2)
      (hA_sq_int.add h2AB_int) hB_sq_int,
    integral_add (f := fun ω ↦ ‖A ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪A ω, B ω⟫) hA_sq_int h2AB_int,
    hcross_int, add_zero]
  have hA_eq : (fun ω ↦ ‖A ω‖ ^ 2) = fun ω ↦ (1 - γ) ^ 2 * ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 := by
    ext ω; simp only [A, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hB_eq : (fun ω ↦ ‖B ω‖ ^ 2) = fun ω ↦ γ ^ 2 * ‖O 0 ω - gradF (x₀ ω)‖ ^ 2 := by
    ext ω; simp only [B, D, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hA_eq, hB_eq, integral_const_mul, integral_const_mul]

/-- **Initial SEMA error bound under affine-variance oracle:**
`E[Δ 0] ≤ (1 - γ) ^ 2 * E‖v₀ - gradF x₀‖ ^ 2 + γ ^ 2 * σ ^ 2 * (1 + c * E‖gradF x₀‖ ^ 2)`. -/
theorem integral_asa_gradErr_zero_le (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c) :
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P ≤
      (1 - γ) ^ 2 * ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P +
        γ ^ 2 * σ ^ 2 * (1 + c * ∫ ω, ‖gradF (x₀ ω)‖ ^ 2 ∂P) := by
  have heq := integral_asa_gradErr_zero_eq (γ := γ) (η := η) (s := s) hF hx₀_meas hv₀_meas hx₀_L2
    hv₀_L2 (horacle.2.2 0).1 (by simpa only [asaX_zero] using (horacle.2.2 0).2.1)
  have hvar := integral_sq_sub_le_of_isFilteredAffineVarOracle horacle (t := 0)
    (by simpa only [asaX_zero] using memLp_grad_of_hasLipschitzGrad hF hx₀_L2)
  simp only [asaX_zero] at hvar
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hvar (sq_nonneg γ)
  linarith

/-- **Initial SEMA error bound via `L_F`-smoothness (`0 ≤ γ ≤ 1`):**
`E[Δ 0] ≤ E‖v₀ - gradF x₀‖ ^ 2 + γ ^ 2 * σ ^ 2 + 2 * γ ^ 2 * σ ^ 2 * c * L_F * E[F x₀ - F_star]`. -/
theorem integral_asa_gradErr_zero_le_of_smooth (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hLF : 0 < L_F) (hF_min : ∀ z, F_star ≤ F z)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c)
    (hγ_nn : 0 ≤ γ) (hγ_le : γ ≤ 1) :
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P ≤
      ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P + γ ^ 2 * σ ^ 2 +
        2 * γ ^ 2 * σ ^ 2 * c * L_F * ∫ ω, (F (x₀ ω) - F_star) ∂P := by
  have h0 := integral_asa_gradErr_zero_le hF hx₀_meas hv₀_meas hx₀_L2 hv₀_L2 horacle
  have h1 : (1 - γ) ^ 2 * ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P := by
    have hsq : (1 - γ) ^ 2 ≤ 1 := by nlinarith
    have hnn : 0 ≤ ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    nlinarith
  have hg_int : Integrable (fun ω ↦ ‖gradF (x₀ ω)‖ ^ 2) P :=
    (memLp_grad_of_hasLipschitzGrad hF hx₀_L2).integrable_norm_pow (by norm_num)
  have hF_int : Integrable (fun ω ↦ F (x₀ ω) - F_star) P :=
    (integrable_comp_of_hasLipschitzGrad hF hx₀_L2).sub (integrable_const F_star)
  have hg_le : ∫ ω, ‖gradF (x₀ ω)‖ ^ 2 ∂P ≤ 2 * L_F * ∫ ω, (F (x₀ ω) - F_star) ∂P := by
    simpa only [integral_const_mul] using integral_mono hg_int (hF_int.const_mul (2 * L_F))
      fun ω ↦ norm_grad_sq_le_two_mul_L_mul_sub hF hLF hF_min (x₀ ω)
  have hc_nn : 0 ≤ c := horacle.2.1.le
  have hmul := mul_le_mul_of_nonneg_left hg_le
    (show 0 ≤ γ ^ 2 * σ ^ 2 * c by positivity)
  linarith

end InitialSEMA

end PLPreliminaries

/-! ### Single-stage halving theorem (Algorithm 2 inner stage / Appendix E) -/

section SingleStageHalving

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {L_F μ c_l c_u σ c γ η F_star ε_k : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {s O : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma pl_halving_term1_le {L_F μ c_l c_u σ c γ ε_k EΔ₀ T1 : ℝ}
    (hμ : 0 < μ) (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε_k) (hcl : 0 < c_l) (hcu : 0 < c_u)
    (hc : 0 < c) (hγ_pos : 0 < γ) (hT1_ge_1 : 1 ≤ T1)
    (hγ_eps : γ ≤ μ * c_l * ε_k / (48 * c_u * σ ^ 2))
    (hγ_16 : γ ≤ c_l / (16 * c_u * σ ^ 2 * c))
    (hT_left : 48 * c_u ≤ T1 * (μ * γ * c_l))
    (hT_LF : 48 * L_F ≤ μ * T1)
    (hEΔ₀_le : EΔ₀ ≤ ε_k + γ ^ 2 * σ ^ 2 + 2 * γ ^ 2 * σ ^ 2 * c * L_F * ε_k) :
    (2 * c_u * EΔ₀) / (γ * c_l * T1) ≤ (1 / 8 : ℝ) * μ * ε_k := by
  have hden_pos : 0 < γ * c_l * T1 := by positivity
  rw [div_le_iff₀ hden_pos]
  have h1a : 2 * c_u * ε_k ≤ (1 / 24 : ℝ) * μ * ε_k * (γ * c_l * T1) := by
    have hm := mul_le_mul_of_nonneg_right hT_left hε.le; linarith only [hm]
  have h1b : 2 * c_u * (γ ^ 2 * σ ^ 2) ≤ (1 / 24 : ℝ) * μ * ε_k * (γ * c_l * T1) := by
    have hge := (le_div_iff₀ (by positivity : 0 < 48 * c_u * σ ^ 2)).mp hγ_eps
    have h2 : 2 * c_u * (γ ^ 2 * σ ^ 2) ≤ (1 / 24 : ℝ) * μ * ε_k * (γ * c_l) := by
      have hm := mul_le_mul_of_nonneg_left hge hγ_pos.le; linarith only [hm]
    have hnn : 0 ≤ (1 / 24 : ℝ) * μ * ε_k * (γ * c_l) := by positivity
    have h3 : (1 / 24 : ℝ) * μ * ε_k * (γ * c_l) ≤ (1 / 24 : ℝ) * μ * ε_k * (γ * c_l * T1) := by
      nlinarith only [hnn, hT1_ge_1]
    linarith only [h2, h3]
  have h1c : 2 * c_u * (2 * γ ^ 2 * σ ^ 2 * c * L_F * ε_k) ≤
      (1 / 192 : ℝ) * μ * ε_k * (γ * c_l * T1) := by
    have hγc_16 := (le_div_iff₀ (by positivity : 0 < 16 * c_u * σ ^ 2 * c)).mp hγ_16
    have hstep1 : 4 * c_u * γ ^ 2 * σ ^ 2 * c * L_F * ε_k ≤
        (1 / 4 : ℝ) * γ * c_l * L_F * ε_k := by
      have hm := mul_le_mul_of_nonneg_right hγc_16 (show 0 ≤ γ * L_F * ε_k by positivity)
      linarith only [hm]
    have hstep2 : (1 / 4 : ℝ) * γ * c_l * L_F * ε_k ≤
        (1 / 192 : ℝ) * μ * ε_k * (γ * c_l * T1) := by
      have hm := mul_le_mul_of_nonneg_left hT_LF (show 0 ≤ γ * c_l * ε_k by positivity)
      linarith only [hm]
    linarith only [hstep1, hstep2]
  have hmul := mul_le_mul_of_nonneg_left hEΔ₀_le (show 0 ≤ 2 * c_u by positivity)
  have hnn : 0 ≤ μ * ε_k * (γ * c_l * T1) := by positivity
  linarith only [h1a, h1b, h1c, hmul, hnn]

/-- **Single-stage halving theorem for ASA under `μ`-PL (`μ ≤ 1`, Appendix E induction step):**
starting from `E[F x₀ - F_star] ≤ ε_k` and `E‖v₀ - gradF x₀‖ ^ 2 ≤ ε_k`, running constant-schedule
ASA with the repaired hyperparameters
`γ ≤ min (μ * c_l * ε_k / (48 * c_u * σ ^ 2)) (min 1 (c_l / (16 * c_u * σ ^ 2 * c)))`,
`η ≤ min (γ * √c_l / (4 * L_F * √(c_u ^ 3))) (min (1 / (2 * L_F * c_u))`
`  (c_l / (2 * L_F * c_u ^ 2)))`,
and `max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) ≤ T + 1` simultaneously halves both the
average expected suboptimality gap and the average expected squared SEMA error to `≤ ε_k / 2`. -/
theorem asa_pl_single_stage_halving (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF)
    (hμ_le : μ ≤ 1) (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε_k)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c)
    (hF₀ : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ ε_k)
    (hV₀ : ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤ ε_k)
    (hγ_pos : 0 < γ)
    (hγ_bd : γ ≤ min (μ * c_l * ε_k / (48 * c_u * σ ^ 2))
      (min 1 (c_l / (16 * c_u * σ ^ 2 * c))))
    (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))))
    {T : ℕ} (hT : max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) ≤ (T : ℝ) + 1) :
    ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P ≤ ε_k / 2) ∧
      ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P ≤ ε_k / 2) := by
  have hμ : 0 < μ := hpl.pos
  have hcl : 0 < c_l := hs_bd.1
  have hlu : c_l ≤ c_u := hs_bd.2.1
  have hcu : 0 < c_u := hcl.trans_le hlu
  have hc : 0 < c := horacle.2.1
  have hγ_eps : γ ≤ μ * c_l * ε_k / (48 * c_u * σ ^ 2) := hγ_bd.trans (min_le_left _ _)
  have hγ_one : γ ≤ 1 := (hγ_bd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hγ_16 : γ ≤ c_l / (16 * c_u * σ ^ 2 * c) :=
    (hγ_bd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hη_4 : η ≤ γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)) :=
    hη_bd.trans (min_le_left _ _)
  have hη_half : η ≤ 1 / (2 * L_F * c_u) := (hη_bd.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hη_L : η ≤ c_l / (2 * L_F * c_u ^ 2) :=
    (hη_bd.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hηL : η * L_F ≤ c_l / (2 * c_u ^ 2) := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * L_F * c_u ^ 2)).mp hη_L
    rw [le_div_iff₀ (by positivity : 0 < 2 * c_u ^ 2)]; linarith only [hmul]
  have hγc : 2 * c_u * γ * σ ^ 2 * c ≤ c_l / 4 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 16 * c_u * σ ^ 2 * c)).mp hγ_16
    have hrew : γ * (16 * c_u * σ ^ 2 * c) = 8 * (2 * c_u * γ * σ ^ 2 * c) := by ring
    linarith only [hmul, hrew, hcl]
  have hLηcu : L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 / 4 := by
    have hden : 0 < 2 * L_F * c_u := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le) ((le_div_iff₀ hden).mp hη_half) 2
    have hrew : (η * (2 * L_F * c_u)) ^ 2 = 4 * (L_F ^ 2 * η ^ 2 * c_u ^ 2) := by ring
    linarith only [hsq, hrew]
  have hη_γ : L_F ^ 2 * η ^ 2 * c_u ^ 3 / (2 * γ ^ 2) ≤ c_l / 8 := by
    have hden : 0 < 4 * L_F * Real.sqrt (c_u ^ 3) := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le) ((le_div_iff₀ hden).mp hη_4) 2
    have hrew1 : (η * (4 * L_F * Real.sqrt (c_u ^ 3))) ^ 2 = 16 * (L_F ^ 2 * η ^ 2 * c_u ^ 3) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3)]; ring
    have hrew2 : (γ * Real.sqrt c_l) ^ 2 = γ ^ 2 * c_l := by rw [mul_pow, Real.sq_sqrt hcl.le]
    have hrew3 : c_l / 8 * (2 * γ ^ 2) = γ ^ 2 * c_l / 4 := by ring
    have hnn : 0 ≤ γ ^ 2 * c_l := by positivity
    rw [div_le_iff₀ (by positivity : 0 < 2 * γ ^ 2)]; linarith only [hsq, hrew1, hrew2, hrew3, hnn]
  have hη_sq : 2 * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 := by linarith only [hLηcu]
  have hmaster := asa_const_avg_grad_sq_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2
    hs_bd horacle hpl.le_apply hF₀ hγ_pos hγ_one hη_pos hηL hγc hη_γ hη_sq T
  have hEΔ₀_raw := integral_asa_gradErr_zero_le_of_smooth hF hLF hpl.le_apply hx₀_meas hv₀_meas
    hx₀_L2 hv₀_L2 horacle hγ_pos.le hγ_one
  set EΔ₀ : ℝ := ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O 0 ω ∂P
  set avgG : ℝ := (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
    ∫ ω, ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2 ∂P
  set avgΔ : ℝ := (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
    ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P
  have hEΔ₀_le : EΔ₀ ≤ ε_k + γ ^ 2 * σ ^ 2 + 2 * γ ^ 2 * σ ^ 2 * c * L_F * ε_k := by
    have hmul := mul_le_mul_of_nonneg_left hF₀ (show 0 ≤ 2 * γ ^ 2 * σ ^ 2 * c * L_F by positivity)
    linarith only [hEΔ₀_raw, hV₀, hmul]
  have hT1_ge_1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) T]
  have hT_left : 48 * c_u ≤ ((T : ℝ) + 1) * (μ * γ * c_l) :=
    (div_le_iff₀ (by positivity : 0 < μ * γ * c_l)).mp ((le_max_left _ _).trans hT)
  have hT_right : 24 ≤ ((T : ℝ) + 1) * (μ * η * c_l) :=
    (div_le_iff₀ (by positivity : 0 < μ * η * c_l)).mp ((le_max_right _ _).trans hT)
  have hT_LF : 48 * L_F ≤ μ * ((T : ℝ) + 1) := by
    have hηcl : η * c_l ≤ 1 / (2 * L_F) := by
      have h1 : η * c_l ≤ η * c_u := mul_le_mul_of_nonneg_left hlu hη_pos.le
      have h2 := (le_div_iff₀ (by positivity : 0 < 2 * L_F * c_u)).mp hη_half
      rw [le_div_iff₀ (by positivity : 0 < 2 * L_F)]; nlinarith only [h1, h2, hLF]
    have hmul := mul_le_mul_of_nonneg_left hηcl (show 0 ≤ ((T : ℝ) + 1) * μ by positivity)
    have h1 : 24 ≤ ((T : ℝ) + 1) * μ * (1 / (2 * L_F)) := by linarith only [hT_right, hmul]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * L_F)
    have hrew : ((T : ℝ) + 1) * μ * (1 / (2 * L_F)) * (2 * L_F) = μ * ((T : ℝ) + 1) := by
      field_simp [hLF.ne']
    linarith only [h2, hrew]
  have hterm1 : (2 * c_u * EΔ₀) / (γ * c_l * ((T : ℝ) + 1)) ≤ (1 / 8 : ℝ) * μ * ε_k :=
    pl_halving_term1_le hμ hLF hσ hε hcl hcu hc hγ_pos hT1_ge_1 hγ_eps hγ_16 hT_left hT_LF hEΔ₀_le
  have hterm2 : (4 * ε_k) / (η * c_l * ((T : ℝ) + 1)) ≤ (1 / 6 : ℝ) * μ * ε_k := by
    rw [div_le_iff₀ (by positivity : 0 < η * c_l * ((T : ℝ) + 1))]
    have hm := mul_le_mul_of_nonneg_right hT_right hε.le; linarith only [hm]
  have hterm3 : 4 * γ * σ ^ 2 * (c_u / c_l) ≤ (1 / 12 : ℝ) * μ * ε_k := by
    have hge := (le_div_iff₀ (by positivity : 0 < 48 * c_u * σ ^ 2)).mp hγ_eps
    rw [show 4 * γ * σ ^ 2 * (c_u / c_l) = (4 * γ * σ ^ 2 * c_u) / c_l by ring,
      div_le_iff₀ hcl]
    linarith only [hge]
  have havgG : avgG ≤ (3 / 8 : ℝ) * μ * ε_k := by linarith only [hmaster, hterm1, hterm2, hterm3]
  have hgap : (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
      ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P ≤ ε_k / 2 := by
    have hpl_sum : 2 * μ * ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P) ≤ avgG := by
      rw [show 2 * μ * ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
          ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P) =
        (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
          (2 * μ * ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P) by
        rw [← Finset.mul_sum]; ring]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (by positivity)
      have hxt := (memLp_asaSeq (β := fun _ ↦ 1 - γ) (η := fun _ ↦ η) hx₀_L2 hv₀_L2 hs_bd hs_meas
        (fun k ↦ (horacle.2.2 k).1) t).1
      have hFt_int : Integrable (fun ω ↦ F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) -
          F_star) P := (integrable_comp_of_hasLipschitzGrad hF hxt).sub (integrable_const F_star)
      have hgt_int : Integrable (fun ω ↦
          ‖gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω)‖ ^ 2) P :=
        (memLp_grad_of_hasLipschitzGrad hF hxt).integrable_norm_pow (by norm_num)
      simpa only [integral_const_mul] using integral_mono (hFt_int.const_mul (2 * μ)) hgt_int
        fun ω ↦ hpl.two_mul_sub_le_norm_sq _
    have hle : 2 * μ * ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P) ≤
        2 * μ * (ε_k / 2) := by nlinarith only [hpl_sum, havgG, hμ, hε]
    exact le_of_mul_le_mul_left hle (by positivity)
  refine ⟨hgap, ?_⟩
  have hvar := asa_const_avg_var_le hF hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd
    horacle hγ_pos hγ_one T
  set A : ℝ := L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 + 4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2
  have havgΔ_nn : 0 ≤ avgΔ :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have havgG_nn : 0 ≤ avgG :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have h4γc : 4 * γ * σ ^ 2 * c ≤ 1 / 4 := le_of_mul_le_mul_right (by
    have h1 := (le_div_iff₀ (by positivity : 0 < 16 * c_u * σ ^ 2 * c)).mp hγ_16
    linarith only [h1, hlu]) hcu
  have hA1 : L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 ≤ 1 / 16 := by
    have hden : 0 < 4 * L_F * Real.sqrt (c_u ^ 3) := by positivity
    have hsq := pow_le_pow_left₀ (mul_nonneg hη_pos.le hden.le) ((le_div_iff₀ hden).mp hη_4) 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_u ^ 3),
      Real.sq_sqrt hcl.le] at hsq
    have h1 : (16 * (L_F ^ 2 * η ^ 2 * c_u ^ 2)) * c_u ≤ γ ^ 2 * c_u := calc
      (16 * (L_F ^ 2 * η ^ 2 * c_u ^ 2)) * c_u = η ^ 2 * (4 ^ 2 * L_F ^ 2 * c_u ^ 3) := by ring
      _ ≤ γ ^ 2 * c_l := hsq
      _ ≤ γ ^ 2 * c_u := mul_le_mul_of_nonneg_left hlu (sq_nonneg γ)
    have h2 := le_of_mul_le_mul_right h1 hcu
    rw [div_le_iff₀ (sq_pos_of_pos hγ_pos)]; linarith only [h2]
  have hA2 : 4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2 ≤ 1 / 16 := calc
    4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2
        = (4 * γ * σ ^ 2 * c) * (L_F ^ 2 * η ^ 2 * c_u ^ 2) := by ring
    _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) := mul_le_mul h4γc hLηcu (by positivity) (by norm_num)
    _ = 1 / 16 := by norm_num
  have h2A : 2 * A ≤ 1 / 4 := by
    have hA_eq : A = L_F ^ 2 * η ^ 2 * c_u ^ 2 / γ ^ 2 +
        4 * γ * σ ^ 2 * c * L_F ^ 2 * η ^ 2 * c_u ^ 2 := rfl
    linarith only [hA_eq, hA1, hA2]
  have hv1 : EΔ₀ / (γ * ((T : ℝ) + 1)) ≤ (1 / 16 : ℝ) * ε_k := by
    have hEΔ₀_nn : 0 ≤ EΔ₀ := integral_nonneg fun _ ↦ sq_nonneg _
    have h1 : EΔ₀ / (γ * ((T : ℝ) + 1)) ≤
        (1 / 2 : ℝ) * ((2 * c_u * EΔ₀) / (γ * c_l * ((T : ℝ) + 1))) := by
      rw [show (1 / 2 : ℝ) * ((2 * c_u * EΔ₀) / (γ * c_l * ((T : ℝ) + 1))) =
        (c_u * EΔ₀) / (γ * c_l * ((T : ℝ) + 1)) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hle : EΔ₀ * c_l ≤ EΔ₀ * c_u := mul_le_mul_of_nonneg_left hlu hEΔ₀_nn
      have hpos : 0 < γ * ((T : ℝ) + 1) := by positivity
      nlinarith only [hle, hpos]
    nlinarith only [h1, hterm1, hμ_le, hε]
  have hv2 : 2 * γ * σ ^ 2 ≤ (1 / 24 : ℝ) * ε_k := by
    have h1 : 2 * γ * σ ^ 2 ≤ (1 / 2 : ℝ) * (4 * γ * σ ^ 2 * (c_u / c_l)) := by
      have hratio : (1 : ℝ) ≤ c_u / c_l := (one_le_div hcl).mpr hlu
      have hnn : 0 ≤ 2 * γ * σ ^ 2 := by positivity
      nlinarith only [hratio, hnn]
    nlinarith only [h1, hterm3, hμ_le, hε]
  have hv3 : (4 * γ * σ ^ 2 * c + 2 * A) * avgG ≤ (3 / 16 : ℝ) * ε_k := by
    have h1 : (4 * γ * σ ^ 2 * c + 2 * A) * avgG ≤ (1 / 2 : ℝ) * ((3 / 8 : ℝ) * μ * ε_k) :=
      mul_le_mul (by linarith only [h4γc, h2A]) havgG havgG_nn (by norm_num)
    nlinarith only [h1, hμ_le, hε]
  have h34 : (3 / 4 : ℝ) * avgΔ ≤ (1 - 2 * A) * avgΔ :=
    mul_le_mul_of_nonneg_right (by linarith only [h2A]) havgΔ_nn
  change (1 - 2 * A) * avgΔ ≤ EΔ₀ / (γ * ((T : ℝ) + 1)) + 2 * γ * σ ^ 2 +
      (4 * γ * σ ^ 2 * c + 2 * A) * avgG at hvar
  change avgΔ ≤ ε_k / 2; linarith only [h34, hvar, hv1, hv2, hv3, hε]

/-- **Product-measure single-stage halving theorem:** drawing `τ` uniformly from `Fin (T + 1)`
under `P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) _)` and returning
`(x_out, v_out) = (asaX ... τ, asaV ... (τ + 1))` halves both `E[F x_out - F_star]` and
`E‖v_out - gradF x_out‖ ^ 2` to `≤ ε_k / 2`. -/
theorem asa_pl_single_stage_halving_prod (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF)
    (hμ_le : μ ≤ 1) (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε_k)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c)
    (hF₀ : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ ε_k)
    (hV₀ : ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤ ε_k)
    (hγ_pos : 0 < γ)
    (hγ_bd : γ ≤ min (μ * c_l * ε_k / (48 * c_u * σ ^ 2))
      (min 1 (c_l / (16 * c_u * σ ^ 2 * c))))
    (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))))
    {T : ℕ} (hT : max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) ≤ (T : ℝ) + 1) :
    let P_out := P.prod (ProbabilityTheory.uniformFinMeasure (T + 1) (Nat.le_add_left 1 T))
    let x_out : Ω × Fin (T + 1) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O p.2 p.1
    let v_out : Ω × Fin (T + 1) → EuclideanSpace ℝ (Fin d) :=
      fun p ↦ asaV x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O ((p.2 : ℕ) + 1) p.1
    (∫ p, (F (x_out p) - F_star) ∂P_out ≤ ε_k / 2) ∧
      (∫ p, ‖v_out p - gradF (x_out p)‖ ^ 2 ∂P_out ≤ ε_k / 2) := by
  have havg := asa_pl_single_stage_halving hF hpl hμ_le hLF hσ hε hx₀_meas hv₀_meas hs_meas
    hO_meas hx₀_L2 hv₀_L2 hs_bd horacle hF₀ hV₀ hγ_pos hγ_bd hη_pos hη_bd hT
  have hF_int : ∀ t < T + 1,
      Integrable (fun ω ↦ F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) P :=
    fun t _ ↦ (integrable_comp_of_hasLipschitzGrad hF
      (memLp_asaSeq hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t).1).sub
      (integrable_const F_star)
  have hΔ_int : ∀ t < T + 1,
      Integrable (fun ω ↦ asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) P :=
    fun t _ ↦
      have hX := (memLp_asaSeq hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) t).1
      ((memLp_asaSeq hx₀_L2 hv₀_L2 hs_bd hs_meas (fun k ↦ (horacle.2.2 k).1) (t + 1)).2.sub
        (memLp_grad_of_hasLipschitzGrad hF hX)).integrable_norm_pow (by norm_num)
  have hprod_F := ProbabilityTheory.integral_prod_uniformFinMeasure (P := P) (N := T + 1)
    (Nat.le_add_left 1 T) hF_int
  have hprod_Δ := ProbabilityTheory.integral_prod_uniformFinMeasure (P := P) (N := T + 1)
    (Nat.le_add_left 1 T) hΔ_int
  rw [Nat.cast_add, Nat.cast_one, ← one_div] at hprod_F hprod_Δ
  exact ⟨hprod_F.le.trans havg.1, hprod_Δ.le.trans havg.2⟩

/-- **General `μ > 0` single-stage halving corollary:** removing `μ ≤ 1` via
`isPolyakLojasiewicz_min_one` (using `μ' = min μ 1`). -/
theorem asa_pl_single_stage_halving_general_mu (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF)
    (hLF : 0 < L_F) (hσ : 0 < σ) (hε : 0 < ε_k)
    (hx₀_meas : StronglyMeasurable[ℱ 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0] v₀)
    (hs_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (s t))
    (hO_meas : ∀ t, StronglyMeasurable[ℱ (t + 1)] (O t))
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P) (hs_bd : IsStochasticAdaptiveBound s c_l c_u)
    (horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O) O σ c)
    (hF₀ : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ ε_k)
    (hV₀ : ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤ ε_k)
    (hγ_pos : 0 < γ)
    (hγ_bd : γ ≤ min (min μ 1 * c_l * ε_k / (48 * c_u * σ ^ 2))
      (min 1 (c_l / (16 * c_u * σ ^ 2 * c))))
    (hη_pos : 0 < η)
    (hη_bd : η ≤ min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
      (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))))
    {T : ℕ} (hT : max (48 * c_u / (min μ 1 * γ * c_l)) (24 / (min μ 1 * η * c_l)) ≤ (T : ℝ) + 1) :
    ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω) - F_star) ∂P ≤ ε_k / 2) ∧
      ((1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, asaGradErr gradF x₀ v₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) s O t ω ∂P ≤ ε_k / 2) :=
  asa_pl_single_stage_halving hF (isPolyakLojasiewicz_min_one hpl) (min_le_right μ 1) hLF hσ hε
    hx₀_meas hv₀_meas hs_meas hO_meas hx₀_L2 hv₀_L2 hs_bd horacle hF₀ hV₀ hγ_pos hγ_bd hη_pos
    hη_bd hT

end SingleStageHalving

/-! ### Algorithm 2 (Double Loop ASA), Theorem 3, and `Õ(1 / (μ ^ 2 * ε))` scaling -/

section DoubleLoopPL

/-- Geometric target accuracy schedule `plStageEps ε₀ k = ε₀ / 2 ^ k` for stage `k` of
Algorithm 2. -/
def plStageEps (ε₀ : ℝ) (k : ℕ) : ℝ := ε₀ / (2 : ℝ) ^ k

/-- Defining formula for `Papers.«arxiv-2104.14840».plStageEps`. -/
theorem plStageEps_def (ε₀ : ℝ) (k : ℕ) : plStageEps ε₀ k = ε₀ / (2 : ℝ) ^ k := rfl

/-- Evaluation of `plStageEps` at `k = 0`. -/
@[simp, grind =]
theorem plStageEps_zero (ε₀ : ℝ) : plStageEps ε₀ 0 = ε₀ := by simp [plStageEps]

/-- Halving recurrence for `plStageEps`: `plStageEps ε₀ (k + 1) = plStageEps ε₀ k / 2`. -/
theorem plStageEps_succ (ε₀ : ℝ) (k : ℕ) : plStageEps ε₀ (k + 1) = plStageEps ε₀ k / 2 := by
  simp only [plStageEps, pow_succ]; ring

/-- Positivity of `plStageEps ε₀ k` when `0 < ε₀`. -/
theorem plStageEps_pos {ε₀ : ℝ} (hε₀ : 0 < ε₀) (k : ℕ) : 0 < plStageEps ε₀ k := by
  rw [plStageEps_def]; positivity

/-- Canonical repaired momentum-rate schedule `γ_k` for stage `k` of Algorithm 2. -/
def plStageGamma (μ c_l c_u σ c ε_k : ℝ) : ℝ :=
  min (μ * c_l * ε_k / (48 * c_u * σ ^ 2)) (min 1 (c_l / (16 * c_u * σ ^ 2 * c)))

/-- Defining formula for `Papers.«arxiv-2104.14840».plStageGamma`. -/
theorem plStageGamma_def (μ c_l c_u σ c ε_k : ℝ) :
    plStageGamma μ c_l c_u σ c ε_k =
      min (μ * c_l * ε_k / (48 * c_u * σ ^ 2)) (min 1 (c_l / (16 * c_u * σ ^ 2 * c))) := rfl

/-- Positivity of `plStageGamma` under positive problem constants. -/
theorem plStageGamma_pos {μ c_l c_u σ c ε_k : ℝ} (hμ : 0 < μ) (hcl : 0 < c_l) (hcu : 0 < c_u)
    (hσ : 0 < σ) (hc : 0 < c) (hε : 0 < ε_k) : 0 < plStageGamma μ c_l c_u σ c ε_k := by
  rw [plStageGamma_def]; exact lt_min (by positivity) (lt_min one_pos (by positivity))

/-- Canonical repaired step-size schedule `η_k` for stage `k` of Algorithm 2. -/
def plStageEta (L_F c_l c_u γ : ℝ) : ℝ :=
  min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
    (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2)))

/-- Defining formula for `Papers.«arxiv-2104.14840».plStageEta`. -/
theorem plStageEta_def (L_F c_l c_u γ : ℝ) :
    plStageEta L_F c_l c_u γ =
      min (γ * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
        (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))) := rfl

/-- Positivity of `plStageEta` under positive problem constants and `0 < γ`. -/
theorem plStageEta_pos {L_F c_l c_u γ : ℝ} (hLF : 0 < L_F) (hcl : 0 < c_l) (hcu : 0 < c_u)
    (hγ : 0 < γ) : 0 < plStageEta L_F c_l c_u γ := by
  rw [plStageEta_def]; exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

/-- Canonical repaired stage horizon `T_k = ⌈max (48 c_u / (μ γ c_l)) (24 / (μ η c_l))⌉₊`. -/
def plStageHorizon (μ c_l c_u γ η : ℝ) : ℕ :=
  Nat.ceil (max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)))

/-- Defining formula for `Papers.«arxiv-2104.14840».plStageHorizon`. -/
theorem plStageHorizon_def (μ c_l c_u γ η : ℝ) :
    plStageHorizon μ c_l c_u γ η =
      Nat.ceil (max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l))) := rfl

/-- `plStageHorizon` satisfies the stage-horizon lower bound required by
`asa_pl_single_stage_halving`. -/
theorem le_plStageHorizon_add_one (μ c_l c_u γ η : ℝ) :
    max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) ≤
      (plStageHorizon μ c_l c_u γ η : ℝ) + 1 := by
  rw [plStageHorizon_def]; linarith [Nat.le_ceil (max (48 * c_u / (μ * γ * c_l))
    (24 / (μ * η * c_l)))]

/-- Upper bound on `(plStageHorizon μ c_l c_u γ η : ℝ) + 1` under positive constants. -/
theorem plStageHorizon_add_one_le {μ c_l c_u γ η : ℝ} (hμ : 0 < μ) (hcl : 0 < c_l) (hcu : 0 < c_u)
    (hγ : 0 < γ) :
    (plStageHorizon μ c_l c_u γ η : ℝ) + 1 ≤
      max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) + 2 := by
  rw [plStageHorizon_def]
  have hnn : 0 ≤ max (48 * c_u / (μ * γ * c_l)) (24 / (μ * η * c_l)) :=
    le_max_of_le_left (by positivity)
  linarith [Nat.ceil_lt_add_one hnn]

section Algorithm2

variable {Ω : Type*} {d : ℕ} (x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)) (γ η : ℕ → ℝ)
  (s O : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)) {T : ℕ → ℕ} (τ : ∀ k : ℕ, Ω → Fin (T k + 1))

/-- **Algorithm 2 (Double Loop ASA) stage state `(x_k, v_k)`:** starting from `(x₀, v₀)`, stage
`k` executes Algorithm 1 (`asaSeq`) with constant hyperparameters `(1 - γ k, η k)` and outputs
`(asaX ... (τ k ω) ω, asaV ... (τ k ω + 1) ω)`. -/
def doubleLoopState : ℕ → Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
  | 0, ω => (x₀ ω, v₀ ω)
  | k + 1, ω =>
      let prev := doubleLoopState k
      (asaX (fun ω' ↦ (prev ω').1) (fun ω' ↦ (prev ω').2) (fun _ ↦ 1 - γ k) (fun _ ↦ η k)
          (s k) (O k) (τ k ω) ω,
        asaV (fun ω' ↦ (prev ω').1) (fun ω' ↦ (prev ω').2) (fun _ ↦ 1 - γ k) (fun _ ↦ η k)
          (s k) (O k) ((τ k ω : ℕ) + 1) ω)

/-- Defining recurrence for `Papers.«arxiv-2104.14840».doubleLoopState`. -/
theorem doubleLoopState_def (k : ℕ) (ω : Ω) :
    doubleLoopState x₀ v₀ γ η s O τ k ω =
      Nat.casesOn k (x₀ ω, v₀ ω) fun j ↦
        let prev := doubleLoopState x₀ v₀ γ η s O τ j
        (asaX (fun ω' ↦ (prev ω').1) (fun ω' ↦ (prev ω').2) (fun _ ↦ 1 - γ j) (fun _ ↦ η j)
            (s j) (O j) (τ j ω) ω,
          asaV (fun ω' ↦ (prev ω').1) (fun ω' ↦ (prev ω').2) (fun _ ↦ 1 - γ j) (fun _ ↦ η j)
            (s j) (O j) ((τ j ω : ℕ) + 1) ω) := by cases k <;> rfl

/-- Initial state `(x₀ ω, v₀ ω)` of `doubleLoopState`. -/
@[simp, grind =]
theorem doubleLoopState_zero (ω : Ω) : doubleLoopState x₀ v₀ γ η s O τ 0 ω = (x₀ ω, v₀ ω) := rfl

/-- Stage-`k` iterate `x_k ω` of Algorithm 2 (Double Loop ASA). -/
def doubleLoopX (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (doubleLoopState x₀ v₀ γ η s O τ k ω).1

/-- Defining formula for `Papers.«arxiv-2104.14840».doubleLoopX`. -/
theorem doubleLoopX_def (k : ℕ) (ω : Ω) :
    doubleLoopX x₀ v₀ γ η s O τ k ω = (doubleLoopState x₀ v₀ γ η s O τ k ω).1 := rfl

/-- Initial iterate `doubleLoopX ... 0 ω = x₀ ω`. -/
@[simp, grind =]
theorem doubleLoopX_zero (ω : Ω) : doubleLoopX x₀ v₀ γ η s O τ 0 ω = x₀ ω := rfl

/-- Stage-`k` momentum velocity `v_k ω` of Algorithm 2 (Double Loop ASA). -/
def doubleLoopV (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  (doubleLoopState x₀ v₀ γ η s O τ k ω).2

/-- Defining formula for `Papers.«arxiv-2104.14840».doubleLoopV`. -/
theorem doubleLoopV_def (k : ℕ) (ω : Ω) :
    doubleLoopV x₀ v₀ γ η s O τ k ω = (doubleLoopState x₀ v₀ γ η s O τ k ω).2 := rfl

/-- Initial velocity `doubleLoopV ... 0 ω = v₀ ω`. -/
@[simp, grind =]
theorem doubleLoopV_zero (ω : Ω) : doubleLoopV x₀ v₀ γ η s O τ 0 ω = v₀ ω := rfl

/-- Stage transition for `doubleLoopX`. -/
theorem doubleLoopX_succ (k : ℕ) (ω : Ω) :
    doubleLoopX x₀ v₀ γ η s O τ (k + 1) ω =
      asaX (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
        (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) (τ k ω) ω := rfl

/-- Stage transition for `doubleLoopV`. -/
theorem doubleLoopV_succ (k : ℕ) (ω : Ω) :
    doubleLoopV x₀ v₀ γ η s O τ (k + 1) ω =
      asaV (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
        (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) ((τ k ω : ℕ) + 1) ω := rfl

end Algorithm2

section MultiStageTheorem3

private lemma memLp_stopped_fin {Ω E : Type*} {m : MeasurableSpace Ω} [NormedAddCommGroup E]
    {P : Measure Ω} {N : ℕ} {R : Ω → Fin N} {f : ℕ → Ω → E}
    (hR : Measurable R) (hf : ∀ t < N, MemLp (f t) 2 P) :
    MemLp (fun ω ↦ f (R ω) ω) 2 P := by
  have hsum : (fun ω ↦ f (R ω) ω) = fun ω ↦ ∑ t : Fin N, (R ⁻¹' {t}).indicator (f t) ω := by
    ext ω; rw [Finset.sum_eq_single (R ω)]
    · simp
    · intro t _ ht; simp [Set.indicator, ht.symm]
    · intro h; exact absurd (Finset.mem_univ (R ω)) h
  rw [hsum]
  exact memLp_finsetSum Finset.univ fun t _ ↦
    (hf t t.isLt).indicator (hR (measurableSet_singleton t)).nullMeasurableSet

private lemma stronglyMeasurable_stopped_fin {Ω E : Type*} {m' : MeasurableSpace Ω}
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    {N : ℕ} {R : Ω → Fin N} {f : ℕ → Ω → E}
    (hR : Measurable[m'] R) (hf : ∀ t < N, StronglyMeasurable[m'] (f t)) :
    StronglyMeasurable[m'] (fun ω ↦ f (R ω) ω) := by
  have hsum : (fun ω ↦ f (R ω) ω) = ∑ t : Fin N, (R ⁻¹' {t}).indicator (f t) := by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (R ω)]
    · simp
    · intro t _ ht; simp [Set.indicator, ht.symm]
    · intro h; exact absurd (Finset.mem_univ (R ω)) h
  rw [hsum]
  let _ : MeasurableSpace Ω := m'
  exact Finset.stronglyMeasurable_sum (Finset.univ : Finset (Fin N)) fun t _ ↦
    (hf t t.isLt).indicator (hR (measurableSet_singleton t))

variable {Ω : Type*} {m : MeasurableSpace Ω} {d : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {L_F μ c_l c_u σ c F_star ε₀ ε : ℝ}
  {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)} {γ η : ℕ → ℝ}
  {s O : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d)} {T : ℕ → ℕ}
  {τ : ∀ k : ℕ, Ω → Fin (T k + 1)} {ℱ : ℕ → Filtration ℕ m}

/-- **Stagewise geometric decay of Algorithm 2 (Theorem 3 induction):** under `L_F`-smoothness,
`μ`-PL (`μ ≤ 1`), stagewise `IsStochasticAdaptiveBound`, `IsFilteredAffineVarOracle`, repaired
stage hyperparameters `(γ k, η k, T k)`, filtration continuity `ℱ k (T k + 1) ≤ ℱ (k + 1) 0`, and
uniform independent stage-stopping indices `τ k : Ω → Fin (T k + 1)`, every stage `k ≤ K` obeys
`E[F (x_k) - F_star] ≤ ε₀ / 2 ^ k` and `E‖v_k - gradF (x_k)‖ ^ 2 ≤ ε₀ / 2 ^ k`. -/
theorem doubleLoop_pl_stage_decay {K : ℕ} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF)
    (hμ_le : μ ≤ 1) (hLF : 0 < L_F) (hσ : 0 < σ) (hε₀ : 0 < ε₀)
    (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0 0] v₀)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P)
    (hF₀ : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ ε₀)
    (hV₀ : ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤ ε₀)
    (hs_meas : ∀ k < K, ∀ t, StronglyMeasurable[ℱ k (t + 1)] (s k t))
    (hO_meas : ∀ k < K, ∀ t, StronglyMeasurable[ℱ k (t + 1)] (O k t))
    (hs_bd : ∀ k < K, IsStochasticAdaptiveBound (s k) c_l c_u)
    (horacle : ∀ k < K, IsFilteredAffineVarOracle P (ℱ k) gradF
      (asaX (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
        (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k)) (O k) σ c)
    (hℱ_step : ∀ k < K, ℱ k (T k + 1) ≤ ℱ (k + 1) 0)
    (hτ_meas : ∀ k < K, Measurable[ℱ (k + 1) 0] (τ k))
    (hτ_unif : ∀ k < K, ∀ j : Fin (T k + 1),
      P {ω | τ k ω = j} = ENNReal.ofReal (((T k : ℝ) + 1)⁻¹))
    (hτ_indep : ∀ k < K, ∀ t : Fin (T k + 1),
      ProbabilityTheory.IndepFun (τ k) (fun ω ↦
        (asaX (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
            (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) t ω,
         asaV (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
            (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) ((t : ℕ) + 1) ω)) P)
    (hγ_pos : ∀ k < K, 0 < γ k)
    (hγ_bd : ∀ k < K, γ k ≤ plStageGamma μ c_l c_u σ c (plStageEps ε₀ k))
    (hη_pos : ∀ k < K, 0 < η k)
    (hη_bd : ∀ k < K, η k ≤ plStageEta L_F c_l c_u (γ k))
    (hT : ∀ k < K, max (48 * c_u / (μ * γ k * c_l)) (24 / (μ * η k * c_l)) ≤ (T k : ℝ) + 1) :
    ∀ k ≤ K,
      (∫ ω, (F (doubleLoopX x₀ v₀ γ η s O τ k ω) - F_star) ∂P ≤ plStageEps ε₀ k) ∧
        (∫ ω, ‖doubleLoopV x₀ v₀ γ η s O τ k ω -
            gradF (doubleLoopX x₀ v₀ γ η s O τ k ω)‖ ^ 2 ∂P ≤ plStageEps ε₀ k) := by
  suffices hinv : ∀ k ≤ K,
      StronglyMeasurable[ℱ k 0] (doubleLoopX x₀ v₀ γ η s O τ k) ∧
        StronglyMeasurable[ℱ k 0] (doubleLoopV x₀ v₀ γ η s O τ k) ∧
        MemLp (doubleLoopX x₀ v₀ γ η s O τ k) 2 P ∧
        MemLp (doubleLoopV x₀ v₀ γ η s O τ k) 2 P ∧
        (∫ ω, (F (doubleLoopX x₀ v₀ γ η s O τ k ω) - F_star) ∂P ≤ plStageEps ε₀ k) ∧
        (∫ ω, ‖doubleLoopV x₀ v₀ γ η s O τ k ω -
            gradF (doubleLoopX x₀ v₀ γ η s O τ k ω)‖ ^ 2 ∂P ≤ plStageEps ε₀ k) by
    intro k hk; exact ⟨(hinv k hk).2.2.2.2.1, (hinv k hk).2.2.2.2.2⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨hx₀_meas, hv₀_meas, hx₀_L2, hv₀_L2, by simpa using hF₀, by simpa using hV₀⟩
  | succ k ih =>
    intro hk1
    have hk : k < K := Nat.lt_of_succ_le hk1
    obtain ⟨hxk_m, hvk_m, hxk_L2, hvk_L2, hFk, hVk⟩ := ih hk.le
    let xk := doubleLoopX x₀ v₀ γ η s O τ k
    let vk := doubleLoopV x₀ v₀ γ η s O τ k
    let Xk := asaX xk vk (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k)
    let Vk := asaV xk vk (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k)
    have hO_L2 : ∀ t, MemLp (O k t) 2 P := fun t ↦ ((horacle k hk).2.2 t).1
    have hτ_m_amb : Measurable (τ k) := (hτ_meas k hk).mono ((ℱ (k + 1)).le 0) le_rfl
    have hXk_m : ∀ t < T k + 1, StronglyMeasurable[ℱ (k + 1) 0] (Xk t) := fun t ht ↦
      ((stronglyMeasurable_asaSeq hxk_m hvk_m (hs_meas k hk) (hO_meas k hk) t).1).mono
        ((ℱ k).mono (by omega : t ≤ T k + 1) |>.trans (hℱ_step k hk))
    have hVk_m : ∀ t < T k + 1, StronglyMeasurable[ℱ (k + 1) 0] (Vk (t + 1)) := fun t ht ↦
      ((stronglyMeasurable_asaSeq hxk_m hvk_m (hs_meas k hk) (hO_meas k hk) (t + 1)).2).mono
        ((ℱ k).mono (by omega : t + 1 ≤ T k + 1) |>.trans (hℱ_step k hk))
    have hXk_L2 : ∀ t < T k + 1, MemLp (Xk t) 2 P := fun t _ ↦
      (memLp_asaSeq hxk_L2 hvk_L2 (hs_bd k hk) (hs_meas k hk) hO_L2 t).1
    have hVk_L2 : ∀ t < T k + 1, MemLp (Vk (t + 1)) 2 P := fun t _ ↦
      (memLp_asaSeq hxk_L2 hvk_L2 (hs_bd k hk) (hs_meas k hk) hO_L2 (t + 1)).2
    have hxk1_m : StronglyMeasurable[ℱ (k + 1) 0] (doubleLoopX x₀ v₀ γ η s O τ (k + 1)) :=
      stronglyMeasurable_stopped_fin (hτ_meas k hk) hXk_m
    have hvk1_m : StronglyMeasurable[ℱ (k + 1) 0] (doubleLoopV x₀ v₀ γ η s O τ (k + 1)) :=
      stronglyMeasurable_stopped_fin (hτ_meas k hk) hVk_m
    have hxk1_L2 : MemLp (doubleLoopX x₀ v₀ γ η s O τ (k + 1)) 2 P :=
      memLp_stopped_fin hτ_m_amb hXk_L2
    have hvk1_L2 : MemLp (doubleLoopV x₀ v₀ γ η s O τ (k + 1)) 2 P :=
      memLp_stopped_fin hτ_m_amb hVk_L2
    have hstage := asa_pl_single_stage_halving hF hpl hμ_le hLF hσ (plStageEps_pos hε₀ k)
      hxk_m hvk_m (hs_meas k hk) (hO_meas k hk) hxk_L2 hvk_L2 (hs_bd k hk) (horacle k hk)
      hFk hVk (hγ_pos k hk) (hγ_bd k hk) (hη_pos k hk) (hη_bd k hk) (hT k hk)
    have hmeas_gap : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        F p.1 - F_star) := ((hF.continuous.comp continuous_fst).sub continuous_const).measurable
    have hmeas_err : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.2 - gradF p.1‖ ^ 2) :=
      ((continuous_snd.sub (hF.continuous_grad.comp continuous_fst)).norm.pow 2).measurable
    have hF_eq : ∫ ω, (F (doubleLoopX x₀ v₀ γ η s O τ (k + 1) ω) - F_star) ∂P =
        (1 / ((T k : ℝ) + 1)) * ∑ t ∈ Finset.range (T k + 1), ∫ ω, (F (Xk t ω) - F_star) ∂P := by
      have hstop := ProbabilityTheory.integral_stopping_eq_weighted_avg (P := P) (N := T k + 1)
        (R := τ k) (p := fun _ ↦ ((T k : ℝ) + 1)⁻¹)
        (V := fun t ω ↦ F (Xk t ω) - F_star) hτ_m_amb (fun _ _ ↦ by positivity) (hτ_unif k hk)
        (fun t ht ↦ (integrable_comp_of_hasLipschitzGrad hF (hXk_L2 t ht)).sub
          (integrable_const F_star))
        (fun t ↦ (hτ_indep k hk t).comp measurable_id hmeas_gap)
      rw [← Finset.mul_sum, ← one_div] at hstop
      exact hstop
    have hV_eq : ∫ ω, ‖doubleLoopV x₀ v₀ γ η s O τ (k + 1) ω -
          gradF (doubleLoopX x₀ v₀ γ η s O τ (k + 1) ω)‖ ^ 2 ∂P =
        (1 / ((T k : ℝ) + 1)) * ∑ t ∈ Finset.range (T k + 1),
          ∫ ω, asaGradErr gradF xk vk (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) t ω ∂P := by
      have hstop := ProbabilityTheory.integral_stopping_eq_weighted_avg (P := P) (N := T k + 1)
        (R := τ k) (p := fun _ ↦ ((T k : ℝ) + 1)⁻¹)
        (V := fun t ω ↦ asaGradErr gradF xk vk (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) t ω)
        hτ_m_amb (fun _ _ ↦ by positivity) (hτ_unif k hk)
        (fun t ht ↦ ((hVk_L2 t ht).sub
          (memLp_grad_of_hasLipschitzGrad hF (hXk_L2 t ht))).integrable_norm_pow (by norm_num))
        (fun t ↦ (hτ_indep k hk t).comp measurable_id hmeas_err)
      rw [← Finset.mul_sum, ← one_div] at hstop
      exact hstop
    rw [plStageEps_succ]
    exact ⟨hxk1_m, hvk1_m, hxk1_L2, hvk1_L2, hF_eq.le.trans hstage.1, hV_eq.le.trans hstage.2⟩

/-- **Theorem 3 (`\label{thm:min_PL}`): Double-Loop ASA convergence under `μ`-PL (`μ ≤ 1`):**
after `K` stages with `Real.log (ε₀ / ε) / Real.log 2 ≤ K`, Algorithm 2 produces `(x_K, v_K)`
satisfying `E[F x_K - F_star] ≤ ε` and `E‖v_K - gradF x_K‖ ^ 2 ≤ ε`. -/
theorem doubleLoop_pl_convergence {K : ℕ} (hF : TauCeti.HasLipschitzGrad L_F F gradF)
    (hpl : TauCeti.IsPolyakLojasiewicz μ F_star F gradF)
    (hμ_le : μ ≤ 1) (hLF : 0 < L_F) (hσ : 0 < σ) (hε₀ : 0 < ε₀) (hε : 0 < ε)
    (hK : Real.log (ε₀ / ε) / Real.log 2 ≤ K)
    (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀) (hv₀_meas : StronglyMeasurable[ℱ 0 0] v₀)
    (hx₀_L2 : MemLp x₀ 2 P) (hv₀_L2 : MemLp v₀ 2 P)
    (hF₀ : ∫ ω, (F (x₀ ω) - F_star) ∂P ≤ ε₀)
    (hV₀ : ∫ ω, ‖v₀ ω - gradF (x₀ ω)‖ ^ 2 ∂P ≤ ε₀)
    (hs_meas : ∀ k < K, ∀ t, StronglyMeasurable[ℱ k (t + 1)] (s k t))
    (hO_meas : ∀ k < K, ∀ t, StronglyMeasurable[ℱ k (t + 1)] (O k t))
    (hs_bd : ∀ k < K, IsStochasticAdaptiveBound (s k) c_l c_u)
    (horacle : ∀ k < K, IsFilteredAffineVarOracle P (ℱ k) gradF
      (asaX (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
        (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k)) (O k) σ c)
    (hℱ_step : ∀ k < K, ℱ k (T k + 1) ≤ ℱ (k + 1) 0)
    (hτ_meas : ∀ k < K, Measurable[ℱ (k + 1) 0] (τ k))
    (hτ_unif : ∀ k < K, ∀ j : Fin (T k + 1),
      P {ω | τ k ω = j} = ENNReal.ofReal (((T k : ℝ) + 1)⁻¹))
    (hτ_indep : ∀ k < K, ∀ t : Fin (T k + 1),
      ProbabilityTheory.IndepFun (τ k) (fun ω ↦
        (asaX (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
            (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) t ω,
         asaV (doubleLoopX x₀ v₀ γ η s O τ k) (doubleLoopV x₀ v₀ γ η s O τ k)
            (fun _ ↦ 1 - γ k) (fun _ ↦ η k) (s k) (O k) ((t : ℕ) + 1) ω)) P)
    (hγ_pos : ∀ k < K, 0 < γ k)
    (hγ_bd : ∀ k < K, γ k ≤ plStageGamma μ c_l c_u σ c (plStageEps ε₀ k))
    (hη_pos : ∀ k < K, 0 < η k)
    (hη_bd : ∀ k < K, η k ≤ plStageEta L_F c_l c_u (γ k))
    (hT : ∀ k < K, max (48 * c_u / (μ * γ k * c_l)) (24 / (μ * η k * c_l)) ≤ (T k : ℝ) + 1) :
    (∫ ω, (F (doubleLoopX x₀ v₀ γ η s O τ K ω) - F_star) ∂P ≤ ε) ∧
      (∫ ω, ‖doubleLoopV x₀ v₀ γ η s O τ K ω -
          gradF (doubleLoopX x₀ v₀ γ η s O τ K ω)‖ ^ 2 ∂P ≤ ε) := by
  have hdec := doubleLoop_pl_stage_decay hF hpl hμ_le hLF hσ hε₀ hx₀_meas hv₀_meas hx₀_L2 hv₀_L2
    hF₀ hV₀ hs_meas hO_meas hs_bd horacle hℱ_step hτ_meas hτ_unif hτ_indep hγ_pos hγ_bd hη_pos
    hη_bd hT K le_rfl
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Real.log (ε₀ / ε) ≤ Real.log ((2 : ℝ) ^ K) := by
    rw [Real.log_pow]; exact (div_le_iff₀ hlog2).mp hK
  have hexp : ε₀ / ε ≤ (2 : ℝ) ^ K := by
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (div_pos hε₀ hε), Real.exp_log (by positivity)] at this
  have hεK : plStageEps ε₀ K ≤ ε := by
    rw [plStageEps_def, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp hexp; linarith
  exact ⟨hdec.1.trans hεK, hdec.2.trans hεK⟩

end MultiStageTheorem3

section ComplexityScaling

private lemma inv_min_le_add {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (min a b)⁻¹ ≤ a⁻¹ + b⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; linarith [inv_pos.mpr hb]
  · rw [min_eq_right h]; linarith [inv_pos.mpr ha]

private lemma sum_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- **Remark after Theorem 3 (`line 623`): `Õ(1 / (μ ^ 2 * ε))` total iteration complexity.**
With `K = ⌈log₂(ε₀ / ε)⌉₊` and the canonical schedule `(plStageEps, plStageGamma, plStageEta,
plStageHorizon)`, we obtain `plStageEps ε₀ K ≤ ε` and total iteration count
`∑ k < K, (T_k + 1) ≤ C₁ / (μ ^ 2 * ε) + C₂ * K`, where `C₁` is independent of `(μ, ε, ε₀, K)`
and `C₂ = O(1 / μ)` is independent of `(ε, ε₀, K)` with `K ≤ log₂(ε₀ / ε) + 1`. -/
theorem pl_total_iterations_scaling {μ L_F σ c c_l c_u ε₀ ε : ℝ}
    (hμ : 0 < μ) (hLF : 0 < L_F) (hσ : 0 < σ) (hc : 0 < c) (hcl : 0 < c_l) (hcu : 0 < c_u)
    (hε : 0 < ε) (hε_le : ε ≤ ε₀) :
    let K : ℕ := Nat.ceil (Real.log (ε₀ / ε) / Real.log 2)
    let γ : ℕ → ℝ := fun k ↦ plStageGamma μ c_l c_u σ c (plStageEps ε₀ k)
    let η : ℕ → ℝ := fun k ↦ plStageEta L_F c_l c_u (γ k)
    let T : ℕ → ℕ := fun k ↦ plStageHorizon μ c_l c_u (γ k) (η k)
    let C₁ : ℝ := 2 * (2304 * c_u ^ 2 * σ ^ 2 / c_l ^ 2 +
      4608 * L_F * Real.sqrt (c_u ^ 3) * c_u * σ ^ 2 / (c_l ^ 2 * Real.sqrt c_l))
    let C₂ : ℝ := (48 * c_u / (μ * c_l) +
      96 * L_F * Real.sqrt (c_u ^ 3) / (μ * c_l * Real.sqrt c_l)) *
        (1 + 16 * c_u * σ ^ 2 * c / c_l) +
      48 * L_F * c_u / (μ * c_l) * (1 + c_u / c_l) + 2
    plStageEps ε₀ K ≤ ε ∧
      (∑ k ∈ Finset.range K, ((T k : ℝ) + 1) ≤ C₁ / (μ ^ 2 * ε) + C₂ * (K : ℝ)) ∧
      (K : ℝ) ≤ Real.log (ε₀ / ε) / Real.log 2 + 1 := by
  intro K γ η T C₁ C₂
  have hε₀ : 0 < ε₀ := hε.trans_le hε_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog_nn : 0 ≤ Real.log (ε₀ / ε) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hε).mpr hε_le)) hlog2.le
  have hK_ge : Real.log (ε₀ / ε) / Real.log 2 ≤ K := Nat.le_ceil _
  have hK_le : (K : ℝ) ≤ Real.log (ε₀ / ε) / Real.log 2 + 1 := (Nat.ceil_lt_add_one hlog_nn).le
  have hεK : plStageEps ε₀ K ≤ ε := by
    have hlog : Real.log (ε₀ / ε) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [Real.log_pow]; exact (div_le_iff₀ hlog2).mp hK_ge
    have hexp : ε₀ / ε ≤ (2 : ℝ) ^ K := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (div_pos hε₀ hε), Real.exp_log (by positivity)] at this
    rw [plStageEps_def, div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ hε).mp hexp; linarith
  have h2K_le : (2 : ℝ) ^ K ≤ 2 * (ε₀ / ε) := by
    have hlog : Real.log ((2 : ℝ) ^ K) ≤ Real.log (2 * (ε₀ / ε)) := by
      rw [Real.log_pow, Real.log_mul two_ne_zero (div_pos hε₀ hε).ne']
      have := (le_div_iff₀ hlog2).mp (by linarith : (K : ℝ) - 1 ≤ Real.log (ε₀ / ε) / Real.log 2)
      linarith
    have := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
  let A₀ : ℝ := 2304 * c_u ^ 2 * σ ^ 2 / c_l ^ 2 +
    4608 * L_F * Real.sqrt (c_u ^ 3) * c_u * σ ^ 2 / (c_l ^ 2 * Real.sqrt c_l)
  have hstage_le : ∀ k, ((T k : ℝ) + 1) ≤ A₀ / (μ ^ 2 * plStageEps ε₀ k) + C₂ := fun k ↦ by
    have hεk : 0 < plStageEps ε₀ k := plStageEps_pos hε₀ k
    have hγk : 0 < γ k := plStageGamma_pos hμ hcl hcu hσ hc hεk
    have hηk : 0 < η k := plStageEta_pos hLF hcl hcu hγk
    have hinv_γ : (γ k)⁻¹ ≤ 48 * c_u * σ ^ 2 / (μ * c_l * plStageEps ε₀ k) +
        (1 + 16 * c_u * σ ^ 2 * c / c_l) := by
      have h1 := inv_min_le_add (a := μ * c_l * plStageEps ε₀ k / (48 * c_u * σ ^ 2))
        (b := min 1 (c_l / (16 * c_u * σ ^ 2 * c))) (by positivity)
        (lt_min one_pos (by positivity))
      have h2 := inv_min_le_add (a := (1 : ℝ)) (b := c_l / (16 * c_u * σ ^ 2 * c))
        one_pos (by positivity)
      simp only [inv_div, inv_one] at h1 h2
      change (min (μ * c_l * plStageEps ε₀ k / (48 * c_u * σ ^ 2))
        (min 1 (c_l / (16 * c_u * σ ^ 2 * c))))⁻¹ ≤ _
      linarith
    have hinv_η : (η k)⁻¹ ≤ 4 * L_F * Real.sqrt (c_u ^ 3) / (Real.sqrt c_l) * (γ k)⁻¹ +
        (2 * L_F * c_u + 2 * L_F * c_u ^ 2 / c_l) := by
      have h1 := inv_min_le_add (a := γ k * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
        (b := min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))) (by positivity)
        (lt_min (by positivity) (by positivity))
      have h2 := inv_min_le_add (a := 1 / (2 * L_F * c_u)) (b := c_l / (2 * L_F * c_u ^ 2))
        (by positivity) (by positivity)
      simp only [inv_div] at h1 h2
      have heq1 : 4 * L_F * Real.sqrt (c_u ^ 3) / (γ k * Real.sqrt c_l) =
          4 * L_F * Real.sqrt (c_u ^ 3) / Real.sqrt c_l * (γ k)⁻¹ := by
        field_simp [hγk.ne', (Real.sqrt_pos.mpr hcl).ne']
      have heq2 : 2 * L_F * c_u / 1 = 2 * L_F * c_u := div_one _
      change (min (γ k * Real.sqrt c_l / (4 * L_F * Real.sqrt (c_u ^ 3)))
        (min (1 / (2 * L_F * c_u)) (c_l / (2 * L_F * c_u ^ 2))))⁻¹ ≤ _
      linarith
    have hT_le : ((T k : ℝ) + 1) ≤ 48 * c_u / (μ * γ k * c_l) + 24 / (μ * η k * c_l) + 2 := by
      have hceil := plStageHorizon_add_one_le (η := η k) hμ hcl hcu hγk
      have hmax : max (48 * c_u / (μ * γ k * c_l)) (24 / (μ * η k * c_l)) ≤
          48 * c_u / (μ * γ k * c_l) + 24 / (μ * η k * c_l) :=
        max_le (by linarith [show 0 ≤ 24 / (μ * η k * c_l) by positivity])
          (by linarith [show 0 ≤ 48 * c_u / (μ * γ k * c_l) by positivity])
      linarith
    have hb1 : 48 * c_u / (μ * γ k * c_l) ≤
        2304 * c_u ^ 2 * σ ^ 2 / c_l ^ 2 / (μ ^ 2 * plStageEps ε₀ k) +
          48 * c_u / (μ * c_l) * (1 + 16 * c_u * σ ^ 2 * c / c_l) := by
      have hrew : 48 * c_u / (μ * γ k * c_l) = 48 * c_u / (μ * c_l) * (γ k)⁻¹ := by
        field_simp [hμ.ne', hγk.ne', hcl.ne']
      rw [hrew]
      refine (mul_le_mul_of_nonneg_left hinv_γ (by positivity)).trans_eq ?_
      field_simp [hμ.ne', hcl.ne', hεk.ne']; ring
    have hb2 : 24 / (μ * η k * c_l) ≤
        4608 * L_F * Real.sqrt (c_u ^ 3) * c_u * σ ^ 2 / (c_l ^ 2 * Real.sqrt c_l) /
            (μ ^ 2 * plStageEps ε₀ k) +
          96 * L_F * Real.sqrt (c_u ^ 3) / (μ * c_l * Real.sqrt c_l) *
            (1 + 16 * c_u * σ ^ 2 * c / c_l) +
          48 * L_F * c_u / (μ * c_l) * (1 + c_u / c_l) := by
      have hrew : 24 / (μ * η k * c_l) = 24 / (μ * c_l) * (η k)⁻¹ := by
        field_simp [hμ.ne', hηk.ne', hcl.ne']
      rw [hrew]
      have hm1 := mul_le_mul_of_nonneg_left hinv_η (by positivity : 0 ≤ 24 / (μ * c_l))
      have hm2 := mul_le_mul_of_nonneg_left hinv_γ
        (by positivity : 0 ≤ 24 / (μ * c_l) * (4 * L_F * Real.sqrt (c_u ^ 3) / Real.sqrt c_l))
      refine hm1.trans ((by linarith :
        24 / (μ * c_l) * (4 * L_F * Real.sqrt (c_u ^ 3) / Real.sqrt c_l * (γ k)⁻¹ +
          (2 * L_F * c_u + 2 * L_F * c_u ^ 2 / c_l)) ≤
        24 / (μ * c_l) * (4 * L_F * Real.sqrt (c_u ^ 3) / Real.sqrt c_l) *
          (48 * c_u * σ ^ 2 / (μ * c_l * plStageEps ε₀ k) + (1 + 16 * c_u * σ ^ 2 * c / c_l)) +
        24 / (μ * c_l) * (2 * L_F * c_u + 2 * L_F * c_u ^ 2 / c_l)).trans_eq ?_)
      field_simp [hμ.ne', hcl.ne', (Real.sqrt_pos.mpr hcl).ne', hεk.ne']; ring
    have hsplit : A₀ / (μ ^ 2 * plStageEps ε₀ k) =
        2304 * c_u ^ 2 * σ ^ 2 / c_l ^ 2 / (μ ^ 2 * plStageEps ε₀ k) +
          4608 * L_F * Real.sqrt (c_u ^ 3) * c_u * σ ^ 2 / (c_l ^ 2 * Real.sqrt c_l) /
            (μ ^ 2 * plStageEps ε₀ k) := by dsimp only [A₀]; ring
    dsimp only [C₂] at *; linarith
  have hsum : ∑ k ∈ Finset.range K, ((T k : ℝ) + 1) ≤ C₁ / (μ ^ 2 * ε) + C₂ * (K : ℝ) := by
    have hgeom : ∑ k ∈ Finset.range K, A₀ / (μ ^ 2 * plStageEps ε₀ k) =
        (A₀ / (μ ^ 2 * ε₀)) * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [plStageEps_def]; field_simp [hμ.ne', hε₀.ne']
    have hA₀_nn : 0 ≤ A₀ := by dsimp only [A₀]; positivity
    have h2 : (A₀ / (μ ^ 2 * ε₀)) * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k ≤ C₁ / (μ ^ 2 * ε) := by
      calc (A₀ / (μ ^ 2 * ε₀)) * ∑ k ∈ Finset.range K, (2 : ℝ) ^ k
          ≤ (A₀ / (μ ^ 2 * ε₀)) * (2 : ℝ) ^ K :=
            mul_le_mul_of_nonneg_left (sum_two_pow_le K) (by positivity)
        _ ≤ (A₀ / (μ ^ 2 * ε₀)) * (2 * (ε₀ / ε)) :=
            mul_le_mul_of_nonneg_left h2K_le (by positivity)
        _ = C₁ / (μ ^ 2 * ε) := by
            dsimp only [C₁, A₀]; field_simp [hμ.ne', hε₀.ne', hε.ne']
    calc ∑ k ∈ Finset.range K, ((T k : ℝ) + 1)
        ≤ ∑ k ∈ Finset.range K, (A₀ / (μ ^ 2 * plStageEps ε₀ k) + C₂) :=
          Finset.sum_le_sum fun k _ ↦ hstage_le k
      _ = (∑ k ∈ Finset.range K, A₀ / (μ ^ 2 * plStageEps ε₀ k)) + C₂ * (K : ℝ) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
      _ ≤ C₁ / (μ ^ 2 * ε) + C₂ * (K : ℝ) := by rw [hgeom]; linarith
  exact ⟨hεK, hsum, hK_le⟩

end ComplexityScaling

end DoubleLoopPL

/-! ### Erratum counterexample and intended-domain witness -/

section CounterexampleAndWitness

private lemma hasLipschitzGrad_diagQuad_fin2 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    TauCeti.HasLipschitzGrad (max a b)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (a * x 0 ^ 2 + b * x 1 ^ 2) / 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![a * x 0, b * x 1]) := by
  set L : ℝ := max a b
  have hL : 0 ≤ L := le_max_of_le_left ha
  have haL : a ≤ L := le_max_left a b
  have hbL : b ≤ L := le_max_right a b
  refine ⟨hL, fun x ↦ ?_, fun x y ↦ ?_⟩
  · rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds x (div_pos hε (by linarith : 0 < L + 1))] with y hy
    have hdist : ‖y - x‖ < ε / (L + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have hrem : (a * y 0 ^ 2 + b * y 1 ^ 2) / 2 - (a * x 0 ^ 2 + b * x 1 ^ 2) / 2 -
        innerSL ℝ (WithLp.toLp 2 ![a * x 0, b * x 1]) (y - x) =
        (a * (y 0 - x 0) ^ 2 + b * (y 1 - x 1) ^ 2) / 2 := by
      rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, RCLike.inner_apply, conj_trivial, PiLp.sub_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hsq : ‖y - x‖ ^ 2 = (y 0 - x 0) ^ 2 + (y 1 - x 1) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
    have hle1 : (a * (y 0 - x 0) ^ 2 + b * (y 1 - x 1) ^ 2) / 2 ≤ (L + 1) * ‖y - x‖ ^ 2 := by
      nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]
    have hle2 : (L + 1) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
      have h1 : (L + 1) * ‖y - x‖ < ε := (lt_div_iff₀' (by linarith)).mp hdist
      nlinarith [norm_nonneg (y - x)]
    rw [hrem, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith only [hle1, hle2]
  · dsimp only
    have hsq : ‖WithLp.toLp 2 ![a * x 0, b * x 1] - WithLp.toLp 2 ![a * y 0, b * y 1]‖ ^ 2 ≤
        (L * ‖x - y‖) ^ 2 := by
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      have ha2 : a ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ ha haL 2
      have hb2 : b ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hb hbL 2
      have h1 : (a * x 0 - a * y 0) ^ 2 = a ^ 2 * (x 0 - y 0) ^ 2 := by ring
      have h2 : (b * x 1 - b * y 1) ^ 2 = b ^ 2 * (x 1 - y 1) ^ 2 := by ring
      rw [h1, h2]; nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]
    have hLxy : 0 ≤ L * ‖x - y‖ := mul_nonneg hL (norm_nonneg _)
    nlinarith [norm_nonneg (WithLp.toLp 2 ![a * x 0, b * x 1] - WithLp.toLp 2 ![a * y 0, b * y 1]),
      hLxy, hsq]

private lemma hasLipschitzGrad_half_sq_fin2 :
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id := by
  have h := hasLipschitzGrad_diagQuad_fin2 (a := 1) (b := 1) zero_le_one zero_le_one
  rw [max_self] at h
  have hf : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (1 * x 0 ^ 2 + 1 * x 1 ^ 2) / 2) =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2 := by
    ext x; rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![1 * x 0, 1 * x 1]) = id := by
    ext x i; fin_cases i <;> simp
  rwa [hf, hg] at h

private lemma isPolyakLojasiewicz_half_sq_fin2 :
    TauCeti.IsPolyakLojasiewicz (1 : ℝ) 0 (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2 / 2) id :=
  TauCeti.isPolyakLojasiewicz_iff.mpr ⟨zero_lt_one, fun x ↦ ⟨by positivity, by
    simp only [sub_zero, id_eq]; linarith⟩⟩

private def topFiltration {Ω : Type*} (m : MeasurableSpace Ω) : Filtration ℕ m where
  seq := fun _ ↦ m
  mono' := fun _ _ _ ↦ le_rfl
  le' := fun _ ↦ le_rfl

private def ceSmallTkAB (γ η : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | t + 1 =>
      let p := ceSmallTkAB γ η t
      let b' := (1 - γ) * p.2 + γ * p.1
      (p.1 - η * b', b')

/-- **Erratum counterexample for Theorem 3 (`\label{thm:min_PL}`, `line 615`):** the source states
`η_k = min (γ_k √c_l / (2 L_F √(c_u ^ 3))) (1 / (√2 L_F c_u))` and the second horizon branch as
`1 / (6 * μ * η_k * c_l)`. On the anisotropic noiseless 2D quadratic
`F(x) = (x 0 ^ 2 + 1000 * x 1 ^ 2) / 2` (`L_F = 1000`, `μ = 1`, `F_star = 0`) with `c_l = c_u = 1`,
`σ = 1`, `c = 1`, `ε_k = 1 / 2`, `γ = 1 / 100`, exact Theorem 3 step size
`η = min (γ * √1 / (2 * 1000 * √(1 ^ 3))) (1 / (√2 * 1000 * 1)) = 1 / 200000`, and exact
`T = ⌈max (48 / γ) (1 / (6 * μ * η * c_l))⌉ = 33334`, every printed Theorem 3 hypothesis holds
while the average suboptimality gap strictly exceeds `ε_k / 2 = 1 / 4`. -/
theorem exists_thm3_small_Tk_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun x ↦ (x 0 ^ 2 + 1000 * x 1 ^ 2) / 2
    let gradF : E → E := fun x ↦ WithLp.toLp 2 ![x 0, 1000 * x 1]
    let x₀ : E := WithLp.toLp 2 ![1, 0]
    let γ : ℝ := 1 / 100
    let η : ℝ := 1 / 200000
    let T : ℕ := 33334
    let P : Measure Unit := Measure.dirac ()
    ∃ (O : ℕ → Unit → E) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit)),
      TauCeti.HasLipschitzGrad 1000 F gradF ∧
      TauCeti.IsPolyakLojasiewicz 1 0 F gradF ∧
      IsStochasticAdaptiveBound (fun t (_ : Unit) ↦ shbScaling (d := 2) t) 1 1 ∧
      IsFilteredAffineVarOracle P ℱ gradF
        (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
          (fun t _ ↦ shbScaling (d := 2) t) O) O 1 1 ∧
      (∀ t, O t () = gradF (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
        (fun t _ ↦ shbScaling (d := 2) t) O t ())) ∧
      (∫ ω, (F ((fun _ ↦ x₀) ω) - 0) ∂P ≤ (1 / 2 : ℝ)) ∧
      (∫ _, ‖x₀ - gradF x₀‖ ^ 2 ∂P ≤ (1 / 2 : ℝ)) ∧
      γ ≤ 1 * 1 * (1 / 2 : ℝ) / (24 * 1 * 1 ^ 2) ∧
      γ ≤ plStageGamma 1 1 1 1 1 (1 / 2) ∧
      η = min (γ * Real.sqrt 1 / (2 * 1000 * Real.sqrt (1 ^ 3)))
        (1 / (Real.sqrt 2 * 1000 * 1)) ∧
      T = Nat.ceil (max (48 * 1 / (1 * γ * 1)) (1 / (6 * 1 * η * 1))) ∧
      max (48 * 1 / (1 * γ * 1)) (1 / (6 * 1 * η * 1)) ≤ (T : ℝ) ∧
      ((1 / 2 : ℝ) / 2 < (1 / ((T : ℝ) + 1)) * ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
          (fun t _ ↦ shbScaling (d := 2) t) O t ω) - 0) ∂P) := by
  intro E F gradF x₀ γ η T P
  let ℱ := topFiltration (inferInstance : MeasurableSpace Unit)
  let O : ℕ → Unit → E := fun t _ ↦ (ceSmallTkAB γ η t).1 • x₀
  have hLip : TauCeti.HasLipschitzGrad 1000 F gradF := by
    have h := hasLipschitzGrad_diagQuad_fin2 (a := 1) (b := 1000) zero_le_one (by norm_num)
    rw [show max (1 : ℝ) 1000 = 1000 by norm_num] at h; simpa only [one_mul] using h
  have hPL : TauCeti.IsPolyakLojasiewicz 1 0 F gradF :=
    TauCeti.isPolyakLojasiewicz_iff.mpr ⟨zero_lt_one, fun x ↦ ⟨by positivity, by
      rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [Fin.isValue, gradF, Matrix.cons_val_zero, Matrix.cons_val_one, F]
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩⟩
  have hgrad_smul : ∀ a : ℝ, gradF (a • x₀) = a • x₀ := fun a ↦ by
    ext i; fin_cases i
    · rfl
    · change 1000 * (a * 0) = a * 0; ring
  have hab_bounds : ∀ t ≤ T, (1 - (t : ℝ) * η ≤ (ceSmallTkAB γ η t).1 ∧ (ceSmallTkAB γ η t).1 ≤ 1) ∧
      (0 ≤ (ceSmallTkAB γ η t).2 ∧ (ceSmallTkAB γ η t).2 ≤ 1) := by
    intro t ht
    induction t with
    | zero => exact ⟨⟨by simp [ceSmallTkAB], by simp [ceSmallTkAB]⟩,
        ⟨by simp [ceSmallTkAB], by simp [ceSmallTkAB]⟩⟩
    | succ k ih =>
      obtain ⟨⟨ha_lo, ha_hi⟩, ⟨hb_lo, hb_hi⟩⟩ := ih (Nat.le_of_succ_le ht)
      have hk_le : (k : ℝ) ≤ 33334 := by exact_mod_cast (Nat.le_of_succ_le ht : k ≤ T)
      have ha_nn : 0 ≤ (ceSmallTkAB γ η k).1 := by dsimp only [η] at ha_lo; linarith
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [ceSmallTkAB] <;>
        (try push_cast) <;> dsimp only [γ, η] at * <;> nlinarith
  have htraj : ∀ t, asaSeq (d := 2) x₀ x₀ (fun _ ↦ 1 - γ) (fun _ ↦ η) (shbScaling (d := 2))
      (fun k ↦ O k ()) t = ((ceSmallTkAB γ η t).1 • x₀, (ceSmallTkAB γ η t).2 • x₀) := by
    intro t; induction t with
    | zero => simp [ceSmallTkAB, asaSeq_zero]
    | succ k ih =>
      have hhad : ∀ v : E, hadamard (shbScaling (d := 2) k) v = v := fun v ↦ by
        ext i; simp [hadamard_apply, shbScaling_apply]
      rw [asaSeq_succ, ih]; dsimp only; rw [hhad]
      have hv_eq : (1 - γ) • ((ceSmallTkAB γ η k).2 • x₀) + (1 - (1 - γ)) • O k () =
          (ceSmallTkAB γ η (k + 1)).2 • x₀ := by
        simp only [O, ceSmallTkAB, sub_sub_cancel, smul_smul, ← add_smul]
      rw [hv_eq]; exact Prod.ext (by simp only [ceSmallTkAB, smul_smul, ← sub_smul]) rfl
  have hO_eq : ∀ t, O t () = gradF (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
      (fun t _ ↦ shbScaling (d := 2) t) O t ()) := fun t ↦ by
    rw [asaX_def, htraj t, hgrad_smul]
  have hF_eval : ∀ t ≤ T, (8 / 25 : ℝ) ≤
      F (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
        (fun t _ ↦ shbScaling (d := 2) t) O t ()) := fun t ht ↦ by
    rw [asaX_def, htraj t]
    have ha_lo := (hab_bounds t ht).1.1
    have ht_le : (t : ℝ) ≤ 33334 := by exact_mod_cast ht
    have h45 : (4 / 5 : ℝ) ≤ (ceSmallTkAB γ η t).1 := by dsimp only [η] at ha_lo; linarith
    change (8 / 25 : ℝ) ≤ (((ceSmallTkAB γ η t).1 * 1) ^ 2 +
      1000 * ((ceSmallTkAB γ η t).1 * 0) ^ 2) / 2
    nlinarith
  have horacle : IsFilteredAffineVarOracle P ℱ gradF
      (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
        (fun t _ ↦ shbScaling (d := 2) t) O) O 1 1 := by
    refine ⟨zero_le_one, zero_lt_one, fun t ↦ ?_⟩
    have hO_eq_fun : O t = fun ω ↦ gradF (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ)
        (fun _ ↦ η) (fun t _ ↦ shbScaling (d := 2) t) O t ω) := by
      ext ω : 1; cases ω; exact hO_eq t
    refine ⟨memLp_const _, ?_, ?_⟩
    · change P[fun _ ↦ (ceSmallTkAB γ η t).1 • x₀ | inferInstance] =ᵐ[P] _
      rw [condExp_const le_rfl]; exact EventuallyEq.of_eq hO_eq_fun
    · change P[fun ω ↦ ‖O t ω - gradF (asaX _ _ _ _ _ _ t ω)‖ ^ 2 | inferInstance] ≤ᵐ[P] _
      have h0 : (fun ω ↦ ‖O t ω - gradF (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ)
          (fun _ ↦ η) (fun t _ ↦ shbScaling (d := 2) t) O t ω)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
        ext ω; rw [congrFun hO_eq_fun ω, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0, condExp_const le_rfl]; exact Eventually.of_forall fun _ ↦ by positivity
  have hη_eq : η = min (γ * Real.sqrt 1 / (2 * 1000 * Real.sqrt (1 ^ 3)))
      (1 / (Real.sqrt 2 * 1000 * 1)) := by
    have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlt : γ * Real.sqrt 1 / (2 * 1000 * Real.sqrt (1 ^ 3)) ≤
        1 / (Real.sqrt 2 * 1000 * 1) := by
      simp only [Real.sqrt_one, one_pow, mul_one, γ]
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    rw [min_eq_left hlt]; simp [γ, η]; norm_num
  have hT_eq : T = Nat.ceil (max (48 * 1 / (1 * γ * 1)) (1 / (6 * 1 * η * 1))) := by
    symm; rw [Nat.ceil_eq_iff (by decide)]; dsimp only [γ, η, T]; norm_num
  refine ⟨O, ℱ, hLip, hPL, ⟨zero_lt_one, le_rfl, fun t _ i ↦ by simp [shbScaling_apply]⟩,
    horacle, hO_eq, by simp [P, F, x₀],
    by have hgx : gradF x₀ = x₀ := by simpa using hgrad_smul 1
       simp [P, hgx],
    by dsimp only [γ]; norm_num, by rw [plStageGamma_def]; dsimp only [γ]; norm_num,
    hη_eq, hT_eq, by dsimp only [γ, η, T]; norm_num, ?_⟩
  have hsum_lb : ((T : ℝ) + 1) * (8 / 25 : ℝ) ≤ ∑ t ∈ Finset.range (T + 1),
      ∫ ω, (F (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
        (fun t _ ↦ shbScaling (d := 2) t) O t ω) - 0) ∂P := by
    have h1 : ∑ t ∈ Finset.range (T + 1), (8 / 25 : ℝ) ≤ ∑ t ∈ Finset.range (T + 1),
        ∫ ω, (F (asaX (fun _ ↦ x₀) (fun _ ↦ x₀) (fun _ ↦ 1 - γ) (fun _ ↦ η)
          (fun t _ ↦ shbScaling (d := 2) t) O t ω) - 0) ∂P :=
      Finset.sum_le_sum fun t ht ↦ by
        simp only [P, integral_dirac, sub_zero]
        exact hF_eval t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      using h1
  have hTpos : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hm := mul_le_mul_of_nonneg_left hsum_lb (by positivity : 0 ≤ 1 / ((T : ℝ) + 1))
  rw [show 1 / ((T : ℝ) + 1) * (((T : ℝ) + 1) * (8 / 25 : ℝ)) = 8 / 25 by
    field_simp [hTpos.ne']] at hm
  linarith

private lemma hasLipschitzGrad_aniso_fin2 :
    TauCeti.HasLipschitzGrad (2 : ℝ)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + 2 * x 1 ^ 2) / 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, 2 * x 1]) := by
  have h := hasLipschitzGrad_diagQuad_fin2 (a := 1) (b := 2) zero_le_one (by norm_num)
  rw [show max (1 : ℝ) 2 = 2 by norm_num] at h
  simpa only [one_mul] using h

private lemma isPolyakLojasiewicz_aniso_fin2 :
    TauCeti.IsPolyakLojasiewicz (1 : ℝ) 0
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0 ^ 2 + 2 * x 1 ^ 2) / 2)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![x 0, 2 * x 1]) :=
  TauCeti.isPolyakLojasiewicz_iff.mpr ⟨zero_lt_one, fun x ↦ ⟨by positivity, by
    rw [sub_zero, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩⟩

private def witPLTraj (γ₀ η₀ : ℝ) : ℕ → Fin 2 →
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0, _ => (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![1, 2])
  | t + 1, a =>
      let p := witPLTraj γ₀ η₀ t a
      let gradF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
        fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
      let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![if a = 0 then (1 : ℝ) else -1, 0]
      let g := if t = 0 then gradF p.1 + ξ else gradF p.1
      let vNext := (1 - γ₀) • p.2 + γ₀ • g
      (p.1 - η₀ • hadamard (WithLp.toLp 2 ![(1 / 2 : ℝ), 1]) vNext, vNext)

/-- **Concrete 2D intended-domain witness for `AdamPL`:** on `EuclideanSpace ℝ (Fin 2)` with the
anisotropic strongly convex quadratic `F(x) = (x₀ ^ 2 + 2 * x₁ ^ 2) / 2` (`μ = 1`, `L_F = 2`),
non-unit adaptive scaling `s = !₂[1 / 2, 1]` (`c_l = 1 / 2`, `c_u = 1`), and genuine Rademacher
gradient noise on `Fin 2 × Fin (T₀ + 1)`, all hypotheses and conclusions of
`doubleLoop_pl_convergence` (for `K = 1`, `ε₀ = 2`, `ε = 1`) and `pl_total_iterations_scaling`
hold jointly. -/
theorem exists_adamPL_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let F : E → ℝ := fun x ↦ (x 0 ^ 2 + 2 * x 1 ^ 2) / 2
    let gradF : E → E := fun x ↦ WithLp.toLp 2 ![x 0, 2 * x 1]
    let γ₀ : ℝ := plStageGamma 1 (1 / 2) 1 1 1 2
    let η₀ : ℝ := plStageEta 2 (1 / 2) 1 γ₀
    let T₀ : ℕ := plStageHorizon 1 (1 / 2) 1 γ₀ η₀
    let Ω := Fin 2 × Fin (T₀ + 1)
    let μ₂ := ProbabilityTheory.uniformFinMeasure 2 (by omega)
    let μT := ProbabilityTheory.uniformFinMeasure (T₀ + 1) (Nat.le_add_left 1 T₀)
    let P : Measure Ω := μ₂.prod μT
    ∃ (x₀ v₀ : Ω → E) (s O : ℕ → ℕ → Ω → E) (τ : ℕ → Ω → Fin (T₀ + 1)),
      TauCeti.HasLipschitzGrad 2 F gradF ∧ TauCeti.IsPolyakLojasiewicz 1 0 F gradF ∧
      s 0 0 (0, ⟨0, Nat.succ_pos _⟩) ≠ shbScaling (d := 2) 0 ∧
      O 0 0 (0, ⟨0, Nat.succ_pos _⟩) ≠ O 0 0 (1, ⟨0, Nat.succ_pos _⟩) ∧
      (∫ ω, (F (doubleLoopX x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O (T := fun _ ↦ T₀) τ 1 ω) - 0)
        ∂P ≤ 1) ∧
      (∫ ω, ‖doubleLoopV x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O (T := fun _ ↦ T₀) τ 1 ω -
          gradF (doubleLoopX x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O (T := fun _ ↦ T₀) τ 1 ω)‖ ^ 2
        ∂P ≤ 1) := by
  intro E F gradF γ₀ η₀ T₀ Ω μ₂ μT P
  let x₀ : Ω → E := fun _ ↦ WithLp.toLp 2 ![1, 1]
  let v₀ : Ω → E := fun _ ↦ WithLp.toLp 2 ![1, 2]
  let s₀ : E := WithLp.toLp 2 ![(1 / 2 : ℝ), 1]
  let s : ℕ → ℕ → Ω → E := fun _ _ _ ↦ s₀
  let ξ : Fin 2 → E := fun a ↦ WithLp.toLp 2 ![if a = 0 then (1 : ℝ) else -1, 0]
  let O' : ℕ → ℕ → Ω → E := fun _ t ω ↦
    if t = 0 then gradF (witPLTraj γ₀ η₀ 0 ω.1).1 + ξ ω.1 else gradF (witPLTraj γ₀ η₀ t ω.1).1
  let τ : ℕ → Ω → Fin (T₀ + 1) := fun _ ω ↦ ω.2
  have htraj_eq : ∀ t ω, asaSeq (d := 2) (x₀ ω) (v₀ ω) (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀)
      (fun k ↦ s 0 k ω) (fun k ↦ O' 0 k ω) t = witPLTraj γ₀ η₀ t ω.1 := by
    intro t ω; induction t with
    | zero => rfl
    | succ k ih =>
      rw [asaSeq_succ, ih]; cases k with
      | zero => simp only [witPLTraj, O', s, s₀, gradF, ξ, sub_sub_cancel, ↓reduceIte]
      | succ m =>
        simp only [witPLTraj, O', s, s₀, gradF, ξ, sub_sub_cancel, Nat.succ_ne_zero, ↓reduceIte]
  let mΩ : MeasurableSpace Ω := Prod.instMeasurableSpace
  let mFst : MeasurableSpace Ω := MeasurableSpace.comap Prod.fst inferInstance
  have hmFst_le : mFst ≤ mΩ := measurable_fst.comap_le
  let ℱ₀ : Filtration ℕ mΩ :=
    { seq := fun t ↦ if t = 0 then ⊥ else mFst
      mono' := fun i j hij ↦ by
        dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
      le' := fun t ↦ by
        by_cases ht : t = 0 <;> simp only [ht, ↓reduceIte]
        · exact bot_le
        · exact hmFst_le }
  let ℱ : ℕ → Filtration ℕ mΩ := fun k ↦ if k = 0 then ℱ₀ else topFiltration mΩ
  have hγ₀_pos : 0 < γ₀ := plStageGamma_pos zero_lt_one (by norm_num) zero_lt_one zero_lt_one
    zero_lt_one two_pos
  have hη₀_pos : 0 < η₀ := plStageEta_pos two_pos (by norm_num) zero_lt_one hγ₀_pos
  have hξ_sum : ∫ a : Fin 2, ξ a ∂μ₂ = 0 := by
    rw [integral_fintype .of_finite, Fin.sum_univ_two]
    simp only [Fin.isValue, μ₂, ProbabilityTheory.uniformFinMeasure_real_singleton, Nat.cast_ofNat]
    ext i; fin_cases i
    · change (2 : ℝ)⁻¹ * 1 + (2 : ℝ)⁻¹ * (-1) = 0; norm_num
    · change (2 : ℝ)⁻¹ * 0 + (2 : ℝ)⁻¹ * 0 = 0; norm_num
  have hξ_norm : ∀ a : Fin 2, ‖ξ a‖ ^ 2 = 1 := fun a ↦ by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; fin_cases a <;> simp [ξ]
  have hmemLp_fin : ∀ f : Ω → E, MemLp f 2 P := fun f ↦
    MemLp.of_bound StronglyMeasurable.of_discrete.aestronglyMeasurable
      (Finset.univ.sup' Finset.univ_nonempty fun ω : Ω ↦ ‖f ω‖)
      (Eventually.of_forall fun ω ↦ Finset.le_sup' (fun ω' : Ω ↦ ‖f ω'‖) (Finset.mem_univ ω))
  have horacle : IsFilteredAffineVarOracle P (ℱ 0) gradF
      (asaX (doubleLoopX x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O' (T := fun _ ↦ T₀) τ 0)
        (doubleLoopV x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O' (T := fun _ ↦ T₀) τ 0)
        (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0)) (O' 0) 1 1 := by
    refine ⟨zero_le_one, zero_lt_one, fun t ↦ ⟨hmemLp_fin _, ?_, ?_⟩⟩
    · cases t with
      | zero =>
        change P[O' 0 0 | ⊥] =ᵐ[P] _
        rw [condExp_bot', probReal_univ, inv_one, one_smul]
        have hmean : ∫ ω, O' 0 0 ω ∂P = gradF (WithLp.toLp 2 ![1, 1]) := by
          change ∫ ω : Ω, (gradF (WithLp.toLp 2 ![1, 1]) + ξ ω.1) ∂(μ₂.prod μT) = _
          rw [MeasureTheory.integral_prod _ .of_finite]
          simp only [integral_const, probReal_univ, one_smul]
          rw [integral_add (integrable_const _) .of_finite, integral_const, probReal_univ,
            one_smul, hξ_sum, add_zero]
        exact Eventually.of_forall fun ω ↦ by simp only [hmean, doubleLoopX_zero, asaX_zero, x₀]
      | succ k =>
        have hmeas_ok : StronglyMeasurable[mFst] (O' 0 (k + 1)) := by
          have : O' 0 (k + 1) = (fun a : Fin 2 ↦ gradF (witPLTraj γ₀ η₀ (k + 1) a).1) ∘
              Prod.fst := rfl
          rw [this]
          exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable Prod.fst)
        change P[O' 0 (k + 1) | mFst] =ᵐ[P] _
        rw [condExp_of_stronglyMeasurable hmFst_le hmeas_ok .of_finite]
        exact Eventually.of_forall fun ω ↦ by
          simp only [O', Nat.succ_ne_zero, ↓reduceIte, doubleLoopX_zero, doubleLoopV_zero,
            asaX_def, htraj_eq]
    · cases t with
      | zero =>
        change P[fun ω ↦ ‖O' 0 0 ω - gradF (asaX x₀ v₀ _ _ (s 0) (O' 0) 0 ω)‖ ^ 2 | ⊥] ≤ᵐ[P] _
        have hfun : (fun ω ↦ ‖O' 0 0 ω - gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀)
            (s 0) (O' 0) 0 ω)‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
          ext ω; simp only [O', ↓reduceIte, witPLTraj, asaX_zero, x₀, add_sub_cancel_left, hξ_norm]
        rw [hfun, condExp_const bot_le]
        exact Eventually.of_forall fun ω ↦ by
          dsimp only
          have := sq_nonneg ‖gradF (asaX (doubleLoopX x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O'
            (T := fun _ ↦ T₀) τ 0) (doubleLoopV x₀ v₀ (fun _ ↦ γ₀) (fun _ ↦ η₀) s O'
            (T := fun _ ↦ T₀) τ 0) (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0) 0 ω)‖
          nlinarith
      | succ k =>
        have hfun : (fun ω ↦ ‖O' 0 (k + 1) ω - gradF (asaX x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀)
            (s 0) (O' 0) (k + 1) ω)‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
          ext ω; simp only [O', Nat.succ_ne_zero, ↓reduceIte, asaX_def, htraj_eq, sub_self,
            norm_zero, zero_pow two_ne_zero]
        change P[fun ω ↦ ‖O' 0 (k + 1) ω - gradF (asaX x₀ v₀ _ _ (s 0) (O' 0) (k + 1) ω)‖ ^ 2 |
          mFst] ≤ᵐ[P] _
        rw [hfun, condExp_const hmFst_le]; exact Eventually.of_forall fun _ ↦ by positivity
  have hτ_unif : ∀ j : Fin (T₀ + 1), P {ω | τ 0 ω = j} = ENNReal.ofReal (((T₀ : ℝ) + 1)⁻¹) := by
    intro j
    have hset : {ω : Ω | τ 0 ω = j} = (Set.univ : Set (Fin 2)) ×ˢ ({j} : Set (Fin (T₀ + 1))) := by
      ext ⟨a, b⟩; exact ⟨fun h ↦ ⟨Set.mem_univ a, h⟩, fun h ↦ h.2⟩
    rw [hset, Measure.prod_prod, measure_univ, one_mul,
      ProbabilityTheory.uniformFinMeasure_apply_singleton,
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (T₀ : ℝ) + 1)]
    norm_cast
  have hτ_indep : ∀ t : Fin (T₀ + 1), ProbabilityTheory.IndepFun (τ 0) (fun ω ↦
      (asaX x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0) t ω,
       asaV x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0) ((t : ℕ) + 1) ω)) P := fun t ↦ by
    have hfst_snd : ProbabilityTheory.IndepFun (Prod.snd : Ω → Fin (T₀ + 1))
        (Prod.fst : Ω → Fin 2) P := by
      rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]; intro A B _ _
      rw [show (Prod.snd ⁻¹' A) ∩ (Prod.fst ⁻¹' B) = B ×ˢ A by ext ⟨a, b⟩; simp [and_comm],
        show Prod.snd ⁻¹' A = (Set.univ : Set (Fin 2)) ×ˢ A by ext ⟨a, b⟩; simp,
        show Prod.fst ⁻¹' B = B ×ˢ (Set.univ : Set (Fin (T₀ + 1))) by ext ⟨a, b⟩; simp,
        Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
        measure_univ, measure_univ, one_mul, mul_one, mul_comm]
    have hcomp : (fun ω : Ω ↦ (asaX x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0) t ω,
        asaV x₀ v₀ (fun _ ↦ 1 - γ₀) (fun _ ↦ η₀) (s 0) (O' 0) ((t : ℕ) + 1) ω)) =
        (fun a : Fin 2 ↦ ((witPLTraj γ₀ η₀ t a).1, (witPLTraj γ₀ η₀ ((t : ℕ) + 1) a).2)) ∘
          Prod.fst := by
      ext ω : 1; simp only [Function.comp_apply, asaX_def, asaV_def, htraj_eq]
    rw [hcomp]; exact hfst_snd.comp measurable_id (measurable_of_finite _)
  have hconv := doubleLoop_pl_convergence (K := 1) (P := P) (ℱ := ℱ) (L_F := 2) (μ := 1)
    (c_l := 1 / 2) (c_u := 1) (σ := 1) (c := 1) (F_star := 0) (ε₀ := 2) (ε := 1)
    (x₀ := x₀) (v₀ := v₀) (γ := fun _ ↦ γ₀) (η := fun _ ↦ η₀) (s := s) (O := O')
    (T := fun _ ↦ T₀) (τ := τ)
    hasLipschitzGrad_aniso_fin2 isPolyakLojasiewicz_aniso_fin2 le_rfl two_pos zero_lt_one two_pos
    zero_lt_one (by rw [div_one, div_self (Real.log_pos one_lt_two).ne']; norm_num)
    stronglyMeasurable_const stronglyMeasurable_const (memLp_const _) (memLp_const _)
    (by
      have hconst : (fun ω : Ω ↦ ((x₀ ω) 0 ^ 2 + 2 * (x₀ ω) 1 ^ 2) / 2 - 0) =
          fun _ ↦ (3 / 2 : ℝ) := by ext ω; simp [x₀]; norm_num
      rw [hconst, integral_const, probReal_univ, one_smul]; norm_num)
    (by
      have h0 : (fun ω : Ω ↦ ‖v₀ ω - WithLp.toLp 2 ![(x₀ ω) 0, 2 * (x₀ ω) 1]‖ ^ 2) =
          fun _ ↦ (0 : ℝ) := by
        ext ω
        have hv : v₀ ω = WithLp.toLp 2 ![(x₀ ω) 0, 2 * (x₀ ω) 1] := by
          ext i; fin_cases i <;> simp [v₀, x₀]
        rw [hv, sub_self, norm_zero, zero_pow two_ne_zero]
      rw [h0, integral_zero]; positivity)
    (fun k hk t ↦ by rw [Nat.lt_one_iff.mp hk]; exact stronglyMeasurable_const)
    (fun k hk t ↦ by
      rw [Nat.lt_one_iff.mp hk]; change StronglyMeasurable[mFst] (O' 0 t)
      have : O' 0 t = (fun a : Fin 2 ↦ if t = 0 then gradF (witPLTraj γ₀ η₀ 0 a).1 + ξ a
        else gradF (witPLTraj γ₀ η₀ t a).1) ∘ Prod.fst := rfl
      rw [this]; exact StronglyMeasurable.of_discrete.comp_measurable (comap_measurable Prod.fst))
    (fun k hk ↦ by
      rw [Nat.lt_one_iff.mp hk]
      exact ⟨by norm_num, by norm_num, fun _ _ i ↦ by fin_cases i <;> simp [s, s₀] <;> norm_num⟩)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact horacle)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hmFst_le)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact measurable_snd)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hτ_unif)
    (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hτ_indep)
    (fun _ _ ↦ hγ₀_pos) (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; simp [γ₀, plStageEps_zero])
    (fun _ _ ↦ hη₀_pos) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_plStageHorizon_add_one 1 (1 / 2) 1 γ₀ η₀)
  refine ⟨x₀, v₀, s, O', τ, hasLipschitzGrad_aniso_fin2, isPolyakLojasiewicz_aniso_fin2, ?_, ?_,
    hconv.1, hconv.2⟩
  · intro h; have h0 := congrArg (fun v : E ↦ v 0) h; simp [s, s₀, shbScaling_apply] at h0
  · intro h
    have h0 := congrArg (fun v : E ↦ v 0) h
    simp only [O', ↓reduceIte, witPLTraj, gradF, ξ, Matrix.cons_val_zero] at h0
    change (1 : ℝ) + 1 = 1 + -1 at h0; norm_num at h0

end CounterexampleAndWitness

end Papers.arxiv_2104_14840

end
