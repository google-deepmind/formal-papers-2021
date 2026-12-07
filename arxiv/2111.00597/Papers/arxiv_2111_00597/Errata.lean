module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saskia Dietze, Martin A. Grepl, "Reduced
   Order Model Predictive Control for Parametrized Parabolic Partial Differential Equations",
   arXiv:2111.00597, https://arxiv.org/abs/2111.00597. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00597.AdaptiveRbMpc
public import Papers.arxiv_2111_00597.CostErrorBounds
public import Papers.arxiv_2111_00597.TimeVaryingOcp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Genuine-Carrier Counterexamples for Statement Discrepancies in `arXiv:2111.00597v2`
Explicit non-degenerate counterexamples on genuine Hilbert and function-space carriers for the
statement discrepancies and horizon-switching compatibility requirement in
`README.md#formalization-notes` (`arXiv:2111.00597v2`), proved under standard Lean axioms. -/

public section
noncomputable section
open scoped InnerProductSpace BigOperators

namespace Papers.arxiv_2111_00597

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-! ### 0. Shared Two-Dimensional Truth Space and One-Dimensional Reduced Subspace -/

/-- First canonical unit vector `e₀ = (1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def errataBasis0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
/-- Second canonical unit vector `e₁ = (0, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def errataBasis1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
/-- One-dimensional reduced basis subspace `Y_N = ℝ ∙ e₀ ≤ EuclideanSpace ℝ (Fin 2)`. -/
def errataSubspace : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {errataBasis0}

@[simp] private lemma errataBasis0_zero : errataBasis0 0 = 1 := by simp [errataBasis0]
@[simp] private lemma errataBasis0_one : errataBasis0 1 = 0 := by simp [errataBasis0]
private lemma errataBasis0_ofLp_zero : errataBasis0.ofLp 0 = 1 := errataBasis0_zero
private lemma errataBasis0_ofLp_one : errataBasis0.ofLp 1 = 0 := errataBasis0_one
@[simp] private lemma errataBasis1_zero : errataBasis1 0 = 0 := by simp [errataBasis1]
@[simp] private lemma errataBasis1_one : errataBasis1 1 = 1 := by simp [errataBasis1]
private lemma errataBasis1_ofLp_zero : errataBasis1.ofLp 0 = 0 := errataBasis1_zero
private lemma errataBasis1_ofLp_one : errataBasis1.ofLp 1 = 1 := errataBasis1_one
private lemma single_fin1_zero : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by
  simp [EuclideanSpace.single]
private lemma single_fin1_ofLp_zero :
    (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)).ofLp 0 = 1 := single_fin1_zero
private lemma inner_fin2 (w v : E2) : ⟪w, v⟫_ℝ = w 0 * v 0 + w 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [star_trivial]; ring
private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2]; ring
private lemma norm_sq_fin1 (v : E1) : ‖v‖ ^ 2 = v 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_one]; simp only [star_trivial]; ring
private lemma mem_errataSubspace_iff (v : E2) : v ∈ errataSubspace ↔ v 1 = 0 := by
  rw [errataSubspace, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ ↦ by rw [← hr]; simp, fun hv1 ↦ ⟨v 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hv1]
private lemma norm_errataBasis0 : ‖errataBasis0‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_fin2]; norm_num)
private lemma norm_errataBasis1 : ‖errataBasis1‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_fin2]; norm_num)

/-- `errataBasis1 ∉ errataSubspace`, witnessing `dim Y_N = 1 < 2 = dim Y`. -/
theorem errataBasis1_notMem_errataSubspace : errataBasis1 ∉ errataSubspace := by
  rw [mem_errataSubspace_iff]; simp

/-! ### 1. Discrepancy 1: Terminal Observation Weight `σ₂² / 2` vs `σ₂²` -/

section AdjointWeightDiscrepancy
variable {Y H H_D : Type*} {m K : ℕ} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]

/-- Literal optimal adjoint estimator (`eq:Delta_AdjPredictError0`, eq. (56), line 774,
weight `σ₂² / 2`). -/
def paperDeltaOptAdjoint (S : ParabolicOcp Y H H_D m) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) : ℝ :=
  let hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖S.adjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2 / 2) *
      S.deltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK) ^ 2)

/-- Literal unconstrained DWR cost error estimator (`eq:OptCostInitErrBound_UC`, eq. (59),
line 798). -/
def paperDeltaOptCostUnconstrained (S : ParabolicOcp Y H H_D m) (hK : 0 < K) (y₀ : Y)
    (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
      paperDeltaOptAdjoint S y₀ y_d y_N p_N u_N ⟨0, hK⟩ +
    S.deltaAdjoint y_d y_N p_N ⟨0, hK⟩ *
      S.deltaOptState y₀ y_d y_N p_N u_N (ParabolicOcp.lastStep hK))

/-- Literal control-constrained DWR cost error estimator (`eq:OptCostInitErrBound_C`, eq. (57),
line 786). -/
def paperDeltaOptCostConstrained (S : ParabolicOcp Y H H_D m) (hK : 0 < K) (y₀ : Y)
    (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  paperDeltaOptCostUnconstrained S hK y₀ y_d y_N p_N u_N +
    (1 / 2) * controlNorm S.τ (S.controlResidualCoeff u_d p_N u_N) *
      S.deltaControl y₀ y_d y_N p_N u_N
end AdjointWeightDiscrepancy

/-- Non-degenerate 2D coercive parabolic OCP (`dim Y = 2`, `σ₁ = 1/10 > 0`, `σ₂ = 4 > 0`, `λ = 1`,
`b_0 = (1/10) ⟪e₀, ·⟫ ≠ 0`) witnessing the necessity of terminal weight `σ₂²` over `σ₂² / 2`. -/
def adjointErrataOcp :
    ParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 :=
  { embed := ContinuousLinearMap.id ℝ E2, obs := ContinuousLinearMap.id ℝ E2
    a := (ContinuousLinearMap.id ℝ E2).gelfandDual, αLB := 1, hαLB_pos := one_pos
    ha_coercive := fun v ↦ by simp, hobs_le_embed := fun _ ↦ le_rfl
    cD := 1, hC_D_nonneg := zero_le_one, hobs_le_C_D := fun v ↦ by simp
    b := fun _ ↦ (1 / 10 : ℝ) • (ContinuousLinearMap.id ℝ E2).gelfandDual errataBasis0
    τ := 1 / 10, hτ_pos := by norm_num, σ₁ := 1 / 10, hσ₁_nonneg := by norm_num
    σ₂ := 4, hσ₂_nonneg := by norm_num, lam := 1, hlam_pos := one_pos }

/-- Coercivity of `adjointErrataOcp.massBilin` restricted to `errataSubspace`. -/
theorem isCoercive_adjointErrataOcp_mass :
    IsCoercive (adjointErrataOcp.massBilin.bilinearComp
      errataSubspace.subtypeL errataSubspace.subtypeL) := by
  refine ⟨1, one_pos, fun v ↦ ?_⟩
  simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ParabolicOcp.massBilin_apply, ParabolicOcp.mass_def, adjointErrataOcp,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
  change ‖v.1‖ * ‖v.1‖ ≤ ‖v.1‖ ^ 2; exact le_of_eq (sq ‖v.1‖).symm

/-- Finite box-constrained admissible control set `[-1, 1]` on horizon `K = 1`. -/
def adjointErrataBox : Set (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
  admissibleSet (fun _ ↦ -EuclideanSpace.single 0 1) (fun _ ↦ EuclideanSpace.single 0 1)
theorem nonempty_adjointErrataBox : adjointErrataBox.Nonempty :=
  nonempty_admissibleSet fun _ i ↦ by fin_cases i; simp
theorem isClosed_adjointErrataBox : IsClosed adjointErrataBox := isClosed_admissibleSet _ _
theorem convex_adjointErrataBox : Convex ℝ adjointErrataBox := convex_admissibleSet _ _

private def adjointErrataTruthState : Fin 2 → E2 :=
  fun i ↦ if i.val = 0 then errataBasis1 else (10 / 11 : ℝ) • errataBasis1
private def adjointErrataTruthAdjoint : Fin 1 → E2 := fun _ ↦ -(401 / 121 : ℝ) • errataBasis1

private lemma adjointErrata_triples {U_ad : Set (Fin 1 → E1)} (hne : U_ad.Nonempty)
    (hclosed : IsClosed U_ad) (hconv : Convex ℝ U_ad) (h0 : (0 : Fin 1 → E1) ∈ U_ad) :
    adjointErrataOcp.optimalTriple one_pos hne hclosed hconv errataBasis1 0 0 =
        (adjointErrataTruthState, adjointErrataTruthAdjoint, 0) ∧
      adjointErrataOcp.reducedOptimalTriple errataSubspace isCoercive_adjointErrataOcp_mass
          one_pos hne hclosed hconv errataBasis1 0 0 = (0, 0, 0) := by
  have ht : adjointErrataOcp.IsOptimalityTriple one_pos U_ad errataBasis1 0 0
      adjointErrataTruthState adjointErrataTruthAdjoint 0 := by
    refine ⟨⟨rfl, fun k φ ↦ ?_⟩, ⟨fun _ hk ↦ by omega, fun φ ↦ ?_⟩, ⟨h0, fun _ _ ↦ ?_⟩⟩
    · fin_cases k
      simp only [ParabolicOcp.mass_def, ParabolicOcp.controlForm_def, adjointErrataOcp,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.gelfandDual_apply, Fin.sum_univ_one,
        Pi.zero_apply, PiLp.zero_apply, mul_zero, adjointErrataTruthState, Fin.val_succ,
        Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, inner_fin2]; simp; ring
    · change adjointErrataOcp.mass φ (adjointErrataTruthAdjoint 0) +
        adjointErrataOcp.τ * adjointErrataOcp.a φ (adjointErrataTruthAdjoint 0) =
        (adjointErrataOcp.τ * adjointErrataOcp.σ₁ + adjointErrataOcp.σ₂) *
          adjointErrataOcp.obsInner (0 - adjointErrataTruthState 1) φ
      simp only [ParabolicOcp.mass_def, ParabolicOcp.obsInner_def, adjointErrataOcp,
        ContinuousLinearMap.id_apply, ContinuousLinearMap.gelfandDual_apply, zero_sub,
        adjointErrataTruthAdjoint, adjointErrataTruthState, Fin.val_one, one_ne_zero, ↓reduceIte,
        inner_fin2]; simp; ring
    · have hadj : adjointErrataOcp.controlAdjoint adjointErrataTruthAdjoint = 0 := by
        ext k i; fin_cases k; fin_cases i
        simp [ParabolicOcp.controlAdjoint_apply, adjointErrataOcp, adjointErrataTruthAdjoint,
          inner_fin2]
      simp [hadj]
  have ht_N : adjointErrataOcp.IsReducedOptimalityTriple errataSubspace one_pos U_ad errataBasis1
      0 0 0 0 0 := by
    refine ⟨⟨fun _ ↦ errataSubspace.zero_mem, fun φ hφ ↦ ?_, fun _ _ _ ↦ ?_⟩,
      ⟨fun _ ↦ errataSubspace.zero_mem, fun _ hk ↦ by omega, fun _ _ ↦ ?_⟩, ⟨h0, fun _ _ ↦ ?_⟩⟩
    · simp [ParabolicOcp.mass_def, adjointErrataOcp, inner_fin2, (mem_errataSubspace_iff φ).mp hφ]
    · simp [ParabolicOcp.controlForm_def]
    · simp [ParabolicOcp.obsInner_def]
    · have hadj : adjointErrataOcp.controlAdjoint (0 : Fin 1 → E2) = 0 := by
        ext k i; simp [ParabolicOcp.controlAdjoint_apply]
      simp [hadj]
  exact ⟨(adjointErrataOcp.eq_optimalTriple one_pos hne hclosed hconv ht).symm,
    (adjointErrataOcp.eq_reducedOptimalTriple errataSubspace isCoercive_adjointErrataOcp_mass
      one_pos hne hclosed hconv ht_N).symm⟩

private lemma adjointErrata_evals :
    paperDeltaOptAdjoint adjointErrataOcp errataBasis1 (0 : Fin 1 → E2) 0 0 0 ⟨0, one_pos⟩ =
        Real.sqrt (208921 / 25000) ∧
      paperDeltaOptCostUnconstrained adjointErrataOcp one_pos errataBasis1 (0 : Fin 1 → E2)
        0 0 0 = Real.sqrt (208921 / 100000) ∧
      adjointErrataOcp.costFunctional one_pos 0 0 adjointErrataTruthState 0 = 401 / 242 ∧
      adjointErrataOcp.costFunctional one_pos 0 0 (0 : Fin 2 → E2) 0 = 0 := by
  let S := adjointErrataOcp
  have hsr0 : S.stateResidual (0 : Fin 2 → E2) 0 = 0 := by
    ext k φ; fin_cases k; simp [ParabolicOcp.stateResidual_apply, ParabolicOcp.controlForm_def]
  have har0 : S.adjointResidual (0 : Fin 1 → E2) 0 0 = 0 := by
    ext k φ; fin_cases k
    rw [Pi.zero_apply, Subsingleton.elim (⟨0, one_pos⟩ : Fin 1) (ParabolicOcp.lastStep one_pos),
      S.adjointResidual_apply_last one_pos]; simp [ParabolicOcp.obsInner_def]
  have hb : S.controlDualNormSq = 1 / 100 := by
    rw [ParabolicOcp.controlDualNormSq_def, Fin.sum_univ_one]
    set f := (ContinuousLinearMap.id ℝ E2).gelfandDual errataBasis0
    have hf : ‖f‖ = 1 := le_antisymm
      (ContinuousLinearMap.opNorm_le_bound f zero_le_one fun v ↦ by
        simpa [f, norm_errataBasis0] using abs_real_inner_le_norm errataBasis0 v)
      (by simpa [f, norm_errataBasis0] using f.le_opNorm errataBasis0)
    change ‖(1 / 10 : ℝ) • f‖ ^ 2 = 1 / 100; rw [norm_smul, hf, Real.norm_eq_abs]; norm_num
  have hsr : S.stateResidualNorm (0 : Fin 2 → E2) 0 = 0 := by
    simp [ParabolicOcp.stateResidualNorm_def, hsr0]
  have har : S.adjointResidualNorm (0 : Fin 1 → E2) 0 0 = 0 := by
    simp [ParabolicOcp.adjointResidualNorm_def, har0]
  have hinit : S.initErrorNorm errataBasis1 (0 : Fin 2 → E2) = 1 := by
    simp [ParabolicOcp.initErrorNorm_def, S, adjointErrataOcp, norm_errataBasis1]
  have hdc_sq : S.deltaControl errataBasis1 (0 : Fin 1 → E2) 0 0 0 ^ 2 = 21 / 10 := by
    rw [ParabolicOcp.deltaControl_def, ParabolicOcp.controlErrC1_def,
      ParabolicOcp.controlErrC2_def, hsr, har, hinit]; dsimp only [S, adjointErrataOcp]
    rw [mul_zero, zero_add, zero_pow two_ne_zero, zero_add, Real.sq_sqrt (by norm_num)]; norm_num
  have hds_sq : S.deltaOptState errataBasis1 (0 : Fin 1 → E2) 0 0 0
      (ParabolicOcp.lastStep one_pos) ^ 2 = 521 / 500 := by
    rw [ParabolicOcp.deltaOptState_def, hsr0, hb, hdc_sq, hinit]
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      zero_add]; dsimp only [S, adjointErrataOcp]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hpda : paperDeltaOptAdjoint S errataBasis1 (0 : Fin 1 → E2) 0 0 0 ⟨0, one_pos⟩ =
      Real.sqrt (208921 / 25000) := by
    rw [paperDeltaOptAdjoint, har0, hds_sq]
    simp only [Pi.zero_apply, norm_zero, zero_pow two_ne_zero, Finset.sum_const_zero, mul_zero,
      zero_add]; congr 1; dsimp only [S, adjointErrataOcp]; norm_num
  refine ⟨hpda, ?_, ?_, ?_⟩
  · rw [paperDeltaOptCostUnconstrained, hpda, hinit]
    have hds0 : S.deltaState (0 : Fin 2 → E2) 0 (ParabolicOcp.lastStep one_pos) = 0 := by
      simp [ParabolicOcp.deltaState_def, hsr0]
    have hda0 : S.deltaAdjoint (0 : Fin 1 → E2) 0 0 ⟨0, one_pos⟩ = 0 := by
      simp [ParabolicOcp.deltaAdjoint_def, har0]
    rw [hds0, hda0, add_zero, one_mul, zero_mul, add_zero,
      show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm,
      ← Real.sqrt_mul (by norm_num)]; congr 1; norm_num
  · rw [ParabolicOcp.costFunctional_def, Fin.sum_univ_one, controlNormSq_def, Fin.sum_univ_one]
    simp only [ParabolicOcp.obsInner_def, adjointErrataOcp, ContinuousLinearMap.id_apply,
      Pi.zero_apply, sub_zero, norm_zero, adjointErrataTruthState, Fin.val_succ, Fin.val_zero,
      Fin.val_last, one_ne_zero, ↓reduceIte, inner_fin2]; simp; norm_num
  · rw [ParabolicOcp.costFunctional_def, Fin.sum_univ_one, controlNormSq_def, Fin.sum_univ_one]
    simp

/-- **Counterexample to literal `lem:OptAdjointErrBound` (`eq:Delta_AdjPredictError0`, eq. (56),
line 774)**: `paperDeltaOptAdjoint` (weight `σ₂² / 2`) strictly underestimates `⫼p* - p_N*⫼_p`. -/
theorem counterexample_paperDeltaOptAdjoint :
    let t := adjointErrataOcp.optimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
      errataBasis1 0 0
    let t_N := adjointErrataOcp.reducedOptimalTriple errataSubspace isCoercive_adjointErrataOcp_mass
      one_pos Set.univ_nonempty isClosed_univ convex_univ errataBasis1 0 0
    paperDeltaOptAdjoint adjointErrataOcp errataBasis1 0 t_N.1 t_N.2.1 t_N.2.2 ⟨0, one_pos⟩ <
      adjointErrataOcp.adjointEnergyNorm (t.2.1 - t_N.2.1) ⟨0, one_pos⟩ := by
  obtain ⟨ht, ht_N⟩ := adjointErrata_triples Set.univ_nonempty isClosed_univ convex_univ
    (Set.mem_univ _)
  dsimp only; rw [ht, ht_N]; dsimp only
  rw [adjointErrata_evals.1, ParabolicOcp.adjointEnergyNorm_def,
    adjointErrataOcp.adjointEnergyNormSq_zero one_pos, Fin.sum_univ_one]
  refine Real.sqrt_lt_sqrt (by norm_num) ?_
  simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, ParabolicOcp.mass_def, adjointErrataOcp,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.gelfandDual_apply, adjointErrataTruthAdjoint,
    inner_fin2]; simp; norm_num

/-- **Counterexample to literal `prop:OptCostInitErrBound` (`eq:OptCostInitErrBound_C`, eq. (57),
line 786)**: on box `[-1, 1]`, `paperDeltaOptCostConstrained` underestimates
`J*(y₀) - J_N*(y_{N,0})`. -/
theorem counterexample_paperDeltaOptCostConstrained :
    let t_N := adjointErrataOcp.reducedOptimalTriple errataSubspace isCoercive_adjointErrataOcp_mass
      one_pos nonempty_adjointErrataBox isClosed_adjointErrataBox convex_adjointErrataBox
      errataBasis1 0 0
    paperDeltaOptCostConstrained adjointErrataOcp one_pos errataBasis1 0 0 t_N.1 t_N.2.1 t_N.2.2 <
      adjointErrataOcp.optimalValue one_pos nonempty_adjointErrataBox isClosed_adjointErrataBox
          convex_adjointErrataBox errataBasis1 0 0 -
        adjointErrataOcp.reducedOptimalValue errataSubspace isCoercive_adjointErrataOcp_mass one_pos
          nonempty_adjointErrataBox isClosed_adjointErrataBox convex_adjointErrataBox
          errataBasis1 0 0 := by
  obtain ⟨ht, ht_N⟩ := adjointErrata_triples nonempty_adjointErrataBox isClosed_adjointErrataBox
    convex_adjointErrataBox
    (by rw [adjointErrataBox, admissibleSet_def]; intro _ i; fin_cases i; simp)
  dsimp only; rw [ParabolicOcp.optimalValue_def, ParabolicOcp.reducedOptimalValue_def, ht, ht_N]
  have hrc : adjointErrataOcp.controlResidualCoeff (0 : Fin 1 → E1) 0 0 = 0 := by
    ext k i; simp [ParabolicOcp.controlResidualCoeff_apply]
  have hcn : controlNorm adjointErrataOcp.τ (0 : Fin 1 → E1) = 0 := by
    simp [controlNorm_def, controlNormSq_def]
  rw [adjointErrata_evals.2.2.1, adjointErrata_evals.2.2.2, sub_zero,
    paperDeltaOptCostConstrained, adjointErrata_evals.2.1, hrc, hcn, mul_zero, zero_mul, add_zero,
    show (401 / 242 : ℝ) = Real.sqrt ((401 / 242) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **Counterexample to literal `prop:OptCostInitErrBound` (`eq:OptCostInitErrBound_UC`, eq. (59),
line 798)**: `paperDeltaOptCostUnconstrained` strictly underestimates `|J*(y₀) - J_N*(y_{N,0})|`. -/
theorem counterexample_paperDeltaOptCostUnconstrained :
    let t_N := adjointErrataOcp.reducedOptimalTriple errataSubspace isCoercive_adjointErrataOcp_mass
      one_pos Set.univ_nonempty isClosed_univ convex_univ errataBasis1 0 0
    paperDeltaOptCostUnconstrained adjointErrataOcp one_pos errataBasis1 0 t_N.1 t_N.2.1 t_N.2.2 <
      |adjointErrataOcp.optimalValue one_pos Set.univ_nonempty isClosed_univ convex_univ
          errataBasis1 0 0 -
        adjointErrataOcp.reducedOptimalValue errataSubspace isCoercive_adjointErrataOcp_mass one_pos
          Set.univ_nonempty isClosed_univ convex_univ errataBasis1 0 0| := by
  obtain ⟨ht, ht_N⟩ := adjointErrata_triples Set.univ_nonempty isClosed_univ convex_univ
    (Set.mem_univ _)
  dsimp only; rw [ParabolicOcp.optimalValue_def, ParabolicOcp.reducedOptimalValue_def, ht, ht_N]
  dsimp only
  rw [adjointErrata_evals.2.2.1, adjointErrata_evals.2.2.2, sub_zero,
    abs_of_pos (by norm_num : (0 : ℝ) < 401 / 242), adjointErrata_evals.2.1,
    show (401 / 242 : ℝ) = Real.sqrt ((401 / 242) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-! ### 2. Discrepancy 2: Section 4.2 Untransformed Backward Euler vs Transformed Discrete OCP -/

section Section42Estimators
variable {Y H H_D : Type*} {m K : ℕ} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H_D] [InnerProductSpace ℝ H_D]

/-- Time-varying adjoint residual norm `R_p` from eq. (86) (line 1242 of `rb_mpc_arxiv.tex`). -/
def paperTvAdjointResidualNorm (T : TimeVaryingParabolicOcp Y H H_D m K) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) : ℝ :=
  Real.sqrt (T.base.τ * ∑ k : Fin K, ‖T.tvAdjointResidual y_d y_N p_N k‖ ^ 2)

/-- Time-varying optimal control estimator `\hat{Δ}_N^{u,*}(μ)` (`prop:ExpOptControlErrBound`). -/
def paperTvDeltaControl (T : TimeVaryingParabolicOcp Y H H_D m K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let S := T.base; let Rp := paperTvAdjointResidualNorm T y_d y_N p_N
  let Ry := S.stateResidualNorm y_N u_N; let R0 := S.initErrorNorm y₀ y_N
  let c1 := (1 / (Real.sqrt 2 * S.αLB * S.lam)) * Real.sqrt S.controlDualNormSq * Rp
  let c2 := (1 / S.lam) *
    ((2 * Real.sqrt 2 / S.αLB * Ry + (1 + Real.sqrt 2) / Real.sqrt S.αLB * R0) * Rp +
      (S.cD ^ 2 * S.σ₁ / S.αLB + S.σ₂ / 2) * R0 ^ 2 +
      (S.cD ^ 2 * S.σ₁ / S.αLB ^ 2 + S.σ₂ / (2 * S.αLB)) * Ry ^ 2)
  c1 + Real.sqrt (c1 ^ 2 + c2)

/-- Section 4.2 optimal adjoint estimator `\hat{Δ}_N^{p,*,k}(μ)`. -/
def paperTvDeltaOptAdjoint (T : TimeVaryingParabolicOcp Y H H_D m K) (y₀ : Y) (y_d : Fin K → Y)
    (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m))
    (k : Fin K) : ℝ :=
  let S := T.base
  let dStateSq := (2 * S.τ / S.αLB) * ∑ j : Fin K, ‖S.stateResidual y_N u_N j‖ ^ 2 +
    (2 / S.αLB) * S.controlDualNormSq * paperTvDeltaControl T y₀ y_d y_N p_N u_N ^ 2 +
    S.initErrorNorm y₀ y_N ^ 2
  Real.sqrt ((2 * S.τ / S.αLB) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ k ≤ j), ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2 +
    (2 * S.cD ^ 4 * S.σ₁ ^ 2 / S.αLB ^ 2 + S.σ₂ ^ 2) * dStateSq)

/-- Section 4.2 unconstrained cost error estimator `\hat{Δ}_N^{J,*}(y₀; μ)` (eq. (89)). -/
def paperTvDeltaOptCostUnconstrained (T : TimeVaryingParabolicOcp Y H H_D m K) (hK : 0 < K)
    (y₀ : Y) (y_d : Fin K → Y) (y_N : Fin (K + 1) → Y) (p_N : Fin K → Y)
    (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  let S := T.base
  let dAdj0 := Real.sqrt ((S.τ / S.αLB) * ∑ j : Fin K, ‖T.tvAdjointResidual y_d y_N p_N j‖ ^ 2)
  let dOptState := Real.sqrt ((2 * S.τ / S.αLB) * ∑ j : Fin K, ‖S.stateResidual y_N u_N j‖ ^ 2 +
    (2 / S.αLB) * S.controlDualNormSq * paperTvDeltaControl T y₀ y_d y_N p_N u_N ^ 2 +
    S.initErrorNorm y₀ y_N ^ 2)
  (1 / 2) * ((S.initErrorNorm y₀ y_N + S.deltaState y_N u_N (ParabolicOcp.lastStep hK)) *
      paperTvDeltaOptAdjoint T y₀ y_d y_N p_N u_N ⟨0, hK⟩ + dAdj0 * dOptState)

/-- Section 4.2 control-constrained cost error estimator `\hat{Δ}_N^{J,*}(y₀; μ)` (eq. (88)). -/
def paperTvDeltaOptCostConstrained (T : TimeVaryingParabolicOcp Y H H_D m K) (hK : 0 < K)
    (y₀ : Y) (y_d : Fin K → Y) (u_d : Fin K → EuclideanSpace ℝ (Fin m)) (y_N : Fin (K + 1) → Y)
    (p_N : Fin K → Y) (u_N : Fin K → EuclideanSpace ℝ (Fin m)) : ℝ :=
  paperTvDeltaOptCostUnconstrained T hK y₀ y_d y_N p_N u_N +
    (1 / 2) * controlNorm T.base.τ (T.tvControlResidualCoeff u_d p_N u_N) *
      paperTvDeltaControl T y₀ y_d y_N p_N u_N
end Section42Estimators

/-- Non-diagonal mass embedding `ι(w₀, w₁) = (2 w₀ + w₁, w₀ + 2 w₁)` on `ℝ²`. -/
def eulerErrataEmbed : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let p0 : StrongDual ℝ E2 := EuclideanSpace.proj 0
  let p1 : StrongDual ℝ E2 := EuclideanSpace.proj 1
  ContinuousLinearMap.smulRight ((2 : ℝ) • p0 + p1) errataBasis0 +
    ContinuousLinearMap.smulRight (p0 + (2 : ℝ) • p1) errataBasis1
/-- Continuous mass bilinear form `m(w, v) = ⟪eulerErrataEmbed w, eulerErrataEmbed v⟫_ℝ`. -/
def eulerErrataMassBilin : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  eulerErrataEmbed.gelfandDual.comp eulerErrataEmbed
/-- Weakly coercive (non-coercive) spatial bilinear form `a(w, v) = 10 ⟪w, v⟫ - 2 m(w, v)`. -/
def eulerUntransformedForm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (10 : ℝ) • (ContinuousLinearMap.id ℝ E2).gelfandDual - (2 : ℝ) • eulerErrataMassBilin
/-- Shifted coercive bilinear form `a_δ(w, v) = a(w, v) + 1 * m(w, v) = 10 ⟪w, v⟫ - m(w, v)`. -/
def eulerShiftedForm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  eulerUntransformedForm + (1 : ℝ) • eulerErrataMassBilin

private lemma eulerErrataMass_eq (w v : E2) :
    ⟪eulerErrataEmbed w, eulerErrataEmbed v⟫_ℝ =
      5 * w 0 * v 0 + 4 * (w 0 * v 1 + w 1 * v 0) + 5 * w 1 * v 1 := by
  have hz : ∀ u : E2, eulerErrataEmbed u 0 = 2 * u 0 + u 1 := fun u ↦ by simp [eulerErrataEmbed]
  have ho : ∀ u : E2, eulerErrataEmbed u 1 = u 0 + 2 * u 1 := fun u ↦ by simp [eulerErrataEmbed]
  rw [inner_fin2, hz, hz, ho, ho]; ring
private lemma eulerUntransformedForm_eq (w v : E2) :
    eulerUntransformedForm w v = -8 * (w 0 * v 1 + w 1 * v 0) := by
  simp only [eulerUntransformedForm, eulerErrataMassBilin, sub_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply,
    ContinuousLinearMap.id_apply]; rw [inner_fin2, eulerErrataMass_eq]; ring
private lemma eulerShiftedForm_eq (w v : E2) :
    eulerShiftedForm w v = 5 * w 0 * v 0 - 4 * (w 0 * v 1 + w 1 * v 0) + 5 * w 1 * v 1 := by
  simp only [eulerShiftedForm, eulerErrataMassBilin, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.gelfandDual_apply]
  rw [eulerUntransformedForm_eq, eulerErrataMass_eq]; ring
private lemma norm_le_eulerErrataEmbed (v : E2) : ‖v‖ ≤ ‖eulerErrataEmbed v‖ :=
  le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by
    rw [norm_sq_fin2, ← real_inner_self_eq_norm_sq, eulerErrataMass_eq]
    nlinarith [sq_nonneg (v 0 + v 1)])
private lemma eulerShiftedForm_coercive (v : E2) : 1 * ‖v‖ ^ 2 ≤ eulerShiftedForm v v := by
  rw [norm_sq_fin2, eulerShiftedForm_eq]; nlinarith [sq_nonneg (v 0 - v 1)]

/-- `eulerUntransformedForm` is non-coercive (`a(e₀ + e₁, e₀ + e₁) = -16 < 0`), while satisfying
Gårding's inequality `1 * ‖v‖² ≤ a(v, v) + 1 * m(v, v)` (`δ = 1, α_LB = 1`, eq. (76),
line 1067). -/
theorem eulerUntransformedForm_noncoercive_and_garding :
    eulerUntransformedForm (errataBasis0 + errataBasis1) (errataBasis0 + errataBasis1) = -16 ∧
      ∀ v : EuclideanSpace ℝ (Fin 2),
        1 * ‖v‖ ^ 2 ≤
          eulerUntransformedForm v v + 1 * ⟪eulerErrataEmbed v, eulerErrataEmbed v⟫_ℝ := by
  refine ⟨by rw [eulerUntransformedForm_eq]; simp; norm_num, fun v ↦ ?_⟩
  rw [eulerUntransformedForm_eq, eulerErrataMass_eq, norm_sq_fin2]
  nlinarith [sq_nonneg (v 0 - v 1)]

/-- Untransformed desired control `u_d^1 = 1` on horizon `K = 1`. -/
def eulerUntransformedDesiredControl : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ EuclideanSpace.single 0 1
/-- Exponentially transformed desired control `\hat{u}_d^1 = e^{-1} u_d^1` on horizon `K = 1`. -/
def eulerTransformedDesiredControl : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ Real.exp (-1) • EuclideanSpace.single 0 1
/-- Untransformed discrete cost functional `J(y, u; μ)` (`K = 1, τ = 1, σ₁ = 0, σ₂ = 10, λ = 1`). -/
def eulerUntransformedCost (y : Fin 2 → EuclideanSpace ℝ (Fin 2))
    (u : Fin 1 → EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (10 / 2 : ℝ) * ‖y (Fin.last 1)‖ ^ 2 +
    (1 / 2 : ℝ) * controlNormSq 1 (u - eulerUntransformedDesiredControl)
/-- Truth Backward Euler state equation (`eq:FE_OCPSystem`a–b) for untransformed `(P)`. -/
def IsEulerUntransformedState (u : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (y : Fin 2 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  y 0 = 0 ∧ ∀ (k : Fin 1) (φ : EuclideanSpace ℝ (Fin 2)),
    ⟪eulerErrataEmbed (y k.succ - y k.castSucc), eulerErrataEmbed φ⟫_ℝ +
      1 * eulerUntransformedForm (y k.succ) φ = 1 * (u k 0 * φ 0)
/-- Reduced Backward Euler state equation (`eq:RB_OCPSystem`a–b) on `errataSubspace` for `(P_N)`. -/
def IsEulerUntransformedReducedState (u_N : Fin 1 → EuclideanSpace ℝ (Fin 1))
    (y_N : Fin 2 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ i : Fin 2, y_N i ∈ errataSubspace) ∧
  (∀ φ ∈ errataSubspace, ⟪eulerErrataEmbed (y_N 0), eulerErrataEmbed φ⟫_ℝ = 0) ∧
  (∀ (k : Fin 1) (φ : EuclideanSpace ℝ (Fin 2)), φ ∈ errataSubspace →
    ⟪eulerErrataEmbed (y_N k.succ - y_N k.castSucc), eulerErrataEmbed φ⟫_ℝ +
      1 * eulerUntransformedForm (y_N k.succ) φ = 1 * (u_N k 0 * φ 0))

/-- Unique optimal control `u*^1 = 81 / 491` of untransformed `(P)`. -/
def eulerUntransformedOptControl : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ (81 / 491 : ℝ) • EuclideanSpace.single 0 1
/-- Unique optimal state trajectory `y*^1 = (45 / 491, 36 / 491)` of untransformed `(P)`. -/
def eulerUntransformedOptState : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i.val = 0 then 0 else (45 / 491 : ℝ) • errataBasis0 + (36 / 491 : ℝ) • errataBasis1
/-- Unique optimal control `u_N*^1 = 5 / 7` of untransformed `(P_N)`. -/
def eulerUntransformedRedControl : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ (5 / 7 : ℝ) • EuclideanSpace.single 0 1
/-- Unique optimal state trajectory `y_N*^1 = (1 / 7, 0)` of untransformed `(P_N)`. -/
def eulerUntransformedRedState : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i.val = 0 then 0 else (1 / 7 : ℝ) • errataBasis0

/-- Global optimality and uniqueness of `(eulerUntransformedOptState, eulerUntransformedOptControl)`
for untransformed `(P)`, with optimal cost `J* = 205 / 491`. -/
theorem eulerUntransformed_truth_unique_min :
    IsEulerUntransformedState eulerUntransformedOptControl eulerUntransformedOptState ∧
    eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl = 205 / 491 ∧
    ∀ y u, IsEulerUntransformedState u y →
      eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl ≤
          eulerUntransformedCost y u ∧
        (eulerUntransformedCost y u =
            eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl ↔
          y = eulerUntransformedOptState ∧ u = eulerUntransformedOptControl) := by
  have hstep_eq : ∀ w φ : E2, ⟪eulerErrataEmbed w, eulerErrataEmbed φ⟫_ℝ +
      1 * eulerUntransformedForm w φ =
      (5 * w 0 - 4 * w 1) * φ 0 + (-4 * w 0 + 5 * w 1) * φ 1 := fun w φ ↦ by
    rw [eulerErrataMass_eq, eulerUntransformedForm_eq]; ring
  have hsol : IsEulerUntransformedState eulerUntransformedOptControl eulerUntransformedOptState :=
    ⟨rfl, fun k φ ↦ by fin_cases k; simp only [eulerUntransformedOptState,
      eulerUntransformedOptControl, Fin.val_succ, Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte,
      sub_zero, hstep_eq]; simp; ring⟩
  have hval : eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl =
      205 / 491 := by
    rw [eulerUntransformedCost, norm_sq_fin2, controlNormSq_def, Fin.sum_univ_one, norm_sq_fin1]
    simp [eulerUntransformedOptState, eulerUntransformedOptControl,
      eulerUntransformedDesiredControl]; norm_num
  refine ⟨hsol, hval, fun y u ⟨hy0, hy⟩ ↦ ?_⟩
  have he0 := hy 0 errataBasis0; have he1 := hy 0 errataBasis1
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, hy0, sub_zero, hstep_eq] at he0 he1
  simp only [Fin.isValue, errataBasis0_zero, errataBasis0_one, errataBasis1_zero, errataBasis1_one,
    mul_one, mul_zero, neg_mul, add_zero, zero_add, one_mul] at he0 he1
  have hy1_0 : (y 1).ofLp 0 = (5 / 9 : ℝ) * (u 0).ofLp 0 := by linarith
  have hy1_1 : (y 1).ofLp 1 = (4 / 9 : ℝ) * (u 0).ofLp 0 := by linarith
  have hquad : eulerUntransformedCost y u =
      205 / 491 + (491 / 162 : ℝ) * (u 0 0 - 81 / 491) ^ 2 := by
    rw [eulerUntransformedCost, show (Fin.last 1 : Fin 2) = 1 from rfl, norm_sq_fin2,
      controlNormSq_def, Fin.sum_univ_one, norm_sq_fin1]
    change (10 / 2 : ℝ) * ((y 1).ofLp 0 ^ 2 + (y 1).ofLp 1 ^ 2) + _ = _
    rw [hy1_0, hy1_1]; simp [eulerUntransformedDesiredControl]; ring
  rw [hval, hquad]
  refine ⟨by nlinarith [sq_nonneg (u 0 0 - 81 / 491)], ⟨fun heq ↦ ?_, fun ⟨_, hu_eq⟩ ↦ ?_⟩⟩
  · have hu0 : (u 0).ofLp 0 = 81 / 491 :=
      by linarith [sq_eq_zero_iff.mp (by linarith : (u 0 0 - 81 / 491) ^ 2 = 0)]
    refine ⟨?_, by ext k i; fin_cases k; fin_cases i; simp [eulerUntransformedOptControl, hu0]⟩
    ext i j; fin_cases i
    · simp [hy0, eulerUntransformedOptState]
    · fin_cases j <;> (simp [eulerUntransformedOptState]; linarith)
  · subst hu_eq; simp [eulerUntransformedOptControl]

/-- Global optimality and uniqueness of `(eulerUntransformedRedState, eulerUntransformedRedControl)`
for untransformed `(P_N)` on `errataSubspace`, with optimal cost `J_N* = 1 / 7`. -/
theorem eulerUntransformed_reduced_unique_min :
    IsEulerUntransformedReducedState eulerUntransformedRedControl eulerUntransformedRedState ∧
    eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl = 1 / 7 ∧
    ∀ y_N u_N, IsEulerUntransformedReducedState u_N y_N →
      eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl ≤
          eulerUntransformedCost y_N u_N ∧
        (eulerUntransformedCost y_N u_N =
            eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl ↔
          y_N = eulerUntransformedRedState ∧ u_N = eulerUntransformedRedControl) := by
  have he0_mem : errataBasis0 ∈ errataSubspace :=
    Submodule.subset_span (Set.mem_singleton errataBasis0)
  have hsol : IsEulerUntransformedReducedState
      eulerUntransformedRedControl eulerUntransformedRedState := by
    refine ⟨fun i ↦ ?_, fun _ _ ↦ by simp [eulerUntransformedRedState], fun k φ hφ ↦ ?_⟩
    · rw [mem_errataSubspace_iff]; fin_cases i <;> simp [eulerUntransformedRedState]
    · fin_cases k; have hφ1 : φ.ofLp 1 = 0 := (mem_errataSubspace_iff φ).mp hφ
      rw [eulerErrataMass_eq, eulerUntransformedForm_eq]
      simp only [eulerUntransformedRedState, eulerUntransformedRedControl, Fin.val_succ,
        Fin.val_castSucc, Nat.succ_ne_zero, ↓reduceIte, sub_zero, PiLp.smul_apply, smul_eq_mul,
        errataBasis0_ofLp_zero, errataBasis0_ofLp_one, single_fin1_ofLp_zero, hφ1]; ring
  have hval : eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl =
      1 / 7 := by
    rw [eulerUntransformedCost, norm_sq_fin2, controlNormSq_def, Fin.sum_univ_one, norm_sq_fin1]
    simp [eulerUntransformedRedState, eulerUntransformedRedControl,
      eulerUntransformedDesiredControl]; norm_num
  refine ⟨hsol, hval, fun y_N u_N ⟨hmem, hinit, hstep⟩ ↦ ?_⟩
  have hy0_1 : (y_N 0).ofLp 1 = 0 := (mem_errataSubspace_iff (y_N 0)).mp (hmem 0)
  have hy1_1 : (y_N 1).ofLp 1 = 0 := (mem_errataSubspace_iff (y_N 1)).mp (hmem 1)
  have hy0_0 : (y_N 0).ofLp 0 = 0 := by
    have h0 := hinit errataBasis0 he0_mem; rw [eulerErrataMass_eq] at h0; simpa [hy0_1] using h0
  have hy1_0 : (y_N 1).ofLp 0 = (1 / 5 : ℝ) * (u_N 0).ofLp 0 := by
    have hs := hstep 0 errataBasis0 he0_mem
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs
    rw [eulerErrataMass_eq, eulerUntransformedForm_eq] at hs
    simp only [Fin.isValue, PiLp.sub_apply, hy0_0, sub_zero, errataBasis0_zero, mul_one,
      errataBasis0_one, mul_zero, hy1_1, hy0_1, sub_self, add_zero, one_mul] at hs; linarith
  have hquad : eulerUntransformedCost y_N u_N =
      1 / 7 + (7 / 10 : ℝ) * (u_N 0 0 - 5 / 7) ^ 2 := by
    rw [eulerUntransformedCost, show (Fin.last 1 : Fin 2) = 1 from rfl, norm_sq_fin2,
      controlNormSq_def, Fin.sum_univ_one, norm_sq_fin1]
    change (10 / 2 : ℝ) * ((y_N 1).ofLp 0 ^ 2 + (y_N 1).ofLp 1 ^ 2) + _ = _
    rw [hy1_0, hy1_1]; simp [eulerUntransformedDesiredControl]; ring
  rw [hval, hquad]
  refine ⟨by nlinarith [sq_nonneg (u_N 0 0 - 5 / 7)], ⟨fun heq ↦ ?_, fun ⟨_, hu_eq⟩ ↦ ?_⟩⟩
  · have hu0 : (u_N 0).ofLp 0 = 5 / 7 :=
      by linarith [sq_eq_zero_iff.mp (by linarith : (u_N 0 0 - 5 / 7) ^ 2 = 0)]
    refine ⟨?_, by ext k i; fin_cases k; fin_cases i; simp [eulerUntransformedRedControl, hu0]⟩
    ext i j; fin_cases i
    · fin_cases j <;> simp [eulerUntransformedRedState, hy0_0, hy0_1]
    · fin_cases j
      · simp [eulerUntransformedRedState]; linarith
      · simp [eulerUntransformedRedState, hy1_1]
  · subst hu_eq; simp [eulerUntransformedRedControl]

/-- Time-varying coercive discrete parabolic OCP `(\hat{P})` from Section 4.2 (`K = 1, τ = 1,
δ = 1`, `\hat{σ}_1^1 = 0`, `\hat{σ}_2(T) = 10 e²`, `\hat{λ}^1 = e² ≥ 1 = \hat{λ}_{\min}`). -/
def eulerTvOcp :
    TimeVaryingParabolicOcp (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) 1 1 :=
  { base :=
      { embed := eulerErrataEmbed, obs := ContinuousLinearMap.id ℝ E2, a := eulerShiftedForm
        αLB := 1, hαLB_pos := one_pos, ha_coercive := eulerShiftedForm_coercive
        hobs_le_embed := norm_le_eulerErrataEmbed, cD := 1, hC_D_nonneg := zero_le_one
        hobs_le_C_D := fun v ↦ by simp
        b := fun _ ↦ (ContinuousLinearMap.id ℝ E2).gelfandDual errataBasis0
        τ := 1, hτ_pos := one_pos, σ₁ := 0, hσ₁_nonneg := le_rfl
        σ₂ := 10 * Real.exp 2, hσ₂_nonneg := by positivity, lam := 1, hlam_pos := one_pos }
    σ₁Step := fun _ ↦ 0, hσ₁_step_nonneg := fun _ ↦ le_rfl, hσ₁_step_le := fun _ ↦ le_rfl
    lamStep := fun _ ↦ Real.exp 2, hlam_step_ge := fun _ ↦ Real.one_le_exp (by norm_num) }

/-- Coercivity of `eulerTvOcp.base.massBilin` restricted to `errataSubspace`. -/
theorem isCoercive_eulerTvOcp_mass :
    IsCoercive (eulerTvOcp.base.massBilin.bilinearComp
      errataSubspace.subtypeL errataSubspace.subtypeL) := by
  refine ⟨1, one_pos, fun v ↦ ?_⟩
  simp only [ContinuousLinearMap.bilinearComp_apply, Submodule.subtypeL_apply,
    ParabolicOcp.massBilin_apply, ParabolicOcp.mass_def, eulerTvOcp, real_inner_self_eq_norm_sq,
    one_mul]
  change ‖v.1‖ * ‖v.1‖ ≤ ‖eulerErrataEmbed v.1‖ ^ 2
  rw [← sq]; exact pow_le_pow_left₀ (norm_nonneg v.1) (norm_le_eulerErrataEmbed v.1) 2

private def eulerTvExactState : Fin 2 → E2 :=
  fun i ↦ if i.val = 0 then 0 else ((1 / 11 : ℝ) * Real.exp (-1)) • errataBasis0
private def eulerTvExactAdjoint : Fin 1 → E2 := fun _ ↦ -((1 / 11 : ℝ) * Real.exp 1) • errataBasis0
private def eulerTvExactControl : Fin 1 → E1 :=
  fun _ ↦ ((10 / 11 : ℝ) * Real.exp (-1)) • EuclideanSpace.single 0 1
private lemma eulerTv_mass_add_shifted (w v : E2) :
    eulerTvOcp.base.mass w v + eulerTvOcp.base.τ * eulerTvOcp.base.a w v =
      10 * (w 0 * v 0 + w 1 * v 1) := by
  rw [ParabolicOcp.mass_def]
  change ⟪eulerErrataEmbed w, eulerErrataEmbed v⟫_ℝ + 1 * eulerShiftedForm w v = _
  rw [eulerErrataMass_eq, eulerShiftedForm_eq]; ring

private lemma eulerTv_summary :
    eulerTvOcp.tvOptimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ 0 0
        eulerTransformedDesiredControl =
      (eulerTvExactState, eulerTvExactAdjoint, eulerTvExactControl) ∧
    eulerTvOcp.reducedTvOptimalTriple errataSubspace isCoercive_eulerTvOcp_mass one_pos
        Set.univ_nonempty isClosed_univ convex_univ 0 0 eulerTransformedDesiredControl =
      (eulerTvExactState, eulerTvExactAdjoint, eulerTvExactControl) ∧
    paperTvDeltaControl eulerTvOcp 0 0 eulerTvExactState eulerTvExactAdjoint
        eulerTvExactControl = 0 ∧
    paperTvDeltaOptCostUnconstrained eulerTvOcp one_pos 0 0 eulerTvExactState
        eulerTvExactAdjoint eulerTvExactControl = 0 ∧
    paperTvDeltaOptCostConstrained eulerTvOcp one_pos 0 0 eulerTransformedDesiredControl
        eulerTvExactState eulerTvExactAdjoint eulerTvExactControl = 0 ∧
    eulerTvOcp.tvCostFunctional one_pos 0 eulerTransformedDesiredControl
        eulerTvExactState eulerTvExactControl = 1 / 22 := by
  have hexp1 : Real.exp 2 * Real.exp (-1) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hexp2 : Real.exp 2 * Real.exp (-1) ^ 2 = 1 := by
    rw [sq, ← mul_assoc, hexp1, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hrc : eulerTvOcp.tvControlResidualCoeff eulerTransformedDesiredControl
      eulerTvExactAdjoint eulerTvExactControl = 0 := by
    ext k i; fin_cases k; fin_cases i
    simp only [TimeVaryingParabolicOcp.tvControlResidualCoeff_apply, eulerTvOcp,
      eulerTvExactControl, eulerTransformedDesiredControl, eulerTvExactAdjoint, Pi.zero_apply,
      PiLp.zero_apply, ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply,
      inner_fin2]; simp; linear_combination (-(1 / 11 : ℝ)) * hexp1
  have hctrl : eulerTvOcp.IsTvControlOptimal Set.univ eulerTransformedDesiredControl
      eulerTvExactAdjoint eulerTvExactControl := by
    rw [eulerTvOcp.isTvControlOptimal_iff]; refine ⟨Set.mem_univ _, fun _ _ ↦ ?_⟩
    have hrc' := hrc; rw [TimeVaryingParabolicOcp.tvControlResidualCoeff_def] at hrc'
    rw [hrc']; simp
  have ht : eulerTvOcp.IsTvOptimalityTriple one_pos Set.univ 0 0 eulerTransformedDesiredControl
      eulerTvExactState eulerTvExactAdjoint eulerTvExactControl := by
    rw [eulerTvOcp.isTvOptimalityTriple_iff, eulerTvOcp.isTvAdjointSolution_iff]
    refine ⟨⟨rfl, fun k φ ↦ ?_⟩, ⟨fun _ hk ↦ by omega, fun φ ↦ ?_⟩, hctrl⟩
    · fin_cases k; change eulerTvOcp.base.mass (eulerTvExactState 1 - 0) φ +
        eulerTvOcp.base.τ * eulerTvOcp.base.a (eulerTvExactState 1) φ = _
      rw [sub_zero, eulerTv_mass_add_shifted]
      simp [eulerTvOcp, ParabolicOcp.controlForm_def, eulerTvExactState, eulerTvExactControl,
        inner_fin2]; ring
    · change eulerTvOcp.base.mass φ (eulerTvExactAdjoint 0) +
        eulerTvOcp.base.τ * eulerTvOcp.base.a φ (eulerTvExactAdjoint 0) =
        (eulerTvOcp.base.τ * eulerTvOcp.σ₁Step 0 + eulerTvOcp.base.σ₂) *
          eulerTvOcp.base.obsInner (0 - eulerTvExactState 1) φ
      rw [eulerTv_mass_add_shifted]
      simp only [eulerTvOcp, ParabolicOcp.obsInner_def, ContinuousLinearMap.id_apply, zero_sub,
        eulerTvExactAdjoint, eulerTvExactState, Fin.val_one, one_ne_zero, ↓reduceIte, inner_fin2]
      simp; linear_combination -(10 / 11 * φ.ofLp 0) * hexp1
  have ht' := ht
  rw [eulerTvOcp.isTvOptimalityTriple_iff, eulerTvOcp.isTvAdjointSolution_iff] at ht'
  have hadj_last := ht'.2.1.2
  have ht_N : eulerTvOcp.IsReducedTvOptimalityTriple errataSubspace one_pos Set.univ 0 0
      eulerTransformedDesiredControl eulerTvExactState eulerTvExactAdjoint eulerTvExactControl := by
    rw [eulerTvOcp.isReducedTvOptimalityTriple_iff, eulerTvOcp.isReducedTvAdjointSolution_iff]
    refine ⟨⟨fun i ↦ ?_, fun _ _ ↦ by simp [eulerTvExactState], fun k φ _ ↦ ht'.1.2 k φ⟩,
      ⟨fun _ ↦ ?_, fun _ hk ↦ by omega, fun φ _ ↦ hadj_last φ⟩, hctrl⟩
    · rw [mem_errataSubspace_iff]; fin_cases i <;> simp [eulerTvExactState]
    · rw [mem_errataSubspace_iff]; simp [eulerTvExactAdjoint]
  have hsr0 : eulerTvOcp.base.stateResidual eulerTvExactState eulerTvExactControl = 0 := by
    ext k φ; fin_cases k; rw [Pi.zero_apply, zero_apply, ParabolicOcp.stateResidual_apply]
    have h := ht'.1.2 ⟨0, one_pos⟩ φ; have hτ : eulerTvOcp.base.τ = 1 := rfl; rw [hτ] at h ⊢
    linarith
  have har0 : eulerTvOcp.tvAdjointResidual 0 eulerTvExactState eulerTvExactAdjoint = 0 := by
    ext k φ; fin_cases k; rw [Pi.zero_apply, zero_apply,
      Subsingleton.elim (⟨0, one_pos⟩ : Fin 1) (ParabolicOcp.lastStep one_pos),
      eulerTvOcp.tvAdjointResidual_apply_last one_pos]
    have h := hadj_last φ; have hτ : eulerTvOcp.base.τ = 1 := rfl; rw [hτ] at h ⊢; linarith
  have hdc : paperTvDeltaControl eulerTvOcp 0 0 eulerTvExactState eulerTvExactAdjoint
      eulerTvExactControl = 0 := by
    simp [paperTvDeltaControl, ParabolicOcp.stateResidualNorm_def, paperTvAdjointResidualNorm,
      ParabolicOcp.initErrorNorm_def, hsr0, har0, eulerTvExactState]
  have huc : paperTvDeltaOptCostUnconstrained eulerTvOcp one_pos 0 0 eulerTvExactState
      eulerTvExactAdjoint eulerTvExactControl = 0 := by
    simp [paperTvDeltaOptCostUnconstrained, paperTvDeltaOptAdjoint, ParabolicOcp.deltaState_def,
      ParabolicOcp.initErrorNorm_def, hsr0, har0, hdc, eulerTvExactState]
  refine ⟨(eulerTvOcp.eq_tvOptimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
      ht).symm,
    (eulerTvOcp.eq_reducedTvOptimalTriple errataSubspace isCoercive_eulerTvOcp_mass one_pos
      Set.univ_nonempty isClosed_univ convex_univ ht_N).symm, hdc, huc, ?_, ?_⟩
  · simp [paperTvDeltaOptCostConstrained, huc, hrc, hdc, controlNorm_def, controlNormSq_def]
  · rw [TimeVaryingParabolicOcp.tvCostFunctional_def, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [eulerTvOcp, ParabolicOcp.obsInner_def, ContinuousLinearMap.id_apply, Pi.zero_apply,
      sub_zero, zero_mul, eulerTvExactState, Fin.val_last, one_ne_zero, ↓reduceIte, inner_fin2,
      norm_sq_fin1, eulerTvExactControl, eulerTransformedDesiredControl]
    simp; linear_combination (11 / 242 : ℝ) * hexp2

/-- **Counterexample to Section 4.2 optimal control error bound (`prop:ExpOptControlErrBound`,
eq. (83), line 1226)** for untransformed Backward Euler `(P)` and `(P_N)`:
`e^{δ K τ} ‖\hat{u}* - \hat{u}_N*‖_U = 0` and `e^{δ K τ} \hat{Δ}_N^{u,*} = 0`, whereas
`‖u* - u_N*‖_U = 1888 / 3437 > 0`. -/
theorem counterexample_section42_controlErrorBound :
    let t_hat := eulerTvOcp.tvOptimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
      0 0 eulerTransformedDesiredControl
    let t_hat_N := eulerTvOcp.reducedTvOptimalTriple errataSubspace isCoercive_eulerTvOcp_mass
      one_pos Set.univ_nonempty isClosed_univ convex_univ 0 0 eulerTransformedDesiredControl
    controlNorm 1 (eulerUntransformedOptControl - eulerUntransformedRedControl) = 1888 / 3437 ∧
      Real.exp 1 * controlNorm eulerTvOcp.base.τ (t_hat.2.2 - t_hat_N.2.2) <
        controlNorm 1 (eulerUntransformedOptControl - eulerUntransformedRedControl) ∧
      Real.exp 1 * paperTvDeltaControl eulerTvOcp 0 0 t_hat_N.1 t_hat_N.2.1 t_hat_N.2.2 <
        controlNorm 1 (eulerUntransformedOptControl - eulerUntransformedRedControl) := by
  obtain ⟨ht, ht_N, hdc, -, -, -⟩ := eulerTv_summary
  have hnorm : controlNorm 1 (eulerUntransformedOptControl - eulerUntransformedRedControl) =
      1888 / 3437 := by
    rw [controlNorm_def, controlNormSq_def, Fin.sum_univ_one, norm_sq_fin1]
    simp only [one_mul, Pi.sub_apply, PiLp.sub_apply, eulerUntransformedOptControl,
      eulerUntransformedRedControl, PiLp.smul_apply, smul_eq_mul, single_fin1_ofLp_zero]
    rw [show (81 / 491 * 1 - 5 / 7 * 1 : ℝ) ^ 2 = (1888 / 3437) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  dsimp only; rw [ht, ht_N, hnorm]; dsimp only
  have hc0 : controlNorm eulerTvOcp.base.τ (0 : Fin 1 → E1) = 0 := by
    simp [controlNorm_def, controlNormSq_def]
  rw [sub_self, hdc, hc0, mul_zero]; norm_num

/-- **Counterexample to Section 4.2 discrete cost identity (eq. (87), line 1250)** and state
non-commutation: `J(y*, u*) = 205 / 491 ≠ 1 / 22 = \hat{J}(\hat{y}*, \hat{u}*)`, and
`k ↦ e^{-δ k τ} y*^k` does not satisfy the transformed Backward Euler state equation. -/
theorem counterexample_section42_costIdentity :
    let t_hat := eulerTvOcp.tvOptimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
      0 0 eulerTransformedDesiredControl
    eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl ≠
        eulerTvOcp.tvCostFunctional one_pos 0 eulerTransformedDesiredControl t_hat.1 t_hat.2.2 ∧
      ¬ eulerTvOcp.base.IsStateSolution 0
          (fun k ↦ Real.exp (-1) • eulerUntransformedOptControl k)
          (fun i ↦ Real.exp (-(i.val : ℝ)) • eulerUntransformedOptState i) := by
  obtain ⟨ht, -, -, -, -, hcost⟩ := eulerTv_summary
  dsimp only; rw [ht, eulerUntransformed_truth_unique_min.2.1, hcost]
  refine ⟨by norm_num, fun hstate ↦ ?_⟩
  have h1 := hstate.2 0 errataBasis1
  simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.val_one, Fin.val_zero, Nat.cast_one,
    Nat.cast_zero, neg_zero, Real.exp_zero, one_smul] at h1
  have hs0 : eulerUntransformedOptState 0 = 0 := rfl
  rw [hs0, sub_zero, eulerTv_mass_add_shifted] at h1
  simp only [eulerTvOcp, ParabolicOcp.controlForm_def, Fin.sum_univ_one,
    ContinuousLinearMap.gelfandDual_apply, ContinuousLinearMap.id_apply, inner_fin2,
    eulerUntransformedOptState, Fin.val_one, one_ne_zero, ↓reduceIte] at h1
  simp at h1

/-- **Counterexample to Section 4.2 constrained cost error bound (eq. (88), line 1257)**:
`\hat{Δ}_N^{J,*} = 0`, whereas `J(y*, u*) - J(y_N*, u_N*) = 944 / 3437 > 0`. -/
theorem counterexample_section42_costErrorBoundConstrained :
    let t_hat_N := eulerTvOcp.reducedTvOptimalTriple errataSubspace isCoercive_eulerTvOcp_mass
      one_pos Set.univ_nonempty isClosed_univ convex_univ 0 0 eulerTransformedDesiredControl
    eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl -
        eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl =
      944 / 3437 ∧
    paperTvDeltaOptCostConstrained eulerTvOcp one_pos 0 0 eulerTransformedDesiredControl
        t_hat_N.1 t_hat_N.2.1 t_hat_N.2.2 <
      eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl -
        eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl := by
  obtain ⟨-, ht_N, -, -, hcc, -⟩ := eulerTv_summary; dsimp only
  rw [ht_N, eulerUntransformed_truth_unique_min.2.1, eulerUntransformed_reduced_unique_min.2.1]
  dsimp only; rw [hcc]; norm_num

/-- **Counterexample to Section 4.2 unconstrained cost error bound (eq. (89), line 1271)**:
`\hat{Δ}_N^{J,*} = 0`, whereas `|J(y*, u*) - J(y_N*, u_N*)| = 944 / 3437 > 0`. -/
theorem counterexample_section42_costErrorBoundUnconstrained :
    let t_hat_N := eulerTvOcp.reducedTvOptimalTriple errataSubspace isCoercive_eulerTvOcp_mass
      one_pos Set.univ_nonempty isClosed_univ convex_univ 0 0 eulerTransformedDesiredControl
    paperTvDeltaOptCostUnconstrained eulerTvOcp one_pos 0 0 t_hat_N.1 t_hat_N.2.1 t_hat_N.2.2 <
      |eulerUntransformedCost eulerUntransformedOptState eulerUntransformedOptControl -
        eulerUntransformedCost eulerUntransformedRedState eulerUntransformedRedControl| := by
  obtain ⟨-, ht_N, -, huc, -, -⟩ := eulerTv_summary; dsimp only
  rw [ht_N, eulerUntransformed_truth_unique_min.2.1, eulerUntransformed_reduced_unique_min.2.1]
  dsimp only; rw [huc]; norm_num

/-! ### 3. Discrepancy 3: Section 5.2 Welding Convection Sign vs Boundary Conditions -/

/-- Literal convection–diffusion form `a(u, v; μ₁)` (eq. (99), line 1573, `w = [+3.65, 0]ᵀ`). -/
def weldingPaperForm (μ₁ : ℝ) (u v : ℝ × ℝ → ℝ) : ℝ :=
  μ₁ * (∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
    (deriv (fun s ↦ u (s, x₂)) x₁ * deriv (fun s ↦ v (s, x₂)) x₁ +
      deriv (fun s ↦ u (x₁, s)) x₂ * deriv (fun s ↦ v (x₁, s)) x₂)) +
    ∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
      v (x₁, x₂) * ((365 / 100 : ℝ) * deriv (fun s ↦ u (s, x₂)) x₁)

/-- Non-zero affine `P₁` element `u(x₁, x₂) = 5 - x₁` vanishing on `Γ_D = {5} × (0, 1)`. -/
def weldingAffineElement (x : ℝ × ℝ) : ℝ := 5 - x.1

/-- `weldingAffineElement` vanishes on `Γ_D = {5} × (0, 1)` with `L²(Ω)` squared norm `125 / 3`. -/
theorem weldingAffineElement_bc_and_l2Norm :
    (∀ x₂ : ℝ, weldingAffineElement (5, x₂) = 0) ∧
      ∫ x₁ in (0 : ℝ)..5, ∫ _x₂ in (0 : ℝ)..1, (weldingAffineElement (x₁, _x₂)) ^ 2 = 125 / 3 := by
  refine ⟨fun _ ↦ by simp [weldingAffineElement], ?_⟩
  simp_rw [show ∀ x₁ : ℝ, (∫ _x₂ in (0 : ℝ)..1, (weldingAffineElement (x₁, _x₂)) ^ 2) =
    (5 - x₁) ^ 2 from fun _ ↦ by simp [weldingAffineElement]]
  have hderiv : ∀ x₁ ∈ Set.uIcc (0 : ℝ) 5,
      HasDerivAt (fun s : ℝ ↦ (-1 / 3 : ℝ) * (5 - s) ^ 3) ((5 - x₁) ^ 2) x₁ := fun x₁ _ ↦
    ((((hasDerivAt_id' x₁).const_sub (5 : ℝ)).pow 3).const_mul (-1 / 3 : ℝ)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by continuity : Continuous fun s : ℝ ↦ (5 - s) ^ 2).intervalIntegrable 0 5)]; norm_num

/-- **Counterexample to positive-definiteness and coercivity of `weldingPaperForm`** under velocity
`w = [+3.65, 0]ᵀ` and `Γ_D = {5} × (0, 1)`: `weldingPaperForm 1 u u = -325 / 8 < 0`. -/
theorem counterexample_weldingPaperForm_neg :
    (∀ μ₁ : ℝ, weldingPaperForm μ₁ weldingAffineElement weldingAffineElement = 5 * μ₁ - 365 / 8) ∧
    weldingPaperForm 1 weldingAffineElement weldingAffineElement = -325 / 8 ∧
    (1 / 2 : ℝ) * (weldingPaperForm 1 weldingAffineElement weldingAffineElement +
      weldingPaperForm 1 weldingAffineElement weldingAffineElement) < 0 ∧
    ∀ μ₁ ∈ Set.Icc (1 / 2 : ℝ) 2,
      weldingPaperForm μ₁ weldingAffineElement weldingAffineElement < 0 := by
  have hdx1 : ∀ x₁ x₂ : ℝ, deriv (fun s : ℝ ↦ weldingAffineElement (s, x₂)) x₁ = -1 :=
    fun x₁ _ ↦ ((hasDerivAt_id' x₁).const_sub (5 : ℝ)).deriv
  have hdx2 : ∀ x₁ x₂ : ℝ, deriv (fun s : ℝ ↦ weldingAffineElement (x₁, s)) x₂ = 0 :=
    fun x₁ x₂ ↦ (hasDerivAt_const x₂ (5 - x₁)).deriv
  have hdiff : (∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
      (deriv (fun s ↦ weldingAffineElement (s, x₂)) x₁ *
          deriv (fun s ↦ weldingAffineElement (s, x₂)) x₁ +
        deriv (fun s ↦ weldingAffineElement (x₁, s)) x₂ *
          deriv (fun s ↦ weldingAffineElement (x₁, s)) x₂)) = 5 := by simp_rw [hdx1, hdx2]; norm_num
  have hconv : (∫ x₁ in (0 : ℝ)..5, ∫ x₂ in (0 : ℝ)..1,
      weldingAffineElement (x₁, x₂) *
        ((365 / 100 : ℝ) * deriv (fun s ↦ weldingAffineElement (s, x₂)) x₁)) = -365 / 8 := by
    simp_rw [show ∀ x₁ : ℝ, (∫ x₂ in (0 : ℝ)..1, weldingAffineElement (x₁, x₂) *
        ((365 / 100 : ℝ) * deriv (fun s ↦ weldingAffineElement (s, x₂)) x₁)) =
        -(365 / 100 : ℝ) * (5 - x₁) from fun _ ↦ by
      simp_rw [hdx1, weldingAffineElement]; simp; ring]
    have hderiv : ∀ x₁ ∈ Set.uIcc (0 : ℝ) 5,
        HasDerivAt (fun s : ℝ ↦ (365 / 200 : ℝ) * (5 - s) ^ 2)
          (-(365 / 100 : ℝ) * (5 - x₁)) x₁ := fun x₁ _ ↦
      ((((hasDerivAt_id' x₁).const_sub (5 : ℝ)).pow 2).const_mul (365 / 200 : ℝ)).congr_deriv
        (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by continuity : Continuous fun s : ℝ ↦ -(365 / 100 : ℝ) * (5 - s)).intervalIntegrable 0 5)]
    norm_num
  have hformula : ∀ μ₁ : ℝ,
      weldingPaperForm μ₁ weldingAffineElement weldingAffineElement = 5 * μ₁ - 365 / 8 :=
    fun μ₁ ↦ by rw [weldingPaperForm, hdiff, hconv]; ring
  refine ⟨hformula, by rw [hformula 1]; norm_num, by rw [hformula 1]; norm_num, ?_⟩
  rintro μ₁ ⟨_, hμ_le⟩; rw [hformula μ₁]; linarith

/-! ### 4. Necessity of Horizon-Switching Compatibility `hcompat` in Algorithm 3 -/

private def e1One : E1 := EuclideanSpace.single 0 1

@[simp] private lemma e1One_zero : e1One 0 = 1 := single_fin1_zero

private lemma norm_sq_e1One : ‖e1One‖ ^ 2 = 1 := by rw [norm_sq_fin1, e1One_zero, one_pow]

private lemma inner_e1 (v w : E1) : ⟪v, w⟫_ℝ = v 0 * w 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
  simp only [star_trivial]; ring

/-- Non-degenerate 1D coercive `ParabolicOcp` (`dim Y = 1`, `τ = 1`, `σ₁ = 2`, `σ₂ = 0`, `λ = 1`,
`b₀(v) = v₀`) witnessing that adaptive horizon switching without `hcompat` violates the
trajectory suboptimality bound `ω J_∞ ≤ V₀` of Section 3.3 (`alg:Adaptive_RB_MPC`). -/
def adaptiveErrataOcp :
    ParabolicOcp (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) 1 where
  embed := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  obs := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  a := (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).gelfandDual
  αLB := 1
  hαLB_pos := one_pos
  ha_coercive := fun v ↦ by simp
  hobs_le_embed := fun _ ↦ le_rfl
  cD := 1
  hC_D_nonneg := zero_le_one
  hobs_le_C_D := fun _ ↦ by simp
  b := fun _ ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).gelfandDual e1One
  τ := 1; hτ_pos := one_pos; σ₁ := 2; hσ₁_nonneg := by norm_num
  σ₂ := 0; hσ₂_nonneg := le_rfl; lam := 1; hlam_pos := one_pos

/-- Coercivity of `adaptiveErrataOcp.massBilin` on `⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))`. -/
theorem isCoercive_adaptiveErrataOcp_mass :
    IsCoercive (adaptiveErrataOcp.massBilin.bilinearComp
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).subtypeL
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))).subtypeL) :=
  ⟨1, one_pos, fun v ↦ by simp [adaptiveErrataOcp, sq]⟩

/-- Target trajectory `y_d(3) = 5 e₀` and `y_d(k) = 0` for `k ≠ 3`. -/
def adaptiveErrataYd : ℕ → EuclideanSpace ℝ (Fin 1) :=
  fun k ↦ if k = 3 then (5 : ℝ) • e1One else 0

/-- Horizon sequence selected by `adaptiveHorizon (1 / 25) 2`: `K_0 = 1`, `K_1 = 2`, and
`K_i = 1` for all `i ≥ 2`. -/
def adaptiveErrataKSel : ℕ → ℕ := fun i ↦ if i = 1 then 2 else 1

private lemma adaptiveErrataOcp_mass (v w : E1) : adaptiveErrataOcp.mass v w = ⟪v, w⟫_ℝ := by
  simp [ParabolicOcp.mass_def, adaptiveErrataOcp]
private lemma adaptiveErrataOcp_a (v w : E1) : adaptiveErrataOcp.a v w = ⟪v, w⟫_ℝ := by
  simp [adaptiveErrataOcp]
private lemma adaptiveErrataOcp_obsInner (v w : E1) :
    adaptiveErrataOcp.obsInner v w = ⟪v, w⟫_ℝ := by
  simp [ParabolicOcp.obsInner_def, adaptiveErrataOcp]
private lemma adaptiveErrataOcp_controlForm (u v : E1) :
    adaptiveErrataOcp.controlForm u v = u 0 * ⟪e1One, v⟫_ℝ := by
  simp [ParabolicOcp.controlForm_def, adaptiveErrataOcp, mul_comm]

private lemma adaptiveErrata_reduced_eq_truth {K : ℕ} (hK : 0 < K) (y₀ : E1) (y_d : Fin K → E1) :
    let hm := isCoercive_adaptiveErrataOcp_mass
    let t := adaptiveErrataOcp.optimalTriple hK Set.univ_nonempty isClosed_univ convex_univ
      y₀ y_d 0
    adaptiveErrataOcp.reducedOptimalTriple (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
        isClosed_univ convex_univ y₀ y_d 0 = t ∧
      adaptiveErrataOcp.reducedOptimalValue (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
          isClosed_univ convex_univ y₀ y_d 0 =
        adaptiveErrataOcp.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d 0 ∧
      adaptiveErrataOcp.reducedOptimalFeedback (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
          isClosed_univ convex_univ y_d 0 y₀ =
        adaptiveErrataOcp.optimalFeedback hK Set.univ_nonempty isClosed_univ convex_univ y_d 0 y₀ ∧
      adaptiveErrataOcp.deltaOptCostUnconstrained hK y₀ y_d t.1 t.2.1 t.2.2 = 0 := by
  intro hm t
  have hspec := adaptiveErrataOcp.optimalTriple_spec hK Set.univ_nonempty isClosed_univ convex_univ
    y₀ y_d 0
  have hred : adaptiveErrataOcp.IsReducedOptimalityTriple (⊤ : Submodule ℝ E1) hK Set.univ
      y₀ y_d 0 t.1 t.2.1 t.2.2 := by
    refine ⟨⟨fun _ ↦ Submodule.mem_top, fun φ _ ↦ by rw [hspec.1.1], fun k φ _ ↦ hspec.1.2 k φ⟩,
      ⟨fun _ ↦ Submodule.mem_top, fun k hk φ _ ↦ hspec.2.1.1 k hk φ,
        fun φ _ ↦ hspec.2.1.2 φ⟩,
      hspec.2.2⟩
  have htrip : adaptiveErrataOcp.reducedOptimalTriple (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
      isClosed_univ convex_univ y₀ y_d 0 = t :=
    (adaptiveErrataOcp.eq_reducedOptimalTriple (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
      isClosed_univ convex_univ hred).symm
  have hval : adaptiveErrataOcp.reducedOptimalValue (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
      isClosed_univ convex_univ y₀ y_d 0 =
      adaptiveErrataOcp.optimalValue hK Set.univ_nonempty isClosed_univ convex_univ y₀ y_d 0 := by
    rw [ParabolicOcp.reducedOptimalValue_def, ParabolicOcp.optimalValue_def, htrip]
  have hfb : adaptiveErrataOcp.reducedOptimalFeedback (⊤ : Submodule ℝ E1) hm hK Set.univ_nonempty
      isClosed_univ convex_univ y_d 0 y₀ =
      adaptiveErrataOcp.optimalFeedback hK Set.univ_nonempty isClosed_univ convex_univ
        y_d 0 y₀ := by
    rw [ParabolicOcp.reducedOptimalFeedback_def, ParabolicOcp.optimalFeedback_def, htrip]
  have hinit : adaptiveErrataOcp.initErrorNorm y₀ t.1 = 0 := by
    rw [ParabolicOcp.initErrorNorm_def, hspec.1.1, sub_self, map_zero, norm_zero]
  have hsr : ∀ k : Fin K, adaptiveErrataOcp.stateResidual t.1 t.2.2 k = 0 := fun k ↦ by
    ext φ; rw [ParabolicOcp.stateResidual_apply, zero_apply]
    have hk := hspec.1.2 k φ
    rw [show adaptiveErrataOcp.τ = 1 from rfl] at hk ⊢; linarith
  have har : ∀ k : Fin K, adaptiveErrataOcp.adjointResidual y_d t.1 t.2.1 k = 0 := fun k ↦ by
    ext φ; rw [zero_apply]
    by_cases hk : k.val + 1 < K
    · rw [ParabolicOcp.adjointResidual_apply_of_lt _ _ _ _ hk]
      have hadj := hspec.2.1.1 k hk φ
      rw [show adaptiveErrataOcp.τ = 1 from rfl] at hadj ⊢; linarith
    · have hlast : k = ParabolicOcp.lastStep hK :=
        Fin.ext (by simp [ParabolicOcp.lastStep_val]; omega)
      rw [hlast, ParabolicOcp.adjointResidual_apply_last _ hK]
      have hadj := hspec.2.1.2 φ
      rw [show adaptiveErrataOcp.τ = 1 from rfl] at hadj ⊢; linarith
  have hsrn : adaptiveErrataOcp.stateResidualNorm t.1 t.2.2 = 0 := by
    simp [ParabolicOcp.stateResidualNorm_def, hsr]
  have harn : adaptiveErrataOcp.adjointResidualNorm y_d t.1 t.2.1 = 0 := by
    simp [ParabolicOcp.adjointResidualNorm_def, har]
  have hdc : adaptiveErrataOcp.deltaControl y₀ y_d t.1 t.2.1 t.2.2 = 0 := by
    simp [ParabolicOcp.deltaControl_def, ParabolicOcp.controlErrC1_def,
      ParabolicOcp.controlErrC2_def, hsrn, harn, hinit]
  have hds : adaptiveErrataOcp.deltaState t.1 t.2.2 (ParabolicOcp.lastStep hK) = 0 := by
    simp [ParabolicOcp.deltaState_def, hsr]
  have hda : adaptiveErrataOcp.deltaAdjoint y_d t.1 t.2.1 ⟨0, hK⟩ = 0 := by
    simp [ParabolicOcp.deltaAdjoint_def, har]
  have hdos : adaptiveErrataOcp.deltaOptState y₀ y_d t.1 t.2.1 t.2.2 (ParabolicOcp.lastStep hK) =
      0 := by
    simp [ParabolicOcp.deltaOptState_def, hsr, hdc, hinit]
  have hdoa : adaptiveErrataOcp.deltaOptAdjoint y₀ y_d t.1 t.2.1 t.2.2 ⟨0, hK⟩ = 0 := by
    simp [ParabolicOcp.deltaOptAdjoint_def, har, hdos]
  have hdoc : adaptiveErrataOcp.deltaOptCostUnconstrained hK y₀ y_d t.1 t.2.1 t.2.2 = 0 := by
    simp [ParabolicOcp.deltaOptCostUnconstrained_def, hinit, hds, hdoa, hda, hdos]
  exact ⟨htrip, hval, hfb, hdoc⟩

private lemma adaptiveErrata_stateStep (x u : ℝ) :
    adaptiveErrataOcp.stateStep (x • e1One) (u • e1One) = ((x + u) / 2) • e1One := by
  symm; refine adaptiveErrataOcp.eq_stateStep fun φ ↦ ?_
  rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_controlForm,
    show adaptiveErrataOcp.τ = 1 from rfl]
  simp only [one_mul, inner_sub_left, real_inner_smul_left]
  simp_rw [inner_e1]
  simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring

private lemma adaptiveErrata_k1_triple (x d₁ : ℝ) :
    let y : Fin 2 → E1 := fun i ↦ if i.val = 0 then x • e1One else ((x + d₁) / 3) • e1One
    let p : Fin 1 → E1 := fun _ ↦ ((2 * d₁ - x) / 3) • e1One
    let u : Fin 1 → E1 := fun _ ↦ ((2 * d₁ - x) / 3) • e1One
    adaptiveErrataOcp.optimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
        (x • e1One) (fun _ ↦ d₁ • e1One) 0 = (y, p, u) ∧
      adaptiveErrataOcp.optimalFeedback one_pos Set.univ_nonempty isClosed_univ convex_univ
        (fun _ ↦ d₁ • e1One) 0 (x • e1One) = ((2 * d₁ - x) / 3) • e1One ∧
      adaptiveErrataOcp.optimalValue one_pos Set.univ_nonempty isClosed_univ convex_univ
        (x • e1One) (fun _ ↦ d₁ • e1One) 0 = (x - 2 * d₁) ^ 2 / 6 := by
  intro y p u
  have ht : adaptiveErrataOcp.IsOptimalityTriple one_pos Set.univ (x • e1One) (fun _ ↦ d₁ • e1One)
      0 y p u := by
    refine ⟨⟨rfl, fun k φ ↦ ?_⟩, ⟨fun _ hk ↦ by simp at hk, fun φ ↦ ?_⟩,
      ⟨Set.mem_univ _, fun ψ _ ↦ ?_⟩⟩
    · fin_cases k
      rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_controlForm,
        show adaptiveErrataOcp.τ = 1 from rfl]
      simp only [one_mul, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte, inner_sub_left, real_inner_smul_left, y, u]
      simp_rw [inner_e1]
      simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
    · rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_obsInner,
        show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
        show adaptiveErrataOcp.σ₂ = 0 from rfl]
      simp only [Fin.val_last, Nat.one_ne_zero, ↓reduceIte, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, y, p]
      simp_rw [inner_e1]; simp only [e1One_zero]; ring
    · have hadj : adaptiveErrataOcp.lam • (u - 0) - adaptiveErrataOcp.controlAdjoint p = 0 := by
        ext k i; fin_cases k; fin_cases i
        simp [ParabolicOcp.controlAdjoint_apply, adaptiveErrataOcp, norm_sq_e1One, u, p]
      rw [hadj, controlInner_zero_left]
  have htrip : adaptiveErrataOcp.optimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ
      (x • e1One) (fun _ ↦ d₁ • e1One) 0 = (y, p, u) :=
    (adaptiveErrataOcp.eq_optimalTriple one_pos Set.univ_nonempty isClosed_univ convex_univ ht).symm
  have hfb : adaptiveErrataOcp.optimalFeedback one_pos Set.univ_nonempty isClosed_univ convex_univ
      (fun _ ↦ d₁ • e1One) 0 (x • e1One) = ((2 * d₁ - x) / 3) • e1One := by
    rw [ParabolicOcp.optimalFeedback_def, htrip]
  have hval : adaptiveErrataOcp.optimalValue one_pos Set.univ_nonempty isClosed_univ convex_univ
      (x • e1One) (fun _ ↦ d₁ • e1One) 0 = (x - 2 * d₁) ^ 2 / 6 := by
    rw [ParabolicOcp.optimalValue_def, htrip, ParabolicOcp.costFunctional_def, Fin.sum_univ_one,
      controlNormSq_def, Fin.sum_univ_one, adaptiveErrataOcp_obsInner, adaptiveErrataOcp_obsInner,
      show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
      show adaptiveErrataOcp.σ₂ = 0 from rfl, show adaptiveErrataOcp.lam = 1 from rfl]
    simp only [Fin.val_succ, Fin.val_zero, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Fin.val_last, Pi.sub_apply, Pi.zero_apply, sub_zero, y, u]
    rw [← real_inner_self_eq_norm_sq]
    simp_rw [inner_e1]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
  exact ⟨htrip, hfb, hval⟩

private lemma adaptiveErrata_k2_triple (x d₁ d₂ : ℝ) :
    let u0 := (-7 * x + 12 * d₁ + 4 * d₂) / 19
    let u1 := 3 * u0 + x - 2 * d₁
    let y1 := (x + u0) / 2
    let y2 := (y1 + u1) / 2
    let y : Fin 3 → E1 := fun i ↦
      if i.val = 0 then x • e1One else if i.val = 1 then y1 • e1One else y2 • e1One
    let p : Fin 2 → E1 := fun k ↦ (if k.val = 0 then u0 else u1) • e1One
    let u : Fin 2 → E1 := fun k ↦ (if k.val = 0 then u0 else u1) • e1One
    let y_d : Fin 2 → E1 := fun k ↦ (if k.val = 0 then d₁ else d₂) • e1One
    adaptiveErrataOcp.optimalTriple (by decide : 0 < 2) Set.univ_nonempty isClosed_univ convex_univ
        (x • e1One) y_d 0 = (y, p, u) ∧
      adaptiveErrataOcp.optimalFeedback (by decide : 0 < 2) Set.univ_nonempty isClosed_univ
        convex_univ y_d 0 (x • e1One) = u0 • e1One ∧
      adaptiveErrataOcp.optimalValue (by decide : 0 < 2) Set.univ_nonempty isClosed_univ convex_univ
        (x • e1One) y_d 0 = (y1 - d₁) ^ 2 + (y2 - d₂) ^ 2 + (1 / 2) * (u0 ^ 2 + u1 ^ 2) := by
  intro u0 u1 y1 y2 y p u y_d
  have ht : adaptiveErrataOcp.IsOptimalityTriple (by decide : 0 < 2) Set.univ (x • e1One) y_d
      0 y p u := by
    refine ⟨⟨rfl, fun k φ ↦ ?_⟩, ⟨fun k hk φ ↦ ?_, fun φ ↦ ?_⟩, ⟨Set.mem_univ _, fun ψ _ ↦ ?_⟩⟩
    · fin_cases k
      · rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_controlForm,
          show adaptiveErrataOcp.τ = 1 from rfl]
        simp only [one_mul, Fin.val_succ, Fin.val_castSucc, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte, inner_sub_left, real_inner_smul_left, y, u, y1]
        simp_rw [inner_e1]
        simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
      · rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_controlForm,
          show adaptiveErrataOcp.τ = 1 from rfl]
        simp only [one_mul, Fin.val_succ, Fin.val_castSucc, Nat.reduceAdd, OfNat.ofNat_ne_zero,
          ↓reduceIte, OfNat.ofNat_ne_one, Nat.one_ne_zero, inner_sub_left, real_inner_smul_left,
          y, u, y2]
        simp_rw [inner_e1]
        simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
    · fin_cases k
      · rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_obsInner,
          show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl]
        simp only [zero_add, Nat.one_ne_zero, ↓reduceIte, Fin.val_succ, inner_sub_left,
          inner_sub_right, real_inner_smul_left, real_inner_smul_right, y, p, y_d, y1, u1]
        simp_rw [inner_e1]; simp only [e1One_zero]; ring
      · simp at hk
    · rw [adaptiveErrataOcp_mass, adaptiveErrataOcp_a, adaptiveErrataOcp_obsInner,
        show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
        show adaptiveErrataOcp.σ₂ = 0 from rfl]
      simp only [ParabolicOcp.lastStep_val, Fin.val_last, Nat.reduceSub, Nat.one_ne_zero,
        ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, inner_sub_left, real_inner_smul_left,
        real_inner_smul_right, y, p, y_d, y2, y1, u1, u0]
      simp_rw [inner_e1]; simp only [e1One_zero]; ring
    · have hadj : adaptiveErrataOcp.lam • (u - 0) - adaptiveErrataOcp.controlAdjoint p = 0 := by
        ext k i; fin_cases k <;> fin_cases i <;>
        simp [ParabolicOcp.controlAdjoint_apply, adaptiveErrataOcp, norm_sq_e1One, u, p]
      rw [hadj, controlInner_zero_left]
  have htrip : adaptiveErrataOcp.optimalTriple (by decide : 0 < 2) Set.univ_nonempty isClosed_univ
      convex_univ (x • e1One) y_d 0 = (y, p, u) :=
    (adaptiveErrataOcp.eq_optimalTriple (by decide : 0 < 2) Set.univ_nonempty isClosed_univ
      convex_univ ht).symm
  have hfb : adaptiveErrataOcp.optimalFeedback (by decide : 0 < 2) Set.univ_nonempty isClosed_univ
      convex_univ y_d 0 (x • e1One) = u0 • e1One := by
    rw [ParabolicOcp.optimalFeedback_def, htrip]; rfl
  have hval : adaptiveErrataOcp.optimalValue (by decide : 0 < 2) Set.univ_nonempty isClosed_univ
      convex_univ (x • e1One) y_d 0 =
      (y1 - d₁) ^ 2 + (y2 - d₂) ^ 2 + (1 / 2) * (u0 ^ 2 + u1 ^ 2) := by
    rw [ParabolicOcp.optimalValue_def, htrip, ParabolicOcp.costFunctional_def, Fin.sum_univ_two,
      controlNormSq_def, Fin.sum_univ_two, adaptiveErrataOcp_obsInner, adaptiveErrataOcp_obsInner,
      adaptiveErrataOcp_obsInner, show adaptiveErrataOcp.τ = 1 from rfl,
      show adaptiveErrataOcp.σ₁ = 2 from rfl, show adaptiveErrataOcp.σ₂ = 0 from rfl,
      show adaptiveErrataOcp.lam = 1 from rfl]
    simp only [Fin.val_succ, Fin.val_zero, Nat.one_ne_zero, ↓reduceIte, Fin.val_one, Nat.reduceAdd,
      OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Fin.val_last, Pi.sub_apply, Pi.zero_apply, sub_zero,
      y, u, y_d]
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp_rw [inner_e1]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
  exact ⟨htrip, hfb, hval⟩

private lemma adaptiveErrata_window1 (i : ℕ) :
    windowState adaptiveErrataYd i 1 =
      fun _ ↦ (if i + 1 = 3 then (5 : ℝ) else 0) • e1One := by
  ext k j; fin_cases k
  simp only [windowState_apply, adaptiveErrataYd, add_zero]
  split_ifs <;> simp

private lemma adaptiveErrata_window2 (i : ℕ) :
    windowState adaptiveErrataYd i 2 =
      fun k ↦ (if k.val = 0 then (if i + 1 = 3 then (5 : ℝ) else 0)
        else (if i + 2 = 3 then (5 : ℝ) else 0)) • e1One := by
  ext k j; fin_cases k <;> simp [windowState_apply, adaptiveErrataYd, add_assoc]

private lemma adaptiveErrata_window1_of_ne {i : ℕ} (hi : i + 1 ≠ 3) :
    windowState adaptiveErrataYd i 1 = fun _ ↦ (0 : ℝ) • e1One := by
  rw [adaptiveErrata_window1]; simp [hi]

private lemma adaptiveErrata_window1_two :
    windowState adaptiveErrataYd 2 1 = fun _ ↦ (5 : ℝ) • e1One := by
  rw [adaptiveErrata_window1]; simp

private lemma adaptiveErrata_window2_one :
    windowState adaptiveErrataYd 1 2 =
      fun k : Fin 2 ↦ (if k.val = 0 then (0 : ℝ) else 5) • e1One := by
  rw [adaptiveErrata_window2]; simp

private lemma adaptiveErrata_windowControl_zero (i K : ℕ) :
    windowControl (0 : ℕ → E1) i K = 0 := by
  ext k j; simp [windowControl_apply]

private lemma adaptiveErrata_deg1 (i : ℕ) (x : ℝ) :
    let d0 := if i = 3 then (5 : ℝ) else 0
    let d1 := if i + 1 = 3 then (5 : ℝ) else 0
    let d2 := if i + 2 = 3 then (5 : ℝ) else 0
    let y1 := (x + d1) / 3
    let u0 := (2 * d1 - x) / 3
    adaptiveErrataOcp.rbCandidateDegreeUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 i (x • e1One) 1 =
      ((x - 2 * d1) ^ 2 / 6 - (y1 - 2 * d2) ^ 2 / 6) /
        ((x - d0) ^ 2 + (1 / 2) * u0 ^ 2) := by
  intro d0 d1 d2 y1 u0
  rw [ParabolicOcp.rbCandidateDegreeUC_def]
  simp only [one_pos, ↓reduceDIte, ParabolicOcp.rbSuboptimalityDegreeUC_def,
    ParabolicOcp.rbSuboptimalityNumUC_def]
  rw [adaptiveErrata_window1 i, adaptiveErrata_window1 (i + 1),
    adaptiveErrata_windowControl_zero i 1, adaptiveErrata_windowControl_zero (i + 1) 1]
  have hred0 := adaptiveErrata_reduced_eq_truth one_pos (x • e1One) (fun _ ↦ d1 • e1One)
  have hk0 := adaptiveErrata_k1_triple x d1
  rw [hred0.2.2.1, hred0.2.1, hred0.1, hred0.2.2.2, hk0.2.1, hk0.2.2]
  have hstep : adaptiveErrataOcp.stateStep (x • e1One) (((2 * d1 - x) / 3) • e1One) =
      y1 • e1One := by
    rw [adaptiveErrata_stateStep]; congr 1; simp [y1]; ring
  rw [hstep]
  have hred1 := adaptiveErrata_reduced_eq_truth one_pos (y1 • e1One) (fun _ ↦ d2 • e1One)
  have hk1 := adaptiveErrata_k1_triple y1 d2
  rw [hred1.2.1, hred1.1, hred1.2.2.2, hk1.2.2]
  have hrc : adaptiveErrataOcp.runningCost (adaptiveErrataYd i) 0 (x • e1One) (u0 • e1One) =
      (x - d0) ^ 2 + (1 / 2) * u0 ^ 2 := by
    rw [ParabolicOcp.runningCost_def, adaptiveErrataOcp_obsInner,
      show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
      show adaptiveErrataOcp.lam = 1 from rfl, sub_zero, ← real_inner_self_eq_norm_sq, inner_e1,
      inner_e1]
    have hd : (adaptiveErrataYd i) 0 = d0 := by
      simp [adaptiveErrataYd, d0]; split_ifs <;> simp
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1One_zero, hd]; ring
  rw [show (0 : Fin 1 → E1) ⟨0, one_pos⟩ = 0 from rfl, hrc]; ring

private lemma adaptiveErrata_deg2_one (x : ℝ) :
    let u0 := (-7 * x + 20) / 19
    let u1 := 3 * u0 + x
    let y1 := (x + u0) / 2
    let y2 := (y1 + u1) / 2
    let J0 := y1 ^ 2 + (y2 - 5) ^ 2 + (1 / 2) * (u0 ^ 2 + u1 ^ 2)
    let u0' := (-7 * y1 + 60) / 19
    let u1' := 3 * u0' + y1 - 10
    let y1' := (y1 + u0') / 2
    let y2' := (y1' + u1') / 2
    let J1 := (y1' - 5) ^ 2 + y2' ^ 2 + (1 / 2) * (u0' ^ 2 + u1' ^ 2)
    adaptiveErrataOcp.rbCandidateDegreeUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 1 (x • e1One) 2 =
      (J0 - J1) / (x ^ 2 + (1 / 2) * u0 ^ 2) := by
  intro u0 u1 y1 y2 J0 u0' u1' y1' y2' J1
  rw [ParabolicOcp.rbCandidateDegreeUC_def]
  simp only [(by decide : 0 < 2), ↓reduceDIte, ParabolicOcp.rbSuboptimalityDegreeUC_def,
    ParabolicOcp.rbSuboptimalityNumUC_def]
  rw [adaptiveErrata_window2 1, adaptiveErrata_window2 2,
    adaptiveErrata_windowControl_zero 1 2, adaptiveErrata_windowControl_zero 2 2]
  simp only [Nat.reduceAdd, ↓reduceIte, Nat.reduceEqDiff]
  have hred0 := adaptiveErrata_reduced_eq_truth (by decide : 0 < 2) (x • e1One)
    (fun k : Fin 2 ↦ (if k.val = 0 then (0 : ℝ) else 5) • e1One)
  have hk0 := adaptiveErrata_k2_triple x 0 5
  have hu0_eq : (-7 * x + 12 * 0 + 4 * 5) / 19 = u0 := by simp [u0]; ring
  have hu1_eq : 3 * u0 + x - 2 * 0 = u1 := by simp [u1]
  rw [hred0.2.2.1, hred0.2.1, hred0.1, hred0.2.2.2, hk0.2.1, hk0.2.2, hu0_eq, hu1_eq]
  have hstep : adaptiveErrataOcp.stateStep (x • e1One) (u0 • e1One) = y1 • e1One := by
    rw [adaptiveErrata_stateStep]
  rw [hstep]
  have hred1 := adaptiveErrata_reduced_eq_truth (by decide : 0 < 2) (y1 • e1One)
    (fun k : Fin 2 ↦ (if k.val = 0 then (5 : ℝ) else 0) • e1One)
  have hk1 := adaptiveErrata_k2_triple y1 5 0
  have hu0'_eq : (-7 * y1 + 12 * 5 + 4 * 0) / 19 = u0' := by simp [u0']; ring
  have hu1'_eq : 3 * u0' + y1 - 2 * 5 = u1' := by simp [u1']; ring
  rw [hred1.2.1, hred1.1, hred1.2.2.2, hk1.2.2, hu0'_eq, hu1'_eq]
  have hrc : adaptiveErrataOcp.runningCost (adaptiveErrataYd 1) 0 (x • e1One) (u0 • e1One) =
      x ^ 2 + (1 / 2) * u0 ^ 2 := by
    rw [ParabolicOcp.runningCost_def, adaptiveErrataOcp_obsInner,
      show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
      show adaptiveErrataOcp.lam = 1 from rfl]
    have hyd : adaptiveErrataYd 1 = 0 := by simp [adaptiveErrataYd]
    rw [hyd, sub_zero, sub_zero, ← real_inner_self_eq_norm_sq, inner_e1, inner_e1]
    simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
  rw [show (0 : Fin 2 → E1) ⟨0, by decide⟩ = 0 from rfl, hrc]
  simp only [J0, J1, y1, y2, y1', y2', sub_zero]

private lemma adaptiveErrata_feedback_eq {i K : ℕ} (hK : 0 < K) (x : E1)
    (hsel : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
      (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 i x) = some K) :
    adaptiveErrataOcp.adaptiveRbMpcFeedbackUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass (1 / 25) (by decide : 0 < 2) adaptiveErrataYd 0 i x =
      adaptiveErrataOcp.optimalFeedback hK Set.univ_nonempty isClosed_univ convex_univ
        (windowState adaptiveErrataYd i K) 0 x := by
  rw [ParabolicOcp.adaptiveRbMpcFeedbackUC_def]
  have hK_eq := adaptiveHorizonOrMax_eq_of_some hsel
  have hc_eq : ∀ {K₁ K₂ : ℕ} (h : K₁ = K₂) (h₁ : 0 < K₁) (h₂ : 0 < K₂),
      adaptiveErrataOcp.reducedOptimalFeedback (⊤ : Submodule ℝ E1)
          isCoercive_adaptiveErrataOcp_mass h₁ Set.univ_nonempty isClosed_univ convex_univ
          (windowState adaptiveErrataYd i K₁) (windowControl 0 i K₁) x =
        adaptiveErrataOcp.reducedOptimalFeedback (⊤ : Submodule ℝ E1)
          isCoercive_adaptiveErrataOcp_mass h₂ Set.univ_nonempty isClosed_univ convex_univ
          (windowState adaptiveErrataYd i K₂) (windowControl 0 i K₂) x := by
    intro K₁ K₂ h; subst h; exact fun _ _ ↦ rfl
  rw [hc_eq hK_eq (adaptiveHorizonOrMax_pos (by decide) _) hK,
    adaptiveErrata_windowControl_zero i K]
  exact (adaptiveErrata_reduced_eq_truth hK x (windowState adaptiveErrataYd i K)).2.2.1

private lemma adaptiveErrata_traj_step_ge4 (κ_tv : ℕ → E1 → E1)
    (hκ : κ_tv = adaptiveErrataOcp.adaptiveRbMpcFeedbackUC (⊤ : Submodule ℝ E1)
      isCoercive_adaptiveErrataOcp_mass (1 / 25) (by decide : 0 < 2) adaptiveErrataYd 0) :
    let y := adaptiveErrataOcp.timeVaryingClosedLoop κ_tv ((1 : ℝ) • e1One)
    (y 0 = (1 : ℝ) • e1One ∧ y 1 = (1 / 3 : ℝ) • e1One ∧ y 2 = (12 / 19 : ℝ) • e1One ∧
      y 3 = (107 / 57 : ℝ) • e1One ∧
      ∀ n : ℕ, y (n + 4) = ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) • e1One) ∧
    (∀ i : ℕ, adaptiveHorizon (1 / 25) 2
      (adaptiveErrataOcp.rbCandidateDegreeUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 i (y i)) =
      some (adaptiveErrataKSel i)) := by
  intro y
  have hdeg_ge4 : ∀ (i : ℕ) (_ : 4 ≤ i) (c : ℝ) (_ : c ≠ 0),
      adaptiveErrataOcp.rbCandidateDegreeUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 i (c • e1One) 1 = 8 / 57 := by
    intro i hi c hc
    rw [adaptiveErrata_deg1]
    simp only [show i ≠ 3 by omega, show i + 1 ≠ 3 by omega, show i + 2 ≠ 3 by omega, ↓reduceIte]
    have hden : (c - 0) ^ 2 + 1 / 2 * ((2 * 0 - c) / 3) ^ 2 ≠ 0 := by positivity
    field_simp [hden]; ring
  have hstep_ge4 : ∀ (i : ℕ) (hi : 4 ≤ i) (c : ℝ) (hc : c ≠ 0),
      adaptiveErrataOcp.adaptiveRbMpcFeedbackUC (⊤ : Submodule ℝ E1)
        isCoercive_adaptiveErrataOcp_mass (1 / 25) (by decide : 0 < 2) adaptiveErrataYd 0 i
        (c • e1One) = (-(c / 3)) • e1One := by
    intro i hi c hc
    have hsel : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
        (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 i (c • e1One)) =
        some 1 := by
      rw [adaptiveHorizon_eq_some_iff]
      exact ⟨le_rfl, by decide, by rw [hdeg_ge4 i hi c hc]; norm_num, fun _ _ _ ↦ by omega⟩
    rw [adaptiveErrata_feedback_eq one_pos (c • e1One) hsel, adaptiveErrata_window1 i]
    simp only [show i + 1 ≠ 3 by omega, ↓reduceIte]
    rw [(adaptiveErrata_k1_triple c 0).2.1]; congr 1; ring
  have hy0 : y 0 = (1 : ℝ) • e1One :=
    adaptiveErrataOcp.timeVaryingClosedLoop_zero κ_tv ((1 : ℝ) • e1One)
  have hsel0 : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
      (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 0 (y 0)) =
      some 1 := by
    rw [adaptiveHorizon_eq_some_iff]
    refine ⟨le_rfl, by decide, ?_, fun _ _ _ ↦ by omega⟩
    rw [hy0, adaptiveErrata_deg1]; norm_num
  have hy1 : y 1 = (1 / 3 : ℝ) • e1One := by
    have hs : y 1 = adaptiveErrataOcp.stateStep (y 0) (κ_tv 0 (y 0)) :=
      adaptiveErrataOcp.timeVaryingClosedLoop_succ κ_tv ((1 : ℝ) • e1One) 0
    rw [hs, hy0, hκ, adaptiveErrata_feedback_eq one_pos _ (by simpa [hy0] using hsel0),
      adaptiveErrata_window1_of_ne (by decide), (adaptiveErrata_k1_triple 1 0).2.1,
      adaptiveErrata_stateStep]; congr 1; norm_num
  have hsel1 : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
      (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 1 (y 1)) =
      some 2 := by
    rw [adaptiveHorizon_eq_some_iff]
    refine ⟨by decide, le_rfl, by rw [hy1, adaptiveErrata_deg2_one]; norm_num, fun K' hK1 hlt ↦ ?_⟩
    rw [show K' = 1 by omega, hy1, adaptiveErrata_deg1]; norm_num
  have hy2 : y 2 = (12 / 19 : ℝ) • e1One := by
    have hs : y 2 = adaptiveErrataOcp.stateStep (y 1) (κ_tv 1 (y 1)) :=
      adaptiveErrataOcp.timeVaryingClosedLoop_succ κ_tv ((1 : ℝ) • e1One) 1
    rw [hs, hy1, hκ, adaptiveErrata_feedback_eq (by decide : 0 < 2) _ (by simpa [hy1] using hsel1),
      adaptiveErrata_window2_one, (adaptiveErrata_k2_triple (1 / 3) 0 5).2.1,
      adaptiveErrata_stateStep]; congr 1; norm_num
  have hsel2 : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
      (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 2 (y 2)) =
      some 1 := by
    rw [adaptiveHorizon_eq_some_iff]
    exact ⟨le_rfl, by decide, by rw [hy2, adaptiveErrata_deg1]; norm_num, fun _ _ _ ↦ by omega⟩
  have hy3 : y 3 = (107 / 57 : ℝ) • e1One := by
    have hs : y 3 = adaptiveErrataOcp.stateStep (y 2) (κ_tv 2 (y 2)) :=
      adaptiveErrataOcp.timeVaryingClosedLoop_succ κ_tv ((1 : ℝ) • e1One) 2
    rw [hs, hy2, hκ, adaptiveErrata_feedback_eq one_pos _ (by simpa [hy2] using hsel2),
      adaptiveErrata_window1_two, (adaptiveErrata_k1_triple (12 / 19) 5).2.1,
      adaptiveErrata_stateStep]; congr 1; norm_num
  have hsel3 : adaptiveHorizon (1 / 25) 2 (adaptiveErrataOcp.rbCandidateDegreeUC
      (⊤ : Submodule ℝ E1) isCoercive_adaptiveErrataOcp_mass adaptiveErrataYd 0 3 (y 3)) =
      some 1 := by
    rw [adaptiveHorizon_eq_some_iff]
    exact ⟨le_rfl, by decide, by rw [hy3, adaptiveErrata_deg1]; norm_num, fun _ _ _ ↦ by omega⟩
  have hy4 : y 4 = ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ 1) • e1One := by
    have hs : y 4 = adaptiveErrataOcp.stateStep (y 3) (κ_tv 3 (y 3)) :=
      adaptiveErrataOcp.timeVaryingClosedLoop_succ κ_tv ((1 : ℝ) • e1One) 3
    rw [hs, hy3, hκ, adaptiveErrata_feedback_eq one_pos _ (by simpa [hy3] using hsel3),
      adaptiveErrata_window1_of_ne (by decide), (adaptiveErrata_k1_triple (107 / 57) 0).2.1,
      adaptiveErrata_stateStep]; congr 1; norm_num
  have hy_ge4 : ∀ n : ℕ, y (n + 4) = ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) • e1One := by
    intro n; induction n with
    | zero => exact hy4
    | succ n ih =>
      have hs : y (n + 1 + 4) =
          adaptiveErrataOcp.stateStep (y (n + 4)) (κ_tv (n + 4) (y (n + 4))) :=
        adaptiveErrataOcp.timeVaryingClosedLoop_succ κ_tv ((1 : ℝ) • e1One) (n + 4)
      have hc_nz : (107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1) ≠ 0 := by positivity
      rw [hs, ih, hκ, hstep_ge4 (n + 4) (by omega) _ hc_nz, adaptiveErrata_stateStep]; congr 1; ring
  refine ⟨⟨hy0, hy1, hy2, hy3, hy_ge4⟩, fun i ↦ ?_⟩
  rcases i with _ | _ | _ | _ | n
  · exact hsel0
  · exact hsel1
  · exact hsel2
  · exact hsel3
  · simp only [adaptiveErrataKSel, show n + 1 + 1 + 1 + 1 ≠ 1 by omega, ↓reduceIte,
      show n + 1 + 1 + 1 + 1 = n + 4 from by ring]
    rw [hy_ge4 n, adaptiveHorizon_eq_some_iff]
    refine ⟨le_rfl, by decide, ?_, fun _ _ _ ↦ by omega⟩
    rw [hdeg_ge4 (n + 4) (by omega) _ (by positivity)]; norm_num

private lemma optVal_congr (K₁ K₂ : ℕ) (hK : K₁ = K₂) (h₁ : 0 < K₁) (h₂ : 0 < K₂)
    (i : ℕ) (x : E1) :
    adaptiveErrataOcp.optimalValue h₁ Set.univ_nonempty isClosed_univ convex_univ x
        (windowState adaptiveErrataYd i K₁) (windowControl 0 i K₁) =
      adaptiveErrataOcp.optimalValue h₂ Set.univ_nonempty isClosed_univ convex_univ x
        (windowState adaptiveErrataYd i K₂) (windowControl 0 i K₂) := by
  subst hK; rfl

/-- **Counterexample to unguarded horizon switching in Algorithm 3 (`sec:RB-MPC_Alg`,
lines 956–958)**: on `adaptiveErrataOcp`, every non-`hcompat` hypothesis of
`adaptiveRbMpcUC_trajectory_stability` holds with `ω_min = 1 / 25`, `K_max = 2`, `K_0 = 1`,
`K_1 = 2`, and `K_i = 1` (`i ≥ 2`), yet `hcompat` fails at step `i = 0` (`J*_{K_0}(y_1) <
J*_{K_1}(y_1)`) and the trajectory suboptimality inequality `ω J_∞ ≤ V₀` fails strictly. -/
theorem counterexample_adaptiveHorizon_without_hcompat :
    let hm := isCoercive_adaptiveErrataOcp_mass
    let ω_min : ℝ := 1 / 25
    let K_max : ℕ := 2
    let y₀ : EuclideanSpace ℝ (Fin 1) := (1 : ℝ) • EuclideanSpace.single 0 1
    let u_d : ℕ → EuclideanSpace ℝ (Fin 1) := 0
    let κ_tv := adaptiveErrataOcp.adaptiveRbMpcFeedbackUC
      (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) hm ω_min (by decide : 0 < K_max)
      adaptiveErrataYd u_d
    let y := adaptiveErrataOcp.timeVaryingClosedLoop κ_tv y₀
    let u := fun i ↦ κ_tv i (y i)
    let ω := min ω_min 1
    let hK_pos : ∀ i, 0 < adaptiveErrataKSel i := fun i ↦ by
      dsimp [adaptiveErrataKSel]; split_ifs <;> omega
    let V₀ := adaptiveErrataOcp.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ
      convex_univ y₀ (windowState adaptiveErrataYd 0 (adaptiveErrataKSel 0))
      (windowControl u_d 0 (adaptiveErrataKSel 0))
    let ρ₁ : ℝ → ℝ := fun r ↦ r ^ 2
    let ρ₂ : ℝ → ℝ := fun r ↦ (1 / 30 : ℝ) * r ^ 2
    let ρ₃ : ℝ → ℝ := fun r ↦ r ^ 2
    (0 < ω_min ∧ 0 < K_max ∧
      (∀ i, adaptiveHorizon ω_min K_max
        (adaptiveErrataOcp.rbCandidateDegreeUC
          (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 1))) hm adaptiveErrataYd u_d i
          (y i)) = some (adaptiveErrataKSel i)) ∧
      ODE.IsClassKInf ρ₁ ∧ ODE.IsClassKInf ρ₂ ∧ ODE.IsClassKInf ρ₃ ∧
      V₀ ≤ ρ₁ ‖y₀ - adaptiveErrataYd 0‖ ∧
      (∀ i, ρ₂ ‖y i - adaptiveErrataYd i‖ ≤
        adaptiveErrataOcp.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ
          (y i) (windowState adaptiveErrataYd i (adaptiveErrataKSel i))
          (windowControl u_d i (adaptiveErrataKSel i))) ∧
      (∀ i z v, ρ₃ ‖z - adaptiveErrataYd i‖ ≤
        adaptiveErrataOcp.runningCost (adaptiveErrataYd i) (u_d i) z v)) ∧
    adaptiveErrataOcp.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ (y 1)
        (windowState adaptiveErrataYd 1 (adaptiveErrataKSel 0))
        (windowControl u_d 1 (adaptiveErrataKSel 0)) <
      adaptiveErrataOcp.optimalValue (hK_pos 1) Set.univ_nonempty isClosed_univ convex_univ (y 1)
        (windowState adaptiveErrataYd 1 (adaptiveErrataKSel 1))
        (windowControl u_d 1 (adaptiveErrataKSel 1)) ∧
    ENNReal.ofReal V₀ <
      ENNReal.ofReal ω * adaptiveErrataOcp.infiniteCost adaptiveErrataYd u_d y u := by
  intro hm ω_min K_max y₀ u_d κ_tv y u ω hK_pos V₀ ρ₁ ρ₂ ρ₃
  have htraj := adaptiveErrata_traj_step_ge4 κ_tv rfl
  have hy_eq : adaptiveErrataOcp.timeVaryingClosedLoop κ_tv ((1 : ℝ) • e1One) = y := rfl
  have hy0 : y 0 = (1 : ℝ) • e1One := hy_eq ▸ htraj.1.1
  have hy1 : y 1 = (1 / 3 : ℝ) • e1One := hy_eq ▸ htraj.1.2.1
  have hy2 : y 2 = (12 / 19 : ℝ) • e1One := hy_eq ▸ htraj.1.2.2.1
  have hy3 : y 3 = (107 / 57 : ℝ) • e1One := hy_eq ▸ htraj.1.2.2.2.1
  have hy_ge4 : ∀ n : ℕ, y (n + 4) = ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) • e1One :=
    fun n ↦ hy_eq ▸ htraj.1.2.2.2.2 n
  have hsel : ∀ i, adaptiveHorizon ω_min K_max
      (adaptiveErrataOcp.rbCandidateDegreeUC (⊤ : Submodule ℝ E1) hm adaptiveErrataYd u_d i (y i)) =
      some (adaptiveErrataKSel i) := fun i ↦ hy_eq ▸ htraj.2 i
  have hρ₁ : ODE.IsClassKInf ρ₁ := ODE.isClassKInf_pow (by decide : (2 : ℕ) ≠ 0)
  have hρ₂ : ODE.IsClassKInf ρ₂ := (ODE.isClassKInf_pow (by decide : (2 : ℕ) ≠ 0)).const_mul
    (by norm_num)
  have hρ₃ : ODE.IsClassKInf ρ₃ := hρ₁
  have hV0_eq : V₀ = 1 / 6 := by
    dsimp only [V₀, u_d]
    rw [optVal_congr (adaptiveErrataKSel 0) 1 rfl (hK_pos 0) one_pos 0 y₀,
      adaptiveErrata_window1_of_ne (by decide), adaptiveErrata_windowControl_zero 0 1,
      show y₀ = (1 : ℝ) • e1One from rfl, (adaptiveErrata_k1_triple 1 0).2.2]; norm_num
  have hV_upper : V₀ ≤ ρ₁ ‖y₀ - adaptiveErrataYd 0‖ := by
    have hyd0 : adaptiveErrataYd 0 = 0 := by simp [adaptiveErrataYd]
    rw [hV0_eq, hyd0, sub_zero, show ρ₁ ‖y₀‖ = ‖y₀‖ ^ 2 from rfl, ← real_inner_self_eq_norm_sq,
      inner_e1]
    simp only [y₀, PiLp.smul_apply, smul_eq_mul, single_fin1_zero]; norm_num
  have hV_lower : ∀ i, ρ₂ ‖y i - adaptiveErrataYd i‖ ≤
      adaptiveErrataOcp.optimalValue (hK_pos i) Set.univ_nonempty isClosed_univ convex_univ
        (y i) (windowState adaptiveErrataYd i (adaptiveErrataKSel i))
        (windowControl u_d i (adaptiveErrataKSel i)) := by
    intro i; dsimp only [u_d]
    have hnorm_eq : ∀ a b : ℝ, ρ₂ ‖a • e1One - b • e1One‖ = (1 / 30 : ℝ) * (a - b) ^ 2 := by
      intro a b; change (1 / 30 : ℝ) * ‖a • e1One - b • e1One‖ ^ 2 = _
      rw [← real_inner_self_eq_norm_sq, inner_e1]
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e1One_zero]; ring
    rcases lt_or_ge i 4 with hi | hi
    · interval_cases i
      · rw [optVal_congr (adaptiveErrataKSel 0) 1 rfl (hK_pos 0) one_pos 0 (y 0), hy0,
          show adaptiveErrataYd 0 = (0 : ℝ) • e1One by simp [adaptiveErrataYd], hnorm_eq,
          adaptiveErrata_window1_of_ne (by decide), adaptiveErrata_windowControl_zero 0 1,
          (adaptiveErrata_k1_triple 1 0).2.2]; norm_num
      · rw [optVal_congr (adaptiveErrataKSel 1) 2 rfl (hK_pos 1) (by decide : 0 < 2) 1 (y 1), hy1,
          show adaptiveErrataYd 1 = (0 : ℝ) • e1One by simp [adaptiveErrataYd], hnorm_eq,
          adaptiveErrata_window2_one, adaptiveErrata_windowControl_zero 1 2,
          (adaptiveErrata_k2_triple (1 / 3) 0 5).2.2]; norm_num
      · rw [optVal_congr (adaptiveErrataKSel 2) 1 rfl (hK_pos 2) one_pos 2 (y 2), hy2,
          show adaptiveErrataYd 2 = (0 : ℝ) • e1One by simp [adaptiveErrataYd], hnorm_eq,
          adaptiveErrata_window1_two, adaptiveErrata_windowControl_zero 2 1,
          (adaptiveErrata_k1_triple (12 / 19) 5).2.2]; norm_num
      · rw [optVal_congr (adaptiveErrataKSel 3) 1 rfl (hK_pos 3) one_pos 3 (y 3), hy3,
          show adaptiveErrataYd 3 = (5 : ℝ) • e1One by simp [adaptiveErrataYd], hnorm_eq,
          adaptiveErrata_window1_of_ne (by decide), adaptiveErrata_windowControl_zero 3 1,
          (adaptiveErrata_k1_triple (107 / 57) 0).2.2]; norm_num
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [optVal_congr (adaptiveErrataKSel (n + 4)) 1 (by simp [adaptiveErrataKSel])
          (hK_pos (n + 4)) one_pos (n + 4) (y (n + 4)),
        hy_ge4 n, show adaptiveErrataYd (n + 4) = (0 : ℝ) • e1One by simp [adaptiveErrataYd],
        hnorm_eq, adaptiveErrata_window1_of_ne (by omega),
        adaptiveErrata_windowControl_zero (n + 4) 1,
        (adaptiveErrata_k1_triple ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1)) 0).2.2]
      nlinarith [sq_nonneg ((107 / 57 : ℝ) * (1 / 3 : ℝ) ^ (n + 1))]
  have hl_lower : ∀ i z v, ρ₃ ‖z - adaptiveErrataYd i‖ ≤
      adaptiveErrataOcp.runningCost (adaptiveErrataYd i) (u_d i) z v := by
    intro i z v
    rw [ParabolicOcp.runningCost_def, adaptiveErrataOcp_obsInner,
      show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
      show adaptiveErrataOcp.lam = 1 from rfl, show ρ₃ ‖z - adaptiveErrataYd i‖ =
        ‖z - adaptiveErrataYd i‖ ^ 2 from rfl, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖v - u_d i‖]
  have hcompat_fail :
      adaptiveErrataOcp.optimalValue (hK_pos 0) Set.univ_nonempty isClosed_univ convex_univ (y 1)
          (windowState adaptiveErrataYd 1 (adaptiveErrataKSel 0))
          (windowControl u_d 1 (adaptiveErrataKSel 0)) <
        adaptiveErrataOcp.optimalValue (hK_pos 1) Set.univ_nonempty isClosed_univ convex_univ (y 1)
          (windowState adaptiveErrataYd 1 (adaptiveErrataKSel 1))
          (windowControl u_d 1 (adaptiveErrataKSel 1)) := by
    dsimp only [u_d]
    rw [optVal_congr (adaptiveErrataKSel 0) 1 rfl (hK_pos 0) one_pos 1 (y 1),
      optVal_congr (adaptiveErrataKSel 1) 2 rfl (hK_pos 1) (by decide : 0 < 2) 1 (y 1),
      hy1, adaptiveErrata_window1_of_ne (by decide), adaptiveErrata_window2_one,
      adaptiveErrata_windowControl_zero 1 1, adaptiveErrata_windowControl_zero 1 2,
      (adaptiveErrata_k1_triple (1 / 3) 0).2.2, (adaptiveErrata_k2_triple (1 / 3) 0 5).2.2]
    norm_num
  have hsub_fail : ENNReal.ofReal V₀ <
      ENNReal.ofReal ω * adaptiveErrataOcp.infiniteCost adaptiveErrataYd u_d y u := by
    have hω_eq : ω = 1 / 25 := by dsimp [ω, ω_min]; norm_num
    have hu2 : u 2 = (178 / 57 : ℝ) • e1One := by
      have hu2_def : u 2 = κ_tv 2 (y 2) := rfl; rw [hu2_def]; dsimp only [κ_tv]
      have hsel2' := hsel 2; dsimp only [ω_min, K_max, hm, u_d] at hsel2'
      rw [adaptiveErrata_feedback_eq one_pos (y 2) (by simpa [adaptiveErrataKSel] using hsel2'),
        hy2, adaptiveErrata_window1_two, (adaptiveErrata_k1_triple (12 / 19) 5).2.1]
      congr 1; norm_num
    have hl2 : adaptiveErrataOcp.runningCost (adaptiveErrataYd 2) (u_d 2) (y 2) (u 2) =
        17138 / 3249 := by
      rw [hy2, hu2, ParabolicOcp.runningCost_def, adaptiveErrataOcp_obsInner,
        show adaptiveErrataOcp.τ = 1 from rfl, show adaptiveErrataOcp.σ₁ = 2 from rfl,
        show adaptiveErrataOcp.lam = 1 from rfl,
        show adaptiveErrataYd 2 = 0 by simp [adaptiveErrataYd],
        show u_d 2 = 0 from rfl, sub_zero, sub_zero, ← real_inner_self_eq_norm_sq]
      simp_rw [inner_e1]; simp only [PiLp.smul_apply, smul_eq_mul, e1One_zero]; norm_num
    have hle_inf : ENNReal.ofReal (17138 / 3249) ≤
        adaptiveErrataOcp.infiniteCost adaptiveErrataYd u_d y u := by
      rw [ParabolicOcp.infiniteCost_def, ← hl2]
      exact le_tsum (f := fun k ↦ ENNReal.ofReal
        (adaptiveErrataOcp.runningCost (adaptiveErrataYd k) (u_d k) (y k) (u k))) 2
    have hmul := mul_le_mul_right hle_inf (ENNReal.ofReal ω)
    rw [hω_eq, ← ENNReal.ofReal_mul (by norm_num)] at hmul
    rw [hω_eq]; refine lt_of_lt_of_le ?_ hmul
    rw [hV0_eq, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]; norm_num
  exact ⟨⟨by norm_num, by decide, hsel, hρ₁, hρ₂, hρ₃, hV_upper, hV_lower, hl_lower⟩,
    hcompat_fail, hsub_fail⟩

end Papers.arxiv_2111_00597
