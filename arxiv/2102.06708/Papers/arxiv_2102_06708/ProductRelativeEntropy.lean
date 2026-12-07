module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: K. R. Parthasarathy,
"A pedagogical note on the computation of relative entropy of two n-mode gaussian states",
arXiv:2102.06708 (v2), https://arxiv.org/abs/2102.06708. Original paper copyright (c) 2021
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06708.EntropyDecomposition
public import Papers.arxiv_2102_06708.ModeMarginals
public import Papers.arxiv_2102_06708.PiTensorMarginals

import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
import TauCeti.Analysis.InnerProductSpace.L2.Pi

/-!
# Pure-State Divergence (Lemma 1), Infinite-Entropy Witness, and Product States (Lemma 2)

Hilbert-space and finite-dimensional matrix formalizations of Section 5 Lemmas 1 and 2
(Eq. 5.1–5.7) of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy
of two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `opCrossEntropy_rankOne_eq_top`, `opRelativeEntropy_rankOne_eq_top`,
  `isHermitian_pureProjector`, `pureProjector_mulVec`, `trace_mul_pureProjector`,
  `relativeEntropy_pureProjector_eq_top`: **Lemma 1** (Eq. 5.1–5.3).
* `exists_isDensityOp_infinite_entropy_opRelativeEntropy_self_eq_zero`: density operator on
  `BosonFockSpace 1` with infinite von Neumann entropy and `opRelativeEntropy ρ ρ = 0`.
* `opCrossEntropy_eq_top_of_eigenbasis`, `opCrossEntropy_eq_toEReal_tsum_of_eigenbasis`:
  general spectral evaluation and support dichotomy for `opCrossEntropy`.
* `opCrossEntropy_piTensorProdOp`, `opRelativeEntropy_piTensorProdOp`,
  `opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp`,
  `opCrossEntropy_isoConjCLM`, `piBosonFockEquiv`, `piBosonFockEquiv_coe_tprod`,
  `piBosonFockEquiv_symm_fockBasis`, `piBosonFockEquiv_conj_piTensorLiftOp`,
  `piBosonFockEquiv_conj_piTensorProdOp`, `piTensorMarginalOp_conj_piBosonFockEquiv_symm`,
  `opCrossEntropy_modeProdOp`, `opRelativeEntropy_modeProdOp`,
  `opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp`,
  `log_piKronecker_eq_sum_subsystemLift`, `trace_mul_log_piKronecker`,
  `relativeEntropy_piKronecker`: **Lemma 2** (Eq. 5.4–5.7).
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder MatrixOrder ENNReal NNReal InnerProductSpace
  TensorProduct PiTensorProduct

namespace Papers.arxiv_2102_06708

/-! ### 1. Lemma 1 and infinite-entropy counterexample -/

section Lemma1AndWitness

private abbrev tcSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (H →L[ℂ] H) :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

private theorem mem_tc_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    B ∘L A ∈ tcSub H :=
  ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
    (by simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA) B

private theorem mem_tc_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    A ∘L B ∈ tcSub H :=
  ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    (by simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA) B

private theorem rankOne_comp_rankOne_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : H} :
    rankOne ℂ u u ∘L rankOne ℂ v v = ⟪u, v⟫_ℂ • rankOne ℂ u v := by
  ext x; simp [InnerProductSpace.rankOne_apply, smul_smul, mul_comm]

private theorem isPositive_proj_comp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A P : H →L[ℂ] H}
    (hA : A.IsPositive) (hP : IsStarProjection P) (hcomm : Commute P A) : (P ∘L A).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, show P ∘L A = P * A * star P by
    calc P ∘L A = (P * P) * A := by rw [hP.isIdempotentElem.eq]; rfl
      _ = P * (A * P) := by rw [mul_assoc, hcomm.eq]
      _ = P * A * star P := by rw [hP.isSelfAdjoint.star_eq, mul_assoc]]
  exact star_right_conjugate_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA) P

private theorem re_operatorTrace_comp_cfc_log_add_rankOne {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (hA : A ∈ tcSub H)
    {ψ : H} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    -RCLike.re (A ∘L cfc (fun t : ℝ ↦ Real.log (t + ε)) (rankOne ℂ ψ ψ)).operatorTrace =
      (-Real.log ε) * (RCLike.re A.operatorTrace - RCLike.re ⟪ψ, A ψ⟫_ℂ) -
        Real.log (1 + ε) * RCLike.re ⟪ψ, A ψ⟫_ℂ := by
  let P : H →L[ℂ] H := rankOne ℂ ψ ψ
  have hP_sa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  have hP_idemp : P * P = P := by
    change P ∘L P = P
    rw [rankOne_comp_rankOne_self, inner_self_eq_norm_sq_to_K, hψ]; simp [P]
  have hf_cont : ContinuousOn (fun t : ℝ ↦ Real.log (t + ε)) (spectrum ℝ P) :=
    ContinuousOn.log (by fun_prop) fun t ht ↦ by
      have hP0 : 0 ≤ P := (show P = star P * P by rw [hP_sa.star_eq, hP_idemp]) ▸
        star_mul_self_nonneg P
      linarith [(StarOrderedRing.nonneg_iff_spectrum_nonneg P hP_sa).mp hP0 t ht]
  have hL_eq : cfc (fun t : ℝ ↦ Real.log (t + ε)) P =
      (Real.log (1 + ε) - Real.log ε : ℂ) • P + (Real.log ε : ℂ) • 1 := by
    refine ContinuousLinearMap.ext fun x ↦ ?_; let w : H := x - ⟪ψ, x⟫_ℂ • ψ
    have hPψ : P ψ = (1 : ℂ) • ψ := by
      simp [P, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ]
    have hPw : P w = (0 : ℂ) • w := by
      simp [P, w, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hψ]
    conv_lhs => rw [show x = ⟪ψ, x⟫_ℂ • ψ + w from by simp [w], map_add, map_smul,
      IsSelfAdjoint.cfc_apply_of_apply_eq_smul hP_sa hPψ _ hf_cont,
      IsSelfAdjoint.cfc_apply_of_apply_eq_smul hP_sa hPw _ hf_cont]
    simp only [zero_add, add_apply, smul_apply, P, InnerProductSpace.rankOne_apply, w,
      smul_sub, smul_smul, one_apply_eq_self]
    rw [sub_mul, sub_smul]; module
  have hAP_eq : A ∘L P = rankOne ℂ (A ψ) ψ := by ext x; simp [P, InnerProductSpace.rankOne_apply]
  have htr : (A ∘L cfc (fun t : ℝ ↦ Real.log (t + ε)) P).operatorTrace =
      (Real.log (1 + ε) - Real.log ε : ℂ) * ⟪ψ, A ψ⟫_ℂ + (Real.log ε : ℂ) * A.operatorTrace := by
    rw [hL_eq, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_smul, show A ∘L (1 : H →L[ℂ] H) = A from mul_one A,
      ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
        (Submodule.smul_mem _ _ (hAP_eq ▸ ContinuousLinearMap.rankOne_mem_traceClass (A ψ) ψ))
        (Submodule.smul_mem _ _ hA), ContinuousLinearMap.operatorTrace_smul,
      ContinuousLinearMap.operatorTrace_smul, hAP_eq, ContinuousLinearMap.operatorTrace_rankOne]
  rw [htr, map_add]; simp [RCLike.re_to_complex, ← Complex.ofReal_sub]; ring

private theorem iSup_log_asymp_eq_top (f : ℝ → ℝ) (C : ℝ) {d s : ℝ}
    (hd : 0 < d) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hf : ∀ ⦃ε : ℝ⦄, 0 < ε → (-Real.log ε) * d - Real.log (1 + ε) * s + C ≤ f ε) :
    (⨆ ε : {ε : ℝ // 0 < ε}, ((f ε.1 : ℝ) : EReal)) = ⊤ := by
  rw [EReal.eq_top_iff_forall_lt]; intro M
  set K : ℝ := max 1 ((|M - C| + 2) / d); let ε : ℝ := Real.exp (-K)
  have hε : 0 < ε := Real.exp_pos _
  have hε1 : ε ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_left 1 ((|M - C| + 2) / d)])
  have hlog1 : Real.log (1 + ε) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ε)]
  have h1 : |M - C| + 2 ≤ K * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  have h2 : Real.log (1 + ε) * s ≤ 1 := by nlinarith
  have hfe := hf hε; simp only [ε, Real.log_exp, neg_neg] at hfe
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith [le_abs_self (M - C)]))
    (le_iSup (fun δ' : {δ' : ℝ // 0 < δ'} ↦ ((f δ'.1 : ℝ) : EReal)) ⟨ε, hε⟩)

/-- **Lemma 1, cross-entropy divergence**: if `ρ` is a density operator, `‖ψ‖ = 1`,
and `Re ⟪ψ, ρ ψ⟫ < 1`, then `opCrossEntropy ρ |ψ⟩⟨ψ| = ⊤`. -/
theorem opCrossEntropy_rankOne_eq_top {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ρ : H →L[ℂ] H} {ψ : H} (hρ : IsDensityOp ρ) (hψ : ‖ψ‖ = 1)
    (hlt : RCLike.re ⟪ψ, ρ ψ⟫_ℂ < 1) : opCrossEntropy ρ (rankOne ℂ ψ ψ) = ⊤ := by
  rw [opCrossEntropy_def]
  refine iSup_log_asymp_eq_top
    (fun ε ↦ -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) (rankOne ℂ ψ ψ)).operatorTrace)
    0 (sub_pos.mpr hlt) (hρ.isPositive.re_inner_nonneg_right ψ) hlt.le fun ε hε ↦ ?_
  have hv := re_operatorTrace_comp_cfc_log_add_rankOne hρ.mem_traceClass hψ hε
  rw [hρ.operatorTrace, RCLike.one_re] at hv; linarith

/-- **Lemma 1 (Eq. 5.1–5.3)**: if `ρ` is a density operator (with no finite-entropy
assumption), `‖ψ‖ = 1`, and `Re ⟪ψ, ρ ψ⟫ < 1`, then `opRelativeEntropy ρ |ψ⟩⟨ψ| = ⊤`. -/
theorem opRelativeEntropy_rankOne_eq_top {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {ρ : H →L[ℂ] H} {ψ : H}
    (hρ : IsDensityOp ρ) (hψ : ‖ψ‖ = 1) (hlt : RCLike.re ⟪ψ, ρ ψ⟫_ℂ < 1) :
    opRelativeEntropy ρ (rankOne ℂ ψ ψ) = ⊤ := by
  classical
  obtain ⟨s, b, lam, _, _, hsum, hTb⟩ := exists_eigenbasis_of_isDensityOp hρ
  obtain ⟨F, hF⟩ := (hsum.eventually (lt_mem_nhds hlt)).exists
  let P : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (b i) (b i)
  have hP := isFiniteRankCommProj_finset_rankOne b hTb F
  have hP_spec := (isFiniteRankCommProj_def ρ P).mp hP; let Q : H →L[ℂ] H := 1 - P
  have hQ_sa : IsSelfAdjoint Q := (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hP_spec.1.isSelfAdjoint
  have hQ_idemp : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, hP_spec.1.isIdempotentElem.eq]
    abel
  have hPψ_nonneg :=
    (isPositive_proj_comp hρ.isPositive hP_spec.1 hP_spec.2.1).re_inner_nonneg_right ψ
  have hQψ_nonneg := (isPositive_proj_comp hρ.isPositive ⟨hQ_idemp, hQ_sa⟩
    ((Commute.one_left ρ).sub_left hP_spec.2.1)).re_inner_nonneg_right ψ
  have hPψ_le : RCLike.re ⟪ψ, (P ∘L ρ) ψ⟫_ℂ ≤ RCLike.re ⟪ψ, ρ ψ⟫_ℂ := by
    have hre := congrArg RCLike.re (congrArg (inner ℂ ψ)
      (show (P ∘L ρ) ψ + (Q ∘L ρ) ψ = ρ ψ by simp [Q]))
    rw [inner_add_right, map_add] at hre; linarith
  have hP_tr : RCLike.re (P ∘L ρ).operatorTrace = ∑ i ∈ F, lam i := by
    rw [operatorTrace_finset_rankOne_comp b F ρ, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  set pψ : ℝ := RCLike.re ⟪ψ, (P ∘L ρ) ψ⟫_ℂ; set trP : ℝ := RCLike.re (P ∘L ρ).operatorTrace
  let C : ℝ := -RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace - trP +
    RCLike.re (P ∘L rankOne ℂ ψ ψ).operatorTrace
  have hproj_top : opRelEntropyProj P ρ (rankOne ℂ ψ ψ) = ⊤ := by
    rw [opRelEntropyProj_def]
    refine iSup_log_asymp_eq_top (fun ε ↦ -RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace -
      RCLike.re (P ∘L ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) (rankOne ℂ ψ ψ)).operatorTrace -
      RCLike.re (P ∘L ρ).operatorTrace + RCLike.re (P ∘L rankOne ℂ ψ ψ).operatorTrace)
      C (d := trP - pψ) (s := pψ) (by linarith) hPψ_nonneg (by linarith) fun ε hε ↦ ?_
    have hv := re_operatorTrace_comp_cfc_log_add_rankOne (mem_tc_right hP_spec.2.2 ρ) hψ hε
    rw [ContinuousLinearMap.comp_assoc] at hv; dsimp only [C, trP, pψ, P]; linarith
  exact top_le_iff.mp (hproj_top ▸ opRelativeEntropy_def ρ (rankOne ℂ ψ ψ) ▸ le_iSup
    (fun P' : {P' : H →L[ℂ] H // IsFiniteRankCommProj ρ P'} ↦
      opRelEntropyProj P'.1 ρ (rankOne ℂ ψ ψ)) ⟨P, hP⟩)

section MatrixLemma1

variable {ι : Type*}

theorem isHermitian_pureProjector (ψ : ι → ℂ) : (pureProjector ψ).IsHermitian := by
  ext i j; simp [pureProjector_def, vecMulVec_apply, mul_comm]

variable [Fintype ι]

theorem pureProjector_mulVec (ψ v : ι → ℂ) :
    (pureProjector ψ).mulVec v = (dotProduct (star ψ) v) • ψ := by
  ext i; simp only [pureProjector_def, mulVec, dotProduct, vecMulVec_apply, Pi.star_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem trace_mul_pureProjector (ρ : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    (ρ * pureProjector ψ).trace = dotProduct (star ψ) (ρ.mulVec ψ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureProjector_apply,
    dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable [DecidableEq ι]

/-- **Matrix Lemma 1 (Eq. 5.1–5.3)**: for any finite-dimensional density matrix
`ρ` and unit vector `ψ` with `Re ⟨ψ | ρ | ψ⟩ < 1`, `Matrix.relativeEntropy ρ |ψ⟩⟨ψ| = ⊤`. -/
theorem relativeEntropy_pureProjector_eq_top {ρ : Matrix ι ι ℂ} {ψ : ι → ℂ}
    (hρ : ρ.IsDensityMatrix) (hψ : dotProduct (star ψ) ψ = 1)
    (h_lt : (dotProduct (star ψ) (ρ.mulVec ψ)).re < 1) :
    Matrix.relativeEntropy ρ (pureProjector ψ) = ⊤ := by
  rw [Matrix.relativeEntropy_eq_top_iff]; intro hker
  have hρ_eq (v : ι → ℂ) : ρ.mulVec v = (ρ * pureProjector ψ).mulVec v := by
    let c : ℂ := dotProduct (star ψ) v
    have hw_ker : (v - c • ψ) ∈ LinearMap.ker (pureProjector ψ).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, pureProjector_mulVec,
        show dotProduct (star ψ) (v - c • ψ) = 0 by simp [c, dotProduct_sub, dotProduct_smul, hψ],
        zero_smul]
    have hv : ρ.mulVec v = c • ρ.mulVec ψ := sub_eq_zero.mp
      (by simpa [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_smul] using hker hw_ker)
    rw [hv, ← mulVec_mulVec, pureProjector_mulVec, mulVec_smul]
  have hmat : ρ = ρ * pureProjector ψ := by
    ext i j; simpa [mulVec_single] using congrFun (hρ_eq (Pi.single j 1)) i
  have htr : (dotProduct (star ψ) (ρ.mulVec ψ)).re = 1 := by
    rw [← trace_mul_pureProjector, ← hmat, hρ.trace, Complex.one_re]
  linarith

end MatrixLemma1

private def invMaxLogPow (p n : ℕ) : ℝ := ((max n 2 : ℕ) * (Real.log (max n 2 : ℕ)) ^ p)⁻¹

private theorem invMaxLogPow_nonneg_mono (p : ℕ) :
    (∀ n, 0 ≤ invMaxLogPow p n) ∧
      (∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → invMaxLogPow p n ≤ invMaxLogPow p m) := by
  refine ⟨fun n ↦ inv_nonneg.mpr (mul_nonneg (by positivity) (pow_nonneg (Real.log_pos
      (by exact_mod_cast lt_of_lt_of_le (by decide) (le_max_right n 2))).le p)),
    fun m n _ hmn ↦ ?_⟩
  have hle : (max m 2 : ℕ) ≤ max n 2 := max_le_max hmn le_rfl
  have hlogm : 0 < Real.log (max m 2 : ℕ) :=
    Real.log_pos (by exact_mod_cast lt_of_lt_of_le (by decide) (le_max_right m 2))
  exact inv_anti₀ (mul_pos (by positivity) (pow_pos hlogm p)) (mul_le_mul (by exact_mod_cast hle)
    (pow_le_pow_left₀ hlogm.le (Real.log_le_log (by positivity) (by exact_mod_cast hle)) p)
    (pow_nonneg hlogm.le p) (by positivity))

private theorem invMaxLogPow_condensed (p k : ℕ) :
    (2 : ℝ) ^ (k + 1) * invMaxLogPow p (2 ^ (k + 1)) =
      (Real.log 2)⁻¹ ^ p * (((k + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
  have hk2 : 2 ≤ 2 ^ (k + 1) := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_succ (Nat.zero_le k))
  dsimp only [invMaxLogPow]; rw [max_eq_left hk2, show ((2 ^ (k + 1) : ℕ) : ℝ) = (2 : ℝ) ^ (k + 1)
    from by push_cast; rfl, Real.log_pow, mul_pow, mul_inv, mul_inv, inv_pow]
  field_simp [show (2 : ℝ) ^ (k + 1) ≠ 0 by positivity,
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

/-- Existence of a density operator `ρ` on `BosonFockSpace 1` with infinite von Neumann entropy
(`¬HasFiniteVonNeumannEntropy ρ`) and vanishing self-relative entropy `opRelativeEntropy ρ ρ = 0`.
-/
theorem exists_isDensityOp_infinite_entropy_opRelativeEntropy_self_eq_zero :
    ∃ ρ : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1,
      IsDensityOp ρ ∧ ¬HasFiniteVonNeumannEntropy ρ ∧ opRelativeEntropy ρ ρ = 0 := by
  have hsum2 : Summable fun k : ℕ ↦ invMaxLogPow 2 (k + 2) := by
    have hpow2 := (((Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)).comp_injective
      Nat.succ_injective).mul_left ((Real.log 2)⁻¹ ^ 2)
    have hcond : Summable fun k : ℕ ↦ (2 : ℝ) ^ k * invMaxLogPow 2 (2 ^ k) := by
      rw [← summable_nat_add_iff 1]; exact hpow2.congr fun k ↦ (invMaxLogPow_condensed 2 k).symm
    exact ((summable_condensed_iff_of_nonneg (invMaxLogPow_nonneg_mono 2).1
      (invMaxLogPow_nonneg_mono 2).2).mp hcond).comp_injective (add_left_injective 2)
  have hnsum1 : ¬Summable fun k : ℕ ↦ invMaxLogPow 1 (k + 2) := fun hs ↦ by
    have hcond := (summable_condensed_iff_of_nonneg (invMaxLogPow_nonneg_mono 1).1
      (invMaxLogPow_nonneg_mono 1).2).mpr ((summable_nat_add_iff 2).mp hs)
    rw [← summable_nat_add_iff 1] at hcond
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff (f := fun k : ℕ ↦ 1 / (k : ℝ))
      1).mp ((hcond.mul_left (Real.log 2)).congr fun k ↦ by
        rw [invMaxLogPow_condensed 1 k, pow_one, pow_one, one_div]
        field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']))
  have hpos2 (k : ℕ) : 0 < invMaxLogPow 2 (k + 2) := by
    simp only [invMaxLogPow, max_eq_left (by omega : 2 ≤ k + 2), Nat.cast_add, Nat.cast_ofNat]
    exact inv_pos.mpr (mul_pos (by positivity)
      (sq_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2)))))
  let C : ℝ := ∑' k : ℕ, invMaxLogPow 2 (k + 2)
  have hC_pos : 0 < C := hsum2.tsum_pos (fun k ↦ (hpos2 k).le) 0 (hpos2 0)
  let c : ℝ := C⁻¹; have hc_pos : 0 < c := inv_pos.mpr hC_pos
  let w : (Fin 1 → ℕ) → ℝ := fun m ↦ c * invMaxLogPow 2 (m 0 + 2)
  let e1 : ℕ ≃ (Fin 1 → ℕ) := (Equiv.funUnique (Fin 1) ℕ).symm
  have hw0 (m : Fin 1 → ℕ) : 0 ≤ w m := mul_nonneg hc_pos.le (hpos2 (m 0)).le
  have hw_sum : HasSum w 1 := e1.hasSum_iff.mp <| by
    have h1 := hsum2.hasSum.mul_left c; rw [inv_mul_cancel₀ hC_pos.ne'] at h1
    exact h1.congr_fun fun k ↦ by simp [w, e1]
  have hw_abs : Summable fun m : Fin 1 → ℕ ↦ |w m| :=
    hw_sum.summable.congr fun m ↦ (abs_of_nonneg (hw0 m)).symm
  let ρ : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1 := fockDiagOp w
  have hρ : IsDensityOp ρ := isDensityOp_def ρ ▸ ⟨isPositive_fockDiagOp hw_abs hw0,
    fockDiagOp_mem_traceClass hw_abs,
    by rw [operatorTrace_fockDiagOp hw_abs]; simpa using (hw_sum.mapL Complex.ofRealCLM).tsum_eq⟩
  have hw1 (m : Fin 1 → ℕ) : w m ≤ 1 := hw_sum.tsum_eq ▸ hw_sum.summable.le_tsum m fun j _ ↦ hw0 j
  have hnot_fin : ¬HasFiniteVonNeumannEntropy ρ := by
    rw [hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis hρ.isSelfAdjoint (fockBasis 1)
      hw0 hw1 (fockDiagOp_apply_fockBasis hw_abs)]
    intro hs; rw [← e1.summable_iff] at hs
    have hs' : Summable fun k : ℕ ↦ Real.negMulLog (c * invMaxLogPow 2 (k + 2)) :=
      hs.congr fun k ↦ by simp [w, e1]
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Real.exp (max 1 (2 * |Real.log c|)))
    have hle_tail (k : ℕ) : invMaxLogPow 1 (k + K₀ + 2) ≤
        (2 / c) * Real.negMulLog (c * invMaxLogPow 2 (k + K₀ + 2)) := by
      let M : ℝ := ((k + K₀ + 2 : ℕ) : ℝ)
      have hm_eq (p : ℕ) : invMaxLogPow p (k + K₀ + 2) = (M * (Real.log M) ^ p)⁻¹ := by
        simp [invMaxLogPow, M]
      have hM_pos : 0 < M := by positivity
      have hlog_ge : max 1 (2 * |Real.log c|) ≤ Real.log M := (Real.le_log_iff_exp_le hM_pos).mpr
        (hK₀.trans (by dsimp only [M]; exact_mod_cast (by omega : K₀ ≤ k + K₀ + 2)))
      have hlog_ge1 : 1 ≤ Real.log M := (le_max_left _ _).trans hlog_ge
      have hlog_ne : Real.log M ≠ 0 := by linarith
      have hlog_c : -(1 / 2) * Real.log M ≤ -Real.log c := by
        have h1 : 2 * |Real.log c| ≤ Real.log M := (le_max_right _ _).trans hlog_ge
        linarith [le_abs_self (Real.log c)]
      have hneglog : (1 / 2) * Real.log M ≤ -Real.log (c * invMaxLogPow 2 (k + K₀ + 2)) := by
        rw [hm_eq 2, Real.log_mul hc_pos.ne' (inv_ne_zero (by positivity)),
          Real.log_inv (M * Real.log M ^ 2), Real.log_mul hM_pos.ne' (pow_ne_zero 2 hlog_ne),
          Real.log_pow]; push_cast; linarith [Real.log_nonneg hlog_ge1]
      have hmul := mul_le_mul_of_nonneg_left hneglog (mul_nonneg hc_pos.le (hpos2 (k + K₀)).le)
      rw [show (c * invMaxLogPow 2 (k + K₀ + 2)) * (-Real.log (c * invMaxLogPow 2 (k + K₀ + 2))) =
          Real.negMulLog (c * invMaxLogPow 2 (k + K₀ + 2)) by rw [Real.negMulLog]; ring,
        show (c * invMaxLogPow 2 (k + K₀ + 2)) * ((1 / 2) * Real.log M) =
          (c / 2) * invMaxLogPow 1 (k + K₀ + 2) by
          rw [hm_eq 2, hm_eq 1, pow_one]; field_simp [hM_pos.ne', hlog_ne]] at hmul
      have hdiv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / c)
      rwa [← mul_assoc, show (2 / c) * (c / 2) = 1 by field_simp [hc_pos.ne'], one_mul] at hdiv
    exact hnsum1 ((summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le
      (fun k ↦ (invMaxLogPow_nonneg_mono 1).1 _) hle_tail
      (((summable_nat_add_iff K₀).mpr hs').mul_left _)))
  exact ⟨ρ, hρ, hnot_fin, opRelativeEntropy_self hρ⟩

end Lemma1AndWitness

/-! ### 2. General cross-entropy evaluation and Lemma 2 -/

section Lemma2

/-- Divergence criterion for `opCrossEntropy ρ σ`: if `B` is an eigenbasis of `σ` with
eigenvalues `0 ≤ ν j ≤ 1` and some `j₀` satisfies `0 < Re ⟪B j₀, ρ (B j₀)⟫` and `ν j₀ = 0`, then
`opCrossEntropy ρ σ = ⊤`. -/
theorem opCrossEntropy_eq_top_of_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j)
    (hex : ∃ j : κ, 0 < RCLike.re ⟪B j, ρ (B j)⟫_ℂ ∧ ν j = 0) : opCrossEntropy ρ σ = ⊤ := by
  let p : κ → ℝ := fun j ↦ RCLike.re ⟪B j, ρ (B j)⟫_ℂ
  have hp0 (j : κ) : 0 ≤ p j := hρ.isPositive.re_inner_nonneg_right (B j)
  obtain ⟨j₀, hpj₀, hνj₀⟩ := hex
  have hp_sum := hasSum_re_diag hρ.mem_traceClass B; rw [hρ.operatorTrace, RCLike.one_re] at hp_sum
  have hpj₀1 : p j₀ ≤ 1 := hp_sum.tsum_eq ▸ hp_sum.summable.le_tsum j₀ fun j _ ↦ hp0 j
  rw [opCrossEntropy_def]; refine iSup_log_asymp_eq_top
    (fun ε ↦ -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace)
    0 hpj₀ (by linarith : 0 ≤ 1 - p j₀) (by linarith) fun ε hε ↦ ?_
  have h1 := hp_sum.mul_right (Real.log (1 + ε)); rw [one_mul] at h1
  have hdiff : HasSum (fun j : κ ↦ p j * (Real.log (1 + ε) - Real.log (ν j + ε)))
      (Real.log (1 + ε) +
        (-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace)) := by
    refine (h1.add (hasSum_re_diag_mul_log_add hρ hσ_sa B hν0 hB hε)).congr_fun fun j ↦ ?_
    dsimp only [p]; ring
  have hge := hdiff.summable.le_tsum j₀ fun j _ ↦ mul_nonneg (hp0 j)
    (sub_nonneg.mpr (Real.log_le_log (by linarith [hν0 j]) (by linarith [hν1 j])))
  rw [hdiff.tsum_eq, hνj₀, zero_add] at hge; linarith

/-- General spectral evaluation of `opCrossEntropy ρ σ` in an orthonormal eigenbasis `B` of `σ`
with eigenvalues `0 ≤ ν j ≤ 1` when `ν j = 0 → Re ⟪B j, ρ (B j)⟫ = 0`. -/
theorem opCrossEntropy_eq_toEReal_tsum_of_eigenbasis {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hν1 : ∀ j, ν j ≤ 1) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j)
    (hsupp : ∀ j : κ, ν j = 0 → RCLike.re ⟪B j, ρ (B j)⟫_ℂ = 0) : opCrossEntropy ρ σ =
      (∑' j : κ, ENNReal.ofReal (RCLike.re ⟪B j, ρ (B j)⟫_ℂ * (-Real.log (ν j)))).toEReal := by
  let S : Set H := {v | ∃ j : κ, ν j = 0 ∧ v = B j}
  let K : Submodule ℂ H := (Submodule.span ℂ S).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let σ' : H →L[ℂ] H := σ + K.starProjection; let ν' : κ → ℝ := fun j ↦ if ν j = 0 then 1 else ν j
  have hσ'_sa : IsSelfAdjoint σ' := hσ_sa.add (isSelfAdjoint_starProjection K)
  have hν'_pos (j : κ) : 0 < ν' j := by
    by_cases h : ν j = 0
    · simp [ν', h]
    · dsimp only [ν']; rw [ite_eq_right h]; exact lt_of_le_of_ne (hν0 j) (Ne.symm h)
  have hν'_le (j : κ) : ν' j ≤ 1 := by by_cases h : ν j = 0 <;> simp [ν', h, hν1 j]
  have hK_ev (j : κ) : K.starProjection (B j) = if ν j = 0 then B j else 0 := by
    by_cases h : ν j = 0
    · exact (ite_eq_left h).symm ▸ Submodule.starProjection_eq_self_iff.mpr
        (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, h, rfl⟩))
    · rw [ite_eq_right h, Submodule.starProjection_apply_eq_zero_iff]
      refine (Submodule.mem_orthogonal _ _).mpr fun u hu ↦ inner_eq_zero_symm.mpr ?_
      have hu' : u ∈ (Submodule.span ℂ {B j})ᗮ := Submodule.topologicalClosure_minimal
        (Submodule.span ℂ S) (Submodule.span_le.mpr fun _ ⟨i, hi, heq⟩ ↦
          (Submodule.mem_orthogonal _ _).mpr fun w hw ↦ by
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
            rw [heq, inner_smul_left, inner_eq_zero_symm.mpr
              (B.orthonormal.2 (by rintro rfl; exact h hi)), mul_zero])
        (Submodule.span ℂ {B j}).isClosed_orthogonal hu
      exact (Submodule.mem_orthogonal _ _).mp hu' _ (Submodule.subset_span rfl)
  have hB' (j : κ) : σ' (B j) = (ν' j : ℂ) • B j := by
    simp only [σ', add_apply, hB j, hK_ev j, ν']; by_cases h : ν j = 0 <;> simp [h]
  have hcross_eq : opCrossEntropy ρ σ = opCrossEntropy ρ σ' := by
    rw [opCrossEntropy_def, opCrossEntropy_def]; refine iSup_congr fun ⟨ε, hε⟩ ↦ ?_
    rw [re_operatorTrace_comp_cfc_log_add_eq_tsum hρ hσ_sa B hν0 hB hε,
      re_operatorTrace_comp_cfc_log_add_eq_tsum hρ hσ'_sa B (fun j ↦ (hν'_pos j).le) hB' hε]
    exact congrArg _ (tsum_congr fun j ↦ by by_cases h : ν j = 0 <;> simp [ν', h, hsupp j])
  rw [hcross_eq, opCrossEntropy_eq_toEReal_tsum_of_pos_eigenbasis hρ hσ'_sa B hν'_pos hν'_le hB']
  exact congrArg _ (tsum_congr fun j ↦ by by_cases h : ν j = 0 <;> simp [ν', h, hsupp j])

private theorem ereal_coe_ennreal_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ((∑ i ∈ s, f i : ℝ≥0∞) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  induction s using Finset.cons_induction <;> simp_all [EReal.coe_ennreal_add]

private theorem piTensorProdOp_marginal_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)] {κ : ι → Type*}
    (B : ∀ k : ι, HilbertBasis (κ k) ℂ (H k))
    {ρ : UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] k, H k)}
    (hρ : IsDensityOp ρ) (k : ι) (m : κ k) :
    HasSum (fun r : {r : ∀ j, κ j // r k = m} ↦
        RCLike.re ⟪piHilbertBasis B r.1, ρ (piHilbertBasis B r.1)⟫_ℂ)
      (RCLike.re ⟪B k m, piTensorMarginalOp k ρ (B k m)⟫_ℂ) := by
  classical
  let E := piHilbertBasis B
  let Q : H k →L[ℂ] H k := rankOne ℂ (B k m) (B k m)
  have hlhs : (Q ∘L piTensorMarginalOp k ρ).operatorTrace =
      ⟪B k m, piTensorMarginalOp k ρ (B k m)⟫_ℂ := by
    rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
        (piTensorMarginalOp_mem_traceClass k hρ.mem_traceClass) Q,
      show piTensorMarginalOp k ρ ∘L Q = rankOne ℂ (piTensorMarginalOp k ρ (B k m)) (B k m) from
        ContinuousLinearMap.ext fun x ↦ by simp [Q, InnerProductSpace.rankOne_apply],
      ContinuousLinearMap.operatorTrace_rankOne]
  have hhas_E := hasSum_re_diag (mem_tc_left hρ.mem_traceClass (piTensorLiftOp k Q)) E
  rw [← operatorTrace_comp_piTensorMarginalOp k hρ.mem_traceClass Q, hlhs] at hhas_E
  have hLQ (r : ∀ j, κ j) : piTensorLiftOp k Q (E r) = if r k = m then E r else 0 := by
    rw [show E r = piHilbertBasis B r from rfl, piHilbertBasis_apply, piTensorLiftOp_coe_tprod]
    by_cases h : r k = m
    · subst h; rw [ite_eq_left rfl, show Q (B k (r k)) = B k (r k) by
        simp [Q, InnerProductSpace.rankOne_apply, (B k).orthonormal.1 (r k)],
        Function.update_eq_self]
    · rw [ite_eq_right h, show Q (B k (r k)) = 0 by
        simp [Q, InnerProductSpace.rankOne_apply, (B k).orthonormal.2 (Ne.symm h)],
        show (⨂ₜ[ℂ] i, Function.update (fun j ↦ B j (r j)) k 0 i : ⨂[ℂ] i, H i) = 0 from
          (PiTensorProduct.tprod ℂ).map_coord_zero k (Function.update_self k 0 _),
        UniformSpace.Completion.coe_zero]
  have hhadj : (piTensorLiftOp k Q).adjoint = piTensorLiftOp k Q := by
    rw [piTensorLiftOp_adjoint, InnerProductSpace.adjoint_rankOne]
  have hterm_E (r : ∀ j, κ j) : (if r k = m then RCLike.re ⟪E r, ρ (E r)⟫_ℂ else 0) =
      RCLike.re ⟪E r, (piTensorLiftOp k Q ∘L ρ) (E r)⟫_ℂ := by
    conv_rhs =>
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hhadj, hLQ r]
    by_cases h : r k = m <;> simp [h]
  exact ((hasSum_subtype_iff_of_support_subset (s := {r : ∀ j, κ j | r k = m}) fun r hr ↦ by
    by_contra hmem; exact hr (ite_eq_right hmem)).mpr (hhas_E.congr_fun hterm_E)).congr_fun
    fun r ↦ (ite_eq_left (show r.1 k = m from r.2)).symm

private theorem opCrossEntropy_piTensorProdOp_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)] {κ : ι → Type*}
    {ρ : UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] k, H k)}
    {σ : ∀ k : ι, H k →L[ℂ] H k}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : ι, IsDensityOp (σ k))
    (B : ∀ k : ι, HilbertBasis (κ k) ℂ (H k))
    {ν : ∀ k, κ k → ℝ} (hν0 : ∀ k m, 0 ≤ ν k m) (hν1 : ∀ k m, ν k m ≤ 1)
    (hB : ∀ k m, σ k (B k m) = (ν k m : ℂ) • B k m) :
    opCrossEntropy ρ (piTensorProdOp σ) =
      ∑ k : ι, opCrossEntropy (piTensorMarginalOp k ρ) (σ k) := by
  let E := piHilbertBasis B
  let N (r : ∀ k : ι, κ k) := ∏ k : ι, ν k (r k)
  have hN0 (r) : 0 ≤ N r := Finset.prod_nonneg fun k _ ↦ hν0 k (r k)
  have hN1 (r) : N r ≤ 1 := Finset.prod_le_one₀ (fun k _ ↦ hν0 k (r k)) (fun k _ ↦ hν1 k (r k))
  have hprod_sa := isSelfAdjoint_piTensorProdOp fun k ↦ (hσ k).isSelfAdjoint
  have hE (r) : piTensorProdOp σ (E r) = (N r : ℂ) • E r :=
    piTensorProdOp_piHilbertBasis_apply B hB r
  let P (r : ∀ k : ι, κ k) := RCLike.re ⟪E r, ρ (E r)⟫_ℂ
  let p (k : ι) (m : κ k) := RCLike.re ⟪B k m, piTensorMarginalOp k ρ (B k m)⟫_ℂ
  have hP0 (r) : 0 ≤ P r := hρ.isPositive.re_inner_nonneg_right (E r)
  have hp_hasSum (k m) := piTensorProdOp_marginal_hasSum B hρ k m
  have hex_iff : (∃ r, 0 < P r ∧ N r = 0) ↔ ∃ k : ι, ∃ m : κ k, 0 < p k m ∧ ν k m = 0 := by
    refine ⟨fun ⟨r, hPr, hNr⟩ ↦ ?_, fun ⟨k, m, hpkm, hνkm⟩ ↦ ?_⟩
    · obtain ⟨k, _, hνk⟩ := Finset.prod_eq_zero_iff.mp hNr
      exact ⟨k, r k, hPr.trans_le (((hp_hasSum k (r k)).summable.le_tsum ⟨r, rfl⟩
        fun x _ ↦ hP0 x.1).trans_eq (hp_hasSum k (r k)).tsum_eq), hνk⟩
    · by_contra hall; push Not at hall
      have hp0 : p k m = 0 := (hp_hasSum k m).tsum_eq.symm.trans <|
        (tsum_congr fun r : {r : ∀ j, κ j // r k = m} ↦ le_antisymm (not_lt.mp fun hPr ↦
          hall r.1 hPr (Finset.prod_eq_zero (Finset.mem_univ k) (by rw [r.2, hνkm])))
            (hP0 r.1)).trans tsum_zero
      linarith
  by_cases hex : ∃ r, 0 < P r ∧ N r = 0
  · obtain ⟨k₀, m₀, hpkm₀, hνkm₀⟩ := hex_iff.mp hex
    rw [opCrossEntropy_eq_top_of_eigenbasis hρ hprod_sa E hN0 hN1 hE hex]
    exact (top_unique ((opCrossEntropy_eq_top_of_eigenbasis (isDensityOp_piTensorMarginalOp k₀ hρ)
      (hσ k₀).isSelfAdjoint (B k₀) (hν0 k₀) (hν1 k₀) (hB k₀) ⟨m₀, hpkm₀, hνkm₀⟩).symm.trans_le
      (Finset.single_le_sum (fun k _ ↦ opCrossEntropy_nonneg (isDensityOp_piTensorMarginalOp k hρ)
        (hσ k)) (Finset.mem_univ k₀)))).symm
  · have hsupp_lhs (r) (hNr : N r = 0) : P r = 0 :=
      le_antisymm (not_lt.mp fun hPr ↦ hex ⟨r, hPr, hNr⟩) (hP0 r)
    have hsupp_rhs (k : ι) (m : κ k) (hν : ν k m = 0) : p k m = 0 :=
      le_antisymm (not_lt.mp fun hpkm ↦ hex (hex_iff.mpr ⟨k, m, hpkm, hν⟩))
        ((isDensityOp_piTensorMarginalOp k hρ).isPositive.re_inner_nonneg_right (B k m))
    have hRHS (k : ι) := opCrossEntropy_eq_toEReal_tsum_of_eigenbasis
      (isDensityOp_piTensorMarginalOp k hρ) (hσ k).isSelfAdjoint (B k) (hν0 k) (hν1 k) (hB k)
      (hsupp_rhs k)
    rw [opCrossEntropy_eq_toEReal_tsum_of_eigenbasis hρ hprod_sa E hN0 hN1 hE hsupp_lhs]
    simp_rw [hRHS]; rw [← ereal_coe_ennreal_finset_sum]; congr 1
    have hterm_eq (r : ∀ k : ι, κ k) : ENNReal.ofReal (P r * (-Real.log (N r))) =
        ∑ k : ι, ENNReal.ofReal (P r * (-Real.log (ν k (r k)))) := by
      rcases eq_or_lt_of_le (hP0 r) with hPr0 | hPr_pos
      · simp [← hPr0]
      · have hν_ne (k : ι) : ν k (r k) ≠ 0 := fun h0 ↦
          hex ⟨r, hPr_pos, Finset.prod_eq_zero (Finset.mem_univ k) h0⟩
        rw [show -Real.log (N r) = ∑ k : ι, (-Real.log (ν k (r k))) from by
            dsimp only [N]; rw [Real.log_prod fun k _ ↦ hν_ne k, Finset.sum_neg_distrib],
          Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        exact fun k _ ↦ mul_nonneg hPr_pos.le
          (neg_nonneg.mpr (Real.log_nonpos (hν0 k (r k)) (hν1 k (r k))))
    change ∑' r, ENNReal.ofReal (P r * (-Real.log (N r))) =
      ∑ k : ι, ∑' m : κ k, ENNReal.ofReal (p k m * (-Real.log (ν k m)))
    simp_rw [hterm_eq]; rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← tsum_fiberwise (fun r : ∀ j, κ j ↦ ENNReal.ofReal (P r * (-Real.log (ν k (r k)))))
      (fun r ↦ r k)]
    refine tsum_congr fun m ↦ ?_
    have hp_enn := (congrArg ENNReal.ofReal (hp_hasSum k m).tsum_eq).symm.trans
      (ENNReal.ofReal_tsum_of_nonneg (fun r ↦ hP0 r.1) (hp_hasSum k m).summable)
    have hfiber : (∑' r : {r : ∀ j, κ j // r k = m},
        ENNReal.ofReal (P r.1 * (-Real.log (ν k (r.1 k))))) = ENNReal.ofReal (-Real.log (ν k m)) *
          ∑' r : {r : ∀ j, κ j // r k = m}, ENNReal.ofReal (P r.1) :=
      (tsum_congr fun r ↦ by rw [r.2, ENNReal.ofReal_mul (hP0 r.1), mul_comm]).trans
        ENNReal.tsum_mul_left
    change (∑' r : {r : ∀ j, κ j // r k = m},
      ENNReal.ofReal (P r.1 * (-Real.log (ν k (r.1 k))))) = _
    rw [hfiber, ← hp_enn, ← ENNReal.ofReal_mul (neg_nonneg.mpr (Real.log_nonpos (hν0 k m)
      (hν1 k m)))]; simp only [p, mul_comm]

/-- **Lemma 2 (Eq. 5.4–5.7)** on arbitrary Hilbert tensor products: for any density
operator $\rho$ on `UniformSpace.Completion (⨂[ℂ] k : ι, H k)` and any family of density
operators $\sigma_k$ on $H_k$, $H(\rho, \bigotimes_k \sigma_k) = \sum_{k} H(\rho_k, \sigma_k)$. -/
theorem opCrossEntropy_piTensorProdOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)]
    {ρ : UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] k, H k)}
    {σ : ∀ k : ι, H k →L[ℂ] H k}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : ι, IsDensityOp (σ k)) :
    opCrossEntropy ρ (piTensorProdOp σ) =
      ∑ k : ι, opCrossEntropy (piTensorMarginalOp k ρ) (σ k) := by
  choose κ B ν hν0 hν1 _ hB using fun k : ι ↦ exists_eigenbasis_of_isDensityOp (hσ k)
  exact opCrossEntropy_piTensorProdOp_aux hρ hσ B hν0 hν1 hB

/-- **Lemma 2 (Eq. 5.4–5.7)** relative-entropy decomposition on arbitrary Hilbert
tensor products: for any finite-entropy density operator $\rho$ on
`UniformSpace.Completion (⨂[ℂ] k : ι, H k)` and any family of density operators $\sigma_k$ on
$H_k$, $S(\rho \parallel \bigotimes_k \sigma_k) = -S(\rho) + \sum_{k} H(\rho_k, \sigma_k)$.
(See `opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp` for the unconditional
version without `HasFiniteVonNeumannEntropy ρ`.) -/
theorem opRelativeEntropy_piTensorProdOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)]
    {ρ : UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] k, H k)}
    {σ : ∀ k : ι, H k →L[ℂ] H k}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : ι, IsDensityOp (σ k))
    (hfin : HasFiniteVonNeumannEntropy ρ) :
    opRelativeEntropy ρ (piTensorProdOp σ) =
      (-opVonNeumannEntropy ρ : EReal) +
        ∑ k : ι, opCrossEntropy (piTensorMarginalOp k ρ) (σ k) := by
  rw [opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy hρ (isDensityOp_piTensorProdOp hσ) hfin,
    opCrossEntropy_piTensorProdOp hρ hσ]

/-- **Lemma 2 (Eq. 5.4–5.7)** unconditional relative-entropy identity on arbitrary
Hilbert tensor products: for **any** density operator $\rho$ on
`UniformSpace.Completion (⨂[ℂ] k : ι, H k)` (without assuming `HasFiniteVonNeumannEntropy ρ`)
and any family of density operators $\sigma_k$ on $H_k$,
$S(\rho \parallel \bigotimes_k \sigma_k) + S_{\mathrm{ext}}(\rho) =
\sum_{k} H(\rho_k, \sigma_k)$. -/
theorem opRelativeEntropy_add_opVonNeumannEntropyEReal_piTensorProdOp
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)]
    {ρ : UniformSpace.Completion (⨂[ℂ] k, H k) →L[ℂ]
      UniformSpace.Completion (⨂[ℂ] k, H k)}
    {σ : ∀ k : ι, H k →L[ℂ] H k}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : ι, IsDensityOp (σ k)) :
    opRelativeEntropy ρ (piTensorProdOp σ) + opVonNeumannEntropyEReal ρ =
      ∑ k : ι, opCrossEntropy (piTensorMarginalOp k ρ) (σ k) := by
  rw [opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy hρ
    (isDensityOp_piTensorProdOp hσ), opCrossEntropy_piTensorProdOp hρ hσ]

section UnitaryBridge

private def isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) : H₂ →L[ℂ] H₂ :=
  U.toLinearIsometry.toContinuousLinearMap ∘L A ∘L
    U.symm.toLinearIsometry.toContinuousLinearMap

private theorem isoConjCLM_apply {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) (x : H₂) :
    isoConjCLM U A x = U (A (U.symm x)) := rfl

private theorem isoConjCLM_comp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A B : H₁ →L[ℂ] H₁) :
    isoConjCLM U (A ∘L B) = isoConjCLM U A ∘L isoConjCLM U B := by
  ext x; simp [isoConjCLM_apply]

private theorem isoConjCLM_isoConjCLM_symm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₂ →L[ℂ] H₂) :
    isoConjCLM U (isoConjCLM U.symm A) = A := by
  ext x; simp [isoConjCLM_apply]

private theorem adjoint_linearIsometryEquiv_toCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  calc ⟪x, U y⟫_ℂ = ⟪U (U.symm x), U y⟫_ℂ := by rw [U.apply_symm_apply]
    _ = ⟪U.symm x, y⟫_ℂ := U.inner_map_map _ _

private theorem adjoint_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (A : H₁ →L[ℂ] H₁) :
    (isoConjCLM U A).adjoint = isoConjCLM U A.adjoint := by
  simp only [isoConjCLM, ContinuousLinearMap.adjoint_comp,
    adjoint_linearIsometryEquiv_toCLM U, adjoint_linearIsometryEquiv_toCLM U.symm,
    U.symm_symm, ContinuousLinearMap.comp_assoc]

private def isoConjStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (H₁ →L[ℂ] H₁) ≃⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) where
  toFun := isoConjCLM U
  invFun := isoConjCLM U.symm
  left_inv T := by ext x; simp [isoConjCLM_apply]
  right_inv T := by ext x; simp [isoConjCLM_apply]
  map_mul' A B := isoConjCLM_comp U A B
  map_add' A B := by ext x; simp [isoConjCLM_apply]
  map_smul' c T := by ext x; simp [isoConjCLM_apply]
  map_star' T := by
    simp only [ContinuousLinearMap.star_eq_adjoint, adjoint_isoConjCLM]

private theorem continuous_isoConjStarAlgEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) :
    Continuous (isoConjStarAlgEquiv U : (H₁ →L[ℂ] H₁) → (H₂ →L[ℂ] H₂)) := by
  let uL := U.toLinearIsometry.toContinuousLinearMap
  let uR := U.symm.toLinearIsometry.toContinuousLinearMap
  let φ : (H₁ →L[ℂ] H₁) →L[ℂ] (H₂ →L[ℂ] H₂) :=
    (ContinuousLinearMap.compL ℂ H₂ H₁ H₂ uL).comp
      ((ContinuousLinearMap.compL ℂ H₂ H₁ H₁).flip uR)
  exact φ.continuous

private theorem isoConjCLM_cfc {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) (f : ℝ → ℝ) (T : H₁ →L[ℂ] H₁) :
    isoConjCLM U (cfc f T) = cfc f (isoConjCLM U T) := by
  let Φ : (H₁ →L[ℂ] H₁) →⋆ₐ[ℂ] (H₂ →L[ℂ] H₂) := (isoConjStarAlgEquiv U).toStarAlgHom
  have hspec : spectrum ℝ (isoConjStarAlgEquiv U T) = spectrum ℝ T :=
    AlgEquiv.spectrum_eq ((isoConjStarAlgEquiv U).toAlgEquiv.restrictScalars ℝ) T
  have hsa : IsSelfAdjoint (isoConjStarAlgEquiv U T) ↔ IsSelfAdjoint T := by
    refine ⟨fun h ↦ ?_, fun h ↦ h.map (isoConjStarAlgEquiv U)⟩
    have h' := h.map (isoConjStarAlgEquiv U).symm
    simpa using h'
  change Φ (cfc f T) = cfc f (isoConjStarAlgEquiv U T)
  by_cases hT : IsSelfAdjoint T
  · by_cases hf : ContinuousOn f (spectrum ℝ T)
    · exact Φ.map_cfc f T hf (continuous_isoConjStarAlgEquiv U) hT (hsa.mpr hT)
    · have hf' : ¬ContinuousOn f (spectrum ℝ (isoConjStarAlgEquiv U T)) := by rwa [hspec]
      rw [cfc_apply_of_not_continuousOn T hf, cfc_apply_of_not_continuousOn _ hf', map_zero]
  · have hT' : ¬IsSelfAdjoint (isoConjStarAlgEquiv U T) := mt hsa.mp hT
    rw [cfc_apply_of_not_predicate T hT, cfc_apply_of_not_predicate _ hT', map_zero]

private theorem isoConjCLM_mem_traceClass {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} (hA : A ∈ tcSub H₁) :
    isoConjCLM U A ∈ tcSub H₂ := by
  have hA' : A.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA
  have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
    U.toLinearIsometry.toContinuousLinearMap A U.symm.toLinearIsometry.toContinuousLinearMap
  have hlt : (isoConjCLM U A).nuclearENorm < ∞ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hA') (by simp))
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hlt

private theorem operatorTrace_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {A : H₁ →L[ℂ] H₁} (hA : A ∈ tcSub H₁) :
    (isoConjCLM U A).operatorTrace = A.operatorTrace := by
  have hA' : A.nuclearENorm < ∞ := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA
  have hle := ContinuousLinearMap.nuclearENorm_comp_comp_le
    U.toLinearIsometry.toContinuousLinearMap A (ContinuousLinearMap.id ℂ H₁)
  rw [ContinuousLinearMap.comp_id] at hle
  have hlt : (U.toLinearIsometry.toContinuousLinearMap ∘L A).nuclearENorm < ∞ :=
    lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hA') (by simp))
  have h1 : U.toLinearIsometry.toContinuousLinearMap ∘L A ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₂).finiteSubmodule := by
    simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hlt
  have hcomm := ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass h1
    U.symm.toLinearIsometry.toContinuousLinearMap
  have hcancel : U.symm.toLinearIsometry.toContinuousLinearMap ∘L
      (U.toLinearIsometry.toContinuousLinearMap ∘L A) = A := by
    ext x; simp
  rw [hcancel] at hcomm
  rw [isoConjCLM, ← ContinuousLinearMap.comp_assoc]
  exact hcomm.symm

private theorem isDensityOp_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {ρ : H₁ →L[ℂ] H₁} (hρ : IsDensityOp ρ) :
    IsDensityOp (isoConjCLM U ρ) := by
  rw [isDensityOp_def]; refine ⟨?_, isoConjCLM_mem_traceClass U hρ.mem_traceClass, ?_⟩
  · rw [ContinuousLinearMap.isPositive_iff']
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_isoConjCLM,
        ← ContinuousLinearMap.star_eq_adjoint, hρ.isSelfAdjoint.star_eq]
    · rw [isoConjCLM_apply]
      have hpos := ((ContinuousLinearMap.isPositive_iff' ρ).mp hρ.isPositive).2 (U.symm x)
      rwa [← U.inner_map_map, U.apply_symm_apply] at hpos
  · exact (operatorTrace_isoConjCLM U hρ.mem_traceClass).trans hρ.operatorTrace

/-- Unitary equivalence invariance of regularized quantum cross-entropy `opCrossEntropy` under an
arbitrary linear isometric equivalence `U : H₁ ≃ₗᵢ[ℂ] H₂` whenever `ρ` is trace-class. -/
theorem opCrossEntropy_isoConjCLM {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) {ρ : H₁ →L[ℂ] H₁}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H₁ H₁).finiteSubmodule)
    (σ : H₁ →L[ℂ] H₁) :
    opCrossEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)
      (U.toLinearIsometry.toContinuousLinearMap ∘L σ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) =
      opCrossEntropy ρ σ := by
  rw [opCrossEntropy_def, opCrossEntropy_def]
  refine iSup_congr fun ε ↦ congrArg ((↑) : ℝ → EReal) ?_
  change -RCLike.re (isoConjCLM U ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε.1))
    (isoConjCLM U σ)).operatorTrace = _
  rw [← isoConjCLM_cfc U, ← isoConjCLM_comp U,
    operatorTrace_isoConjCLM U (mem_tc_right hρ _)]

private def hilbertBasisReindex {ι ι' 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (e : ι ≃ ι') : HilbertBasis ι' 𝕜 E :=
  HilbertBasis.mk (v := b ∘ e.symm)
    ⟨fun i ↦ b.orthonormal.1 (e.symm i), fun {_ _} h ↦ b.orthonormal.2 (e.symm.injective.ne h)⟩
    (by rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ, b.dense_span])

private theorem hilbertBasisReindex_apply {ι ι' 𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (b : HilbertBasis ι 𝕜 E) (e : ι ≃ ι') (i : ι') :
    hilbertBasisReindex b e i = b (e.symm i) :=
  congrFun (HilbertBasis.coe_mk _ _) i

/-- Canonical unitary equivalence identifying the completed `n`-fold tensor product
`UniformSpace.Completion (⨂[ℂ] _ : Fin n, BosonFockSpace 1)` with `BosonFockSpace n`, sending
each pure Fock tensor `⨂ₜ j, |m j⟩` to `fockBasis n m`. -/
def piBosonFockEquiv (n : ℕ) :
    UniformSpace.Completion (⨂[ℂ] _ : Fin n, BosonFockSpace 1) ≃ₗᵢ[ℂ] BosonFockSpace n :=
  (piHilbertBasis (fun _ : Fin n ↦
    hilbertBasisReindex (fockBasis 1) (Equiv.funUnique (Fin 1) ℕ))).repr.trans
      (fockBasis n).repr.symm

private theorem piBosonFockEquiv_def (n : ℕ) :
    piBosonFockEquiv n =
      (piHilbertBasis (fun _ : Fin n ↦
        hilbertBasisReindex (fockBasis 1) (Equiv.funUnique (Fin 1) ℕ))).repr.trans
          (fockBasis n).repr.symm := rfl

@[simp]
theorem piBosonFockEquiv_coe_tprod {n : ℕ} (x : Fin n → BosonFockSpace 1) :
    piBosonFockEquiv n
        ((⨂ₜ[ℂ] j : Fin n, x j : ⨂[ℂ] _ : Fin n, BosonFockSpace 1) :
          UniformSpace.Completion (⨂[ℂ] _ : Fin n, BosonFockSpace 1)) =
      TauCeti.L2piMul fun j : Fin n ↦ modeOneEquiv (x j) := by
  apply (fockBasis n).repr.injective; ext m
  rw [piBosonFockEquiv_def, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.apply_symm_apply, piHilbertBasis_repr_coe_tprod]
  conv_rhs => rw [HilbertBasis.repr_apply_apply, fockBasis_def,
    TauCeti.hermiteFunctionPiBasis_apply, TauCeti.inner_L2piMul]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [HilbertBasis.repr_apply_apply, hilbertBasisReindex_apply,
    ← modeOneEquiv_fockBasis (fun _ ↦ m j), modeOneEquiv.inner_map_map]
  rfl

@[simp]
theorem piBosonFockEquiv_symm_fockBasis (n : ℕ) (m : Fin n → ℕ) :
    (piBosonFockEquiv n).symm (fockBasis n m) =
      ((⨂ₜ[ℂ] j : Fin n, fockBasis 1 (fun _ ↦ m j) :
          ⨂[ℂ] _ : Fin n, BosonFockSpace 1) :
        UniformSpace.Completion (⨂[ℂ] _ : Fin n, BosonFockSpace 1)) := by
  refine (piBosonFockEquiv n).symm_apply_eq.mpr ?_
  rw [piBosonFockEquiv_coe_tprod]
  simp_rw [modeOneEquiv_fockBasis]
  rw [fockBasis_def, TauCeti.hermiteFunctionPiBasis_apply]

private theorem ext_fockBasis {n : ℕ} {A B : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (h : ∀ m : Fin n → ℕ, A (fockBasis n m) = B (fockBasis n m)) : A = B :=
  ContinuousLinearMap.ext fun ψ ↦ ((fockBasis n).hasSum_repr ψ).mapL A |>.unique
    ((((fockBasis n).hasSum_repr ψ).mapL B).congr_fun fun m ↦ by rw [map_smul, map_smul, h m])

theorem piBosonFockEquiv_conj_piTensorLiftOp {n : ℕ} (k : Fin n)
    (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) :
    (piBosonFockEquiv n).toLinearIsometry.toContinuousLinearMap ∘L
        piTensorLiftOp k A ∘L
        (piBosonFockEquiv n).symm.toLinearIsometry.toContinuousLinearMap =
      modeLiftOp k A := by
  refine ext_fockBasis fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, piBosonFockEquiv_symm_fockBasis,
    piTensorLiftOp_coe_tprod, piBosonFockEquiv_coe_tprod]
  have hupd :
      (fun j : Fin n ↦ modeOneEquiv (Function.update (fun i ↦ fockBasis 1 (fun _ ↦ m i)) k
          (A (fockBasis 1 (fun _ ↦ m k))) j)) =
        Function.update (fun i ↦ TauCeti.hermiteFunctionLp ℂ (m i)) k
          (modeOneEquiv (A (modeOneEquiv.symm (TauCeti.hermiteFunctionLp ℂ (m k))))) := by
    refine funext fun j ↦ ?_
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [hupd, ← modeLiftOp_L2piMul, ← TauCeti.hermiteFunctionPiBasis_apply, ← fockBasis_def]

theorem piBosonFockEquiv_conj_piTensorProdOp {n : ℕ}
    (σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)) :
    (piBosonFockEquiv n).toLinearIsometry.toContinuousLinearMap ∘L
        piTensorProdOp σ ∘L
        (piBosonFockEquiv n).symm.toLinearIsometry.toContinuousLinearMap =
      modeProdOp σ := by
  refine ext_fockBasis fun m ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, piBosonFockEquiv_symm_fockBasis,
    piTensorProdOp_coe_tprod, piBosonFockEquiv_coe_tprod]
  have hfn :
      (fun j : Fin n ↦ modeOneEquiv (σ j (fockBasis 1 (fun _ ↦ m j)))) =
        fun j : Fin n ↦ modeOneEquiv
          (σ j (modeOneEquiv.symm (TauCeti.hermiteFunctionLp ℂ (m j)))) :=
    funext fun j ↦ by rw [modeOneEquiv_symm_hermiteFunctionLp]
  rw [hfn, ← modeProdOp_L2piMul, ← TauCeti.hermiteFunctionPiBasis_apply, ← fockBasis_def]

theorem piTensorMarginalOp_conj_piBosonFockEquiv_symm {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule) :
    piTensorMarginalOp k
        ((piBosonFockEquiv n).symm.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
          (piBosonFockEquiv n).toLinearIsometry.toContinuousLinearMap) =
      modeMarginalOp k ρ := by
  let U := piBosonFockEquiv n
  let ρ' := isoConjCLM U.symm ρ
  have hρ' : ρ' ∈ tcSub _ := isoConjCLM_mem_traceClass U.symm hρ
  have hm₁ : piTensorMarginalOp k ρ' ∈ tcSub _ := piTensorMarginalOp_mem_traceClass k hρ'
  have hm₂ : modeMarginalOp k ρ ∈ tcSub _ := modeMarginalOp_mem_traceClass k hρ
  have harg : (piBosonFockEquiv n).symm.toLinearIsometry.toContinuousLinearMap ∘L ρ ∘L
      (piBosonFockEquiv n).toLinearIsometry.toContinuousLinearMap = ρ' := by
    simp only [ρ', isoConjCLM, U, U.symm_symm]
  rw [harg]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
  let Q : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1 := rankOne ℂ x y
  have hQ₁ : (Q ∘L piTensorMarginalOp k ρ').operatorTrace =
      ⟪y, piTensorMarginalOp k ρ' x⟫_ℂ := by
    rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hm₁ Q,
      show piTensorMarginalOp k ρ' ∘L Q = rankOne ℂ (piTensorMarginalOp k ρ' x) y from
        ContinuousLinearMap.ext fun z ↦ by simp [Q, InnerProductSpace.rankOne_apply],
      ContinuousLinearMap.operatorTrace_rankOne]
  have hQ₂ : (Q ∘L modeMarginalOp k ρ).operatorTrace = ⟪y, modeMarginalOp k ρ x⟫_ℂ := by
    rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hm₂ Q,
      show modeMarginalOp k ρ ∘L Q = rankOne ℂ (modeMarginalOp k ρ x) y from
        ContinuousLinearMap.ext fun z ↦ by simp [Q, InnerProductSpace.rankOne_apply],
      ContinuousLinearMap.operatorTrace_rankOne]
  rw [← hQ₁, ← hQ₂, operatorTrace_comp_piTensorMarginalOp k hρ' Q,
    operatorTrace_comp_modeMarginalOp k hρ Q,
    ← operatorTrace_isoConjCLM U (mem_tc_left hρ' (piTensorLiftOp k Q)),
    isoConjCLM_comp]
  have hL : isoConjCLM U (piTensorLiftOp k Q) = modeLiftOp k Q :=
    piBosonFockEquiv_conj_piTensorLiftOp k Q
  have hR : isoConjCLM U ρ' = ρ := by
    simpa [ρ', isoConjCLM, U, U.symm_symm] using isoConjCLM_isoConjCLM_symm U ρ
  rw [hL, hR]

end UnitaryBridge

/-- **Lemma 2 (Eq. 5.4–5.7)** on `BosonFockSpace n`: for any $n$-mode density
operator $\rho$ and any family of 1-mode density operators $\sigma_k$ (including pure/vacuum
states), $H(\rho, \bigotimes_{k=0}^{n-1} \sigma_k) = \sum_{k=0}^{n-1} H(\rho_k, \sigma_k)$. -/
theorem opCrossEntropy_modeProdOp {n : ℕ} {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : Fin n, IsDensityOp (σ k)) :
    opCrossEntropy ρ (modeProdOp σ) =
      ∑ k : Fin n, opCrossEntropy (modeMarginalOp k ρ) (σ k) := by
  let U := piBosonFockEquiv n
  let ρ' := isoConjCLM U.symm ρ
  have hρ' : IsDensityOp ρ' := isDensityOp_isoConjCLM U.symm hρ
  have hconj_ρ : isoConjCLM U ρ' = ρ := by
    simpa [ρ', isoConjCLM, U, U.symm_symm] using isoConjCLM_isoConjCLM_symm U ρ
  have hconj_σ : isoConjCLM U (piTensorProdOp σ) = modeProdOp σ :=
    piBosonFockEquiv_conj_piTensorProdOp σ
  conv_lhs => rw [← hconj_ρ, ← hconj_σ]
  change opCrossEntropy
      (U.toLinearIsometry.toContinuousLinearMap ∘L ρ' ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap)
      (U.toLinearIsometry.toContinuousLinearMap ∘L piTensorProdOp σ ∘L
        U.symm.toLinearIsometry.toContinuousLinearMap) = _
  rw [opCrossEntropy_isoConjCLM U hρ'.mem_traceClass (piTensorProdOp σ),
    opCrossEntropy_piTensorProdOp hρ' hσ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmarg : piTensorMarginalOp k ρ' = modeMarginalOp k ρ := by
    simpa [ρ', isoConjCLM, U, U.symm_symm] using
      piTensorMarginalOp_conj_piBosonFockEquiv_symm k hρ.mem_traceClass
  rw [hmarg]

/-- **Lemma 2 (Eq. 5.4–5.7)** relative-entropy decomposition on `BosonFockSpace n`:
for any finite-entropy density operator $\rho$ and any 1-mode density operators $\sigma_k$,
$S(\rho \parallel \bigotimes_{k=0}^{n-1} \sigma_k) =
-S(\rho) + \sum_{k=0}^{n-1} H(\rho_k, \sigma_k)$.
(See `opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp` for the unconditional version
without `HasFiniteVonNeumannEntropy ρ`.) -/
theorem opRelativeEntropy_modeProdOp {n : ℕ}
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : Fin n, IsDensityOp (σ k))
    (hfin : HasFiniteVonNeumannEntropy ρ) :
    opRelativeEntropy ρ (modeProdOp σ) =
      (-opVonNeumannEntropy ρ : EReal) +
        ∑ k : Fin n, opCrossEntropy (modeMarginalOp k ρ) (σ k) := by
  rw [opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy hρ (isDensityOp_modeProdOp hσ) hfin,
    opCrossEntropy_modeProdOp hρ hσ]

/-- **Lemma 2 (Eq. 5.4–5.7)** unconditional relative-entropy identity on
`BosonFockSpace n`: for **any** $n$-mode density operator $\rho$ (without assuming
`HasFiniteVonNeumannEntropy ρ`) and any 1-mode density operators $\sigma_k$,
$S(\rho \parallel \bigotimes_{k=0}^{n-1} \sigma_k) + S_{\mathrm{ext}}(\rho) =
\sum_{k=0}^{n-1} H(\rho_k, \sigma_k)$. -/
theorem opRelativeEntropy_add_opVonNeumannEntropyEReal_modeProdOp {n : ℕ}
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)}
    (hρ : IsDensityOp ρ) (hσ : ∀ k : Fin n, IsDensityOp (σ k)) :
    opRelativeEntropy ρ (modeProdOp σ) + opVonNeumannEntropyEReal ρ =
      ∑ k : Fin n, opCrossEntropy (modeMarginalOp k ρ) (σ k) := by
  rw [opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy hρ
    (isDensityOp_modeProdOp hσ), opCrossEntropy_modeProdOp hρ hσ]

section MatrixLemma2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]

/-- **Matrix Eq. (5.5)** in Lemma 2:
$\log(\bigotimes_k \sigma_k) = \sum_k \mathrm{subsystemLift}\,k\,(\log \sigma_k)$. -/
theorem log_piKronecker_eq_sum_subsystemLift {σ : ∀ k, Matrix (α k) (α k) ℂ}
    (hσ : ∀ k, (σ k).PosDef) :
    cfc Real.log (Matrix.piKronecker σ) =
      ∑ k : ι, Matrix.subsystemLift k (cfc Real.log (σ k)) := by
  rw [Matrix.PosDef.cfc_log_piKronecker hσ, Matrix.multiKroneckerSum_def]

/-- **Matrix Eq. (5.6)** in Lemma 2:
$\mathrm{Tr}(\rho \log(\bigotimes_k \sigma_k)) = \sum_k \mathrm{Tr}(\rho_k \log \sigma_k)$. -/
theorem trace_mul_log_piKronecker (ρ : Matrix (∀ k, α k) (∀ k, α k) ℂ)
    {σ : ∀ k, Matrix (α k) (α k) ℂ} (hσ : ∀ k, (σ k).PosDef) :
    (ρ * cfc Real.log (Matrix.piKronecker σ)).trace =
      ∑ k : ι, (Matrix.marginal k ρ * cfc Real.log (σ k)).trace := by
  rw [Matrix.PosDef.cfc_log_piKronecker hσ]
  exact Matrix.trace_mul_multiKroneckerSum (fun k ↦ cfc Real.log (σ k)) (fun _ ↦ rfl)

/-- **Matrix Lemma 2 (Eq. 5.4–5.7)**:
$S(\rho \parallel \bigotimes_k \sigma_k) = -S(\rho) - \sum_k \mathrm{Tr}(\rho_k \log \sigma_k)$. -/
theorem relativeEntropy_piKronecker {ρ : Matrix (∀ k, α k) (∀ k, α k) ℂ}
    (hρ : ρ.IsHermitian) {σ : ∀ k, Matrix (α k) (α k) ℂ} (hσ : ∀ k, (σ k).PosDef) :
    Matrix.relativeEntropy ρ (Matrix.piKronecker σ) =
      ((-ρ.vonNeumannEntropy -
          ∑ k : ι, RCLike.re (Matrix.marginal k ρ * cfc Real.log (σ k)).trace : ℝ) :
        EReal) := by
  have hker : LinearMap.ker (Matrix.piKronecker σ).mulVecLin ≤ LinearMap.ker ρ.mulVecLin := by
    rw [LinearMap.ker_eq_bot.mpr (Matrix.PosDef.piKronecker hσ).mulVec_injective]; exact bot_le
  rw [hρ.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, trace_mul_log_piKronecker ρ hσ, map_sum]

end MatrixLemma2

end Lemma2

end Papers.arxiv_2102_06708
