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

public import Papers.arxiv_2102_06708.GaussianOperators
public import Papers.arxiv_2102_06708.OperatorEntropy

import PaperLib.Analysis.OperatorIdeal.PartialTrace
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic

/-!
# Entropy Decomposition and Spectral Diagonalization of Trace-Class Operators

Hilbert-space spectral diagonalization and entropy decomposition $S(\rho \parallel \sigma) =
-S(\rho) + H(\rho, \sigma)$ for Section 5 of K. R. Parthasarathy, *"A pedagogical note on the
computation of relative entropy of two $n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `isPositive_of_eigenbasis`, `hasSum_re_diag`, `exists_eigenbasis_of_isPositive_mem_traceClass`,
  `exists_eigenbasis_of_isDensityOp`: spectral decomposition and trace summation in orthonormal
  eigenbases.
* `opCrossEntropy_nonneg`, `opCrossEntropy_eq_top_of_not_hasFiniteVonNeumannEntropy`:
  nonnegativity `0 ≤ opCrossEntropy ρ σ` and divergence for infinite-entropy density operators.
* `opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy`,
  `opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy`: conditional and unconditional
  entropy–cross-entropy decompositions.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder MatrixOrder ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2102_06708

section Decomposition

private abbrev tcSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (H →L[ℂ] H) :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem mem_tc_left {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    B ∘L A ∈ tcSub H :=
  ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
    (by simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA) B

private theorem mem_tc_right {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    A ∘L B ∈ tcSub H :=
  ContinuousLinearMap.comp_right_mem_traceClass_of_nuclearENorm_lt_top
    (by simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA) B

private def relProjVal (P ρ σ : H →L[ℂ] H) (ε : ℝ) : ℝ :=
  -RCLike.re (P ∘L cfc Real.negMulLog ρ).operatorTrace -
    RCLike.re (P ∘L ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace -
    RCLike.re (P ∘L ρ).operatorTrace + RCLike.re (P ∘L σ).operatorTrace

omit [CompleteSpace H] in
private theorem hasSum_inner_of_eigenbasis {κ : Type*} (B : HilbertBasis κ ℂ H)
    {T : H →L[ℂ] H} {ν : κ → ℝ} (hB : ∀ j, T (B j) = (ν j : ℂ) • B j) (v : H) :
    HasSum (fun j : κ ↦ ((‖⟪B j, v⟫_ℂ‖ ^ 2 * ν j : ℝ) : ℂ)) ⟪v, T v⟫_ℂ := by
  refine ((T.hasSum_smul_repr_of_apply_eq_smul B (fun j ↦ (ν j : ℂ)) hB v).mapL
    (innerSL ℂ v)).congr_fun fun j ↦ ?_
  change _ = ⟪v, (ν j : ℂ) • B.repr v j • B j⟫_ℂ
  rw [B.repr_apply_apply, inner_smul_right, inner_smul_right, mul_comm ⟪B j, v⟫_ℂ _,
    ← inner_conj_symm v (B j), Complex.conj_mul']; push_cast; ring

omit [CompleteSpace H] in
private theorem hasSum_re_inner_of_eigenbasis {κ : Type*} (B : HilbertBasis κ ℂ H)
    {T : H →L[ℂ] H} {ν : κ → ℝ} (hB : ∀ j, T (B j) = (ν j : ℂ) • B j) (v : H) :
    HasSum (fun j : κ ↦ ‖⟪B j, v⟫_ℂ‖ ^ 2 * ν j) (RCLike.re ⟪v, T v⟫_ℂ) :=
  ((hasSum_inner_of_eigenbasis B hB v).mapL RCLike.reCLM).congr_fun fun k ↦ by
    rw [RCLike.reCLM_apply, RCLike.re_to_complex, Complex.ofReal_re]

theorem isPositive_of_eigenbasis {κ : Type*} {T : H →L[ℂ] H}
    (hT_sa : IsSelfAdjoint T) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hB : ∀ j, T (B j) = (ν j : ℂ) • B j) : T.IsPositive := by
  refine (ContinuousLinearMap.isPositive_iff_complex T).mpr fun x ↦ ?_
  have hsum := hasSum_re_inner_of_eigenbasis B hB x
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    hT_sa.star_eq, ← (hasSum_inner_of_eigenbasis B hB x).tsum_eq,
    show (∑' j, ((‖⟪B j, x⟫_ℂ‖ ^ 2 * ν j : ℝ) : ℂ)) =
      ((∑' j, ‖⟪B j, x⟫_ℂ‖ ^ 2 * ν j : ℝ) : ℂ) from by
        simpa only [Complex.ofRealCLM_apply] using
          (hsum.summable.hasSum.mapL Complex.ofRealCLM).tsum_eq]
  exact ⟨rfl, tsum_nonneg fun j ↦ mul_nonneg (sq_nonneg _) (hν0 j)⟩

theorem hasSum_re_diag {κ : Type*} {T : H →L[ℂ] H}
    (hT : T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (b : HilbertBasis κ ℂ H) :
    HasSum (fun j : κ ↦ RCLike.re ⟪b j, T (b j)⟫_ℂ) (RCLike.re T.operatorTrace) := by
  have hre := (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hT b).hasSum.mapL
    RCLike.reCLM
  rwa [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hT b] at hre

theorem exists_eigenbasis_of_isPositive_mem_traceClass {T : H →L[ℂ] H}
    (hT_pos : T.IsPositive)
    (hT_mem :
      T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (lam : s → ℝ),
      (∀ i, 0 ≤ lam i) ∧ HasSum lam (RCLike.re T.operatorTrace) ∧
      (∀ i, T (b i) = (lam i : ℂ) • b i) := by
  obtain ⟨s, b, nu, hb_coe, hev⟩ := ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector
    (T.isCompactOperator_of_nuclearENorm_ne_top (by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule, lt_top_iff_ne_top] using hT_mem))
    hT_pos.isSymmetric
  let lam : s → ℝ := fun i ↦ RCLike.re (nu i)
  have hTb (i : s) : T (b i) = (lam i : ℂ) • b i := by
    rw [show (lam i : ℂ) = nu i by
      simpa [lam] using RCLike.conj_eq_iff_re.mp (hT_pos.isSymmetric.conj_eigenvalue_eq_self
        (Module.End.hasEigenvalue_of_hasEigenvector (hev i))), hb_coe]
    exact (hev i).apply_eq_smul
  have hdiag (i : s) : RCLike.re ⟪b i, T (b i)⟫_ℂ = lam i := by
    rw [hTb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  exact ⟨s, b, lam, fun i ↦ hdiag i ▸ hT_pos.re_inner_nonneg_right (b i),
    (hasSum_re_diag hT_mem b).congr_fun fun i ↦ (hdiag i).symm, hTb⟩

theorem exists_eigenbasis_of_isDensityOp {ρ : H →L[ℂ] H} (hρ : IsDensityOp ρ) :
    ∃ (s : Set H) (b : HilbertBasis s ℂ H) (lam : s → ℝ),
      (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i ≤ 1) ∧ HasSum lam 1 ∧
      (∀ i, ρ (b i) = (lam i : ℂ) • b i) := by
  obtain ⟨s, b, lam, h0, hsum, hTb⟩ :=
    exists_eigenbasis_of_isPositive_mem_traceClass hρ.isPositive hρ.mem_traceClass
  rw [hρ.operatorTrace, RCLike.one_re] at hsum
  exact ⟨s, b, lam, h0, fun i ↦ hsum.tsum_eq ▸ hsum.summable.le_tsum i fun j _ ↦ h0 j,
    hsum, hTb⟩

theorem hasSum_re_diag_mul_log_add {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j) {ε : ℝ} (hε : 0 < ε) :
    HasSum (fun j : κ ↦ RCLike.re ⟪B j, ρ (B j)⟫_ℂ * (-Real.log (ν j + ε)))
      (-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace) := by
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 ≤ x := (StarOrderedRing.nonneg_iff_spectrum_nonneg σ hσ_sa).mp
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_of_eigenbasis hσ_sa B hν0 hB))
  let L := cfc (fun x : ℝ ↦ Real.log (x + ε)) σ
  have hLB (j : κ) : L (B j) = (Real.log (ν j + ε) : ℂ) • B j :=
    IsSelfAdjoint.cfc_apply_of_apply_eq_smul hσ_sa (hB j) _
      (ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspec x hx])
  have hsum := hasSum_re_diag (mem_tc_left hρ.mem_traceClass L) B
  rw [ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hρ.mem_traceClass L] at hsum
  refine hsum.neg.congr_fun fun j ↦ ?_
  have hadj : L.adjoint = L := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (cfc_predicate (fun x : ℝ ↦ Real.log (x + ε)) σ).star_eq]
  conv_rhs => rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    hadj, hLB j, inner_smul_left, Complex.conj_ofReal]
  simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]; ring

theorem re_operatorTrace_comp_cfc_log_add_eq_tsum {κ : Type*} {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ_sa : IsSelfAdjoint σ) (B : HilbertBasis κ ℂ H) {ν : κ → ℝ}
    (hν0 : ∀ j, 0 ≤ ν j) (hB : ∀ j, σ (B j) = (ν j : ℂ) • B j) {ε : ℝ} (hε : 0 < ε) :
    -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace =
      ∑' j : κ, RCLike.re ⟪B j, ρ (B j)⟫_ℂ * (-Real.log (ν j + ε)) :=
  (hasSum_re_diag_mul_log_add hρ hσ_sa B hν0 hB hε).tsum_eq.symm

/-- Nonnegativity of regularized quantum cross-entropy `0 ≤ opCrossEntropy ρ σ` for any pair of
density operators `ρ, σ : H →L[ℂ] H`. -/
theorem opCrossEntropy_nonneg {ρ σ : H →L[ℂ] H} (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) :
    0 ≤ opCrossEntropy ρ σ := by
  obtain ⟨κ, B, ν, hν0, hν1, _, hB⟩ := exists_eigenbasis_of_isDensityOp hσ
  have hp_sum := hasSum_re_diag hρ.mem_traceClass B; rw [hρ.operatorTrace, RCLike.one_re] at hp_sum
  have hbound {ε : ℝ} (hε : 0 < ε) : ((-Real.log (1 + ε) : ℝ) : EReal) ≤ opCrossEntropy ρ σ := by
    have hs := hasSum_re_diag_mul_log_add hρ hσ.isSelfAdjoint B hν0 hB hε
    have h1 := hp_sum.mul_right (-Real.log (1 + ε)); rw [one_mul] at h1
    have hle : -Real.log (1 + ε) ≤
        -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace := by
      rw [← h1.tsum_eq, ← hs.tsum_eq]
      exact Summable.tsum_le_tsum (fun j ↦ mul_le_mul_of_nonneg_left (neg_le_neg
        (Real.log_le_log (by linarith [hν0 j]) (by linarith [hν1 j])))
        (hρ.isPositive.re_inner_nonneg_right (B j))) h1.summable hs.summable
    exact (EReal.coe_le_coe_iff.mpr hle).trans (opCrossEntropy_def ρ σ ▸ le_iSup
      (fun δ : {δ : ℝ // 0 < δ} ↦ ((-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + δ.1))
        σ).operatorTrace : ℝ) : EReal)) ⟨ε, hε⟩)
  by_contra hlt; push Not at hlt
  rcases eq_or_ne (opCrossEntropy ρ σ) ⊥ with hb | hnb
  · exact not_le_of_gt (EReal.bot_lt_coe _) (hb ▸ hbound (ε := 1) one_pos)
  · lift opCrossEntropy ρ σ to ℝ using ⟨(hlt.trans (EReal.coe_lt_top 0)).ne, hnb⟩ with c hc
    have hle := EReal.coe_le_coe_iff.mp (hbound (ε := Real.exp (-c / 2) - 1) (by
      linarith [Real.one_lt_exp_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hlt] : 0 < -c / 2)]))
    rw [add_sub_cancel, Real.log_exp] at hle; linarith [EReal.coe_lt_coe_iff.mp hlt]

private theorem ereal_coe_add_iSup_le {α : Type*} [Nonempty α] (c : ℝ) (a : α → ℝ)
    {R : EReal} (h : ∀ i, ((c + a i : ℝ) : EReal) ≤ R) : (c : EReal) + ⨆ i, (a i : EReal) ≤ R := by
  rcases eq_or_ne R ⊤ with rfl | hRt
  · exact le_top
  · lift R to ℝ using ⟨hRt, fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe _) (hb ▸ h (Classical.arbitrary α))⟩ with r hr
    calc (c : EReal) + ⨆ i, (a i : EReal)
        ≤ (c : EReal) + ((r - c : ℝ) : EReal) := add_le_add le_rfl (iSup_le fun i ↦
          EReal.coe_le_coe_iff.mpr (by linarith [EReal.coe_le_coe_iff.mp (h i)]))
      _ = (r : EReal) := by rw [← EReal.coe_add, add_sub_cancel]

omit [CompleteSpace H] in
private theorem rankOne_comp_rankOne_self {u v : H} :
    rankOne ℂ u u ∘L rankOne ℂ v v = ⟪u, v⟫_ℂ • rankOne ℂ u v := by
  ext x; simp [InnerProductSpace.rankOne_apply, smul_smul, mul_comm]

omit [CompleteSpace H] in
private theorem sum_rankOne_apply {ι : Type*} [DecidableEq ι] (b : HilbertBasis ι ℂ H)
    (F : Finset ι) (j : ι) :
    (∑ i ∈ F, rankOne ℂ (b i) (b i)) (b j) = if j ∈ F then b j else 0 := by
  simp only [sum_apply, InnerProductSpace.rankOne_apply]; split_ifs with hj
  · rw [Finset.sum_eq_single j (fun i _ hij ↦ by rw [b.orthonormal.2 hij, zero_smul])
      (fun h' ↦ (h' hj).elim)]; simp [b.orthonormal.1 j]
  · exact Finset.sum_eq_zero fun i hi ↦ by
      rw [b.orthonormal.2 (ne_of_mem_of_not_mem hi hj), zero_smul]

theorem isFiniteRankCommProj_finset_rankOne {ι : Type*} {ρ : H →L[ℂ] H}
    (b : HilbertBasis ι ℂ H) {lam : ι → ℝ} (hev : ∀ i, ρ (b i) = (lam i : ℂ) • b i)
    (F : Finset ι) : IsFiniteRankCommProj ρ (∑ i ∈ F, rankOne ℂ (b i) (b i)) := by
  let _ := Classical.decEq ι; let P : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (b i) (b i)
  have hsa : IsSelfAdjoint P := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.adjoint_rankOne _ _
  have hidemp : IsIdempotentElem P := by
    change P * P = P; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji ↦ by
        change rankOne ℂ (b i) (b i) ∘L rankOne ℂ (b j) (b j) = 0
        rw [rankOne_comp_rankOne_self, b.orthonormal.2 hji.symm, zero_smul])
      (fun hi' ↦ (hi' hi).elim)]
    change rankOne ℂ (b i) (b i) ∘L rankOne ℂ (b i) (b i) = rankOne ℂ (b i) (b i)
    rw [rankOne_comp_rankOne_self, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i]; simp
  have hcomm : Commute P ρ := ContinuousLinearMap.ext fun x ↦
    ((b.hasSum_repr x).mapL ρ |>.mapL P).unique
      (((b.hasSum_repr x).mapL P |>.mapL ρ).congr_fun fun j ↦ by
        change P (ρ (b.repr x j • b j)) = ρ (P (b.repr x j • b j))
        simp only [map_smul, hev j]; dsimp only [P]; rw [sum_rankOne_apply b F j]
        split_ifs <;> simp [hev j])
  exact isFiniteRankCommProj_def ρ P ▸ ⟨⟨hidemp, hsa⟩, hcomm,
    Submodule.sum_mem _ fun i _ ↦ ContinuousLinearMap.rankOne_mem_traceClass (b i) (b i)⟩

theorem operatorTrace_finset_rankOne_comp {ι : Type*} (b : HilbertBasis ι ℂ H)
    (F : Finset ι) (T : H →L[ℂ] H) :
    ((∑ i ∈ F, rankOne ℂ (b i) (b i)) ∘L T).operatorTrace = ∑ i ∈ F, ⟪b i, T (b i)⟫_ℂ := by
  let _ := Classical.decEq ι; let P : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (b i) (b i)
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
    (mem_tc_right (Submodule.sum_mem _ fun i _ ↦
      ContinuousLinearMap.rankOne_mem_traceClass (b i) (b i)) T) b]
  have hP_adj : P.adjoint = P := by
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.adjoint_rankOne _ _
  have hdiag (j : ι) : ⟪b j, (P ∘L T) (b j)⟫_ℂ = if j ∈ F then ⟪b j, T (b j)⟫_ℂ else 0 := by
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hP_adj,
      sum_rankOne_apply b F j]; split_ifs <;> simp
  change (∑' j : ι, ⟪b j, (P ∘L T) (b j)⟫_ℂ) = _
  simp_rw [hdiag]; rw [tsum_eq_sum (s := F) fun j hj ↦ ite_eq_right hj]
  exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj

omit [CompleteSpace H] in
private theorem hasSum_mul_diag_of_unit_vec {κ : Type*} (B : HilbertBasis κ ℂ H)
    {v : H} (hv : ‖v‖ = 1) : HasSum (fun k : κ ↦ ‖⟪B k, v⟫_ℂ‖ ^ 2) 1 := by
  have hs := B.hasSum_inner_mul_inner v v
  rw [inner_self_eq_norm_sq_to_K, hv] at hs; simp only [RCLike.ofReal_one, one_pow] at hs
  refine (hs.mapL Complex.reCLM).congr_fun fun k ↦ ?_
  rw [Complex.reCLM_apply, ← inner_conj_symm v (B k), Complex.conj_mul']; norm_cast

private theorem re_inner_cfc_log_add_le_log_re_inner {σ : H →L[ℂ] H} (hσ : IsDensityOp σ)
    {v : H} (hv : ‖v‖ = 1) {δ : ℝ} (hδ : 0 < δ) :
    RCLike.re ⟪v, cfc (fun x : ℝ ↦ Real.log (x + δ)) σ v⟫_ℂ ≤
      Real.log (RCLike.re ⟪v, σ v⟫_ℂ + δ) := by
  obtain ⟨κ, B, ν, hν0, _, _, hB⟩ := exists_eigenbasis_of_isDensityOp hσ
  have hspec : ∀ x ∈ spectrum ℝ σ, 0 ≤ x := (StarOrderedRing.nonneg_iff_spectrum_nonneg σ
    hσ.isSelfAdjoint).mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hσ.isPositive)
  let L := cfc (fun x : ℝ ↦ Real.log (x + δ)) σ
  have hLB (k : κ) : L (B k) = (Real.log (ν k + δ) : ℂ) • B k :=
    IsSelfAdjoint.cfc_apply_of_apply_eq_smul hσ.isSelfAdjoint (hB k) _
      (ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hspec x hx])
  let pv : κ → ℝ := fun k ↦ ‖⟪B k, v⟫_ℂ‖ ^ 2
  have hpv_sum := hasSum_mul_diag_of_unit_vec B hv
  have hs_σ := hasSum_re_inner_of_eigenbasis B hB v
  have hs_L := hasSum_re_inner_of_eigenbasis B hLB v
  let x : ℝ := RCLike.re ⟪v, σ v⟫_ℂ
  have hxδ : 0 < x + δ := by linarith [hσ.isPositive.re_inner_nonneg_right v]
  have hbound (k : κ) : pv k * Real.log (ν k + δ) ≤
      pv k * Real.log (x + δ) + (x + δ)⁻¹ * (pv k * ν k - x * pv k) := by
    have hk_pos : 0 < ν k + δ := by linarith [hν0 k]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hxδ)
    rw [Real.log_div hk_pos.ne' hxδ.ne',
      show (ν k + δ) / (x + δ) - 1 = (x + δ)⁻¹ * (ν k - x) by field_simp [hxδ.ne']; ring] at hlog
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : Real.log (ν k + δ) ≤
      Real.log (x + δ) + (x + δ)⁻¹ * (ν k - x)) (sq_nonneg ‖⟪B k, v⟫_ℂ‖)]
  have hrhs_sum : HasSum (fun k ↦ pv k * Real.log (x + δ) + (x + δ)⁻¹ * (pv k * ν k - x * pv k))
      (Real.log (x + δ)) := by
    simpa [x] using (hpv_sum.mul_right (Real.log (x + δ))).add
      ((hs_σ.sub (hpv_sum.mul_left x)).mul_left (x + δ)⁻¹)
  rw [← hs_L.tsum_eq, ← hrhs_sum.tsum_eq]
  exact Summable.tsum_le_tsum hbound hs_L.summable hrhs_sum.summable

private theorem re_inner_le_one_of_isDensityOp {σ : H →L[ℂ] H} (hσ : IsDensityOp σ)
    {v : H} (hv : ‖v‖ = 1) : RCLike.re ⟪v, σ v⟫_ℂ ≤ 1 := by
  obtain ⟨κ, B, ν, _, hν1, _, hB⟩ := exists_eigenbasis_of_isDensityOp hσ
  have hpv := hasSum_mul_diag_of_unit_vec B hv; have hs := hasSum_re_inner_of_eigenbasis B hB v
  rw [← hs.tsum_eq, ← hpv.tsum_eq]
  exact Summable.tsum_le_tsum (fun k ↦ mul_le_of_le_one_right (sq_nonneg _) (hν1 k))
    hs.summable hpv.summable

private theorem isPositive_proj_comp {A P : H →L[ℂ] H}
    (hA : A.IsPositive) (hP : IsStarProjection P) (hcomm : Commute P A) : (P ∘L A).IsPositive := by
  rw [← ContinuousLinearMap.nonneg_iff_isPositive, show P ∘L A = P * A * star P by
    calc P ∘L A = (P * P) * A := by rw [hP.isIdempotentElem.eq]; rfl
      _ = P * (A * P) := by rw [mul_assoc, hcomm.eq]
      _ = P * A * star P := by rw [hP.isSelfAdjoint.star_eq, mul_assoc]]
  exact star_right_conjugate_nonneg (ContinuousLinearMap.nonneg_iff_isPositive.mpr hA) P

private theorem re_inner_Q_cfc_negMulLog {ρ Q : H →L[ℂ] H} (hρ : IsDensityOp ρ)
    (hQ_idemp : Q * Q = Q) (hQ_comm : Commute Q ρ) {v : H} (hv : ‖v‖ = 1) {q : ℝ}
    (hq0 : 0 ≤ q) (hρQv : (Q ∘L ρ) v = (q : ℂ) • v) :
    (0 < q → Q v = v) ∧ RCLike.re ⟪v, (Q ∘L cfc Real.negMulLog ρ) v⟫_ℂ = Real.negMulLog q := by
  have hQv_of_pos (hq : 0 < q) : Q v = v := by
    have h1 : Q ((Q ∘L ρ) v) = (Q ∘L ρ) v := by change (Q * Q * ρ) v = (Q * ρ) v; rw [hQ_idemp]
    rw [hρQv, map_smul] at h1; exact smul_right_injective H (Complex.ofReal_ne_zero.mpr hq.ne') h1
  refine ⟨hQv_of_pos, ?_⟩
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · have hρQv0 : ρ (Q v) = 0 := by
      change (ρ ∘L Q) v = 0; rw [show ρ ∘L Q = Q ∘L ρ from hQ_comm.eq.symm, hρQv]; simp
    have hval : (Q ∘L cfc Real.negMulLog ρ) v = 0 := by
      change (Q * cfc Real.negMulLog ρ) v = 0; rw [(hQ_comm.symm.cfc_real Real.negMulLog).symm.eq]
      simpa using IsSelfAdjoint.cfc_apply_of_apply_eq_smul hρ.isSelfAdjoint (v := Q v) (c := 0)
        (by simpa using hρQv0) Real.negMulLog Real.continuous_negMulLog.continuousOn
    rw [hval, inner_zero_right, map_zero, Real.negMulLog_zero]
  · have hQv := hQv_of_pos hq_pos
    have hρv : ρ v = (q : ℂ) • v := by
      conv_lhs => rw [← hQv]
      change (ρ * Q) v = _; rw [← hQ_comm.eq]; exact hρQv
    rw [ContinuousLinearMap.comp_apply, IsSelfAdjoint.cfc_apply_of_apply_eq_smul hρ.isSelfAdjoint
        hρv Real.negMulLog Real.continuous_negMulLog.continuousOn,
      map_smul, hQv, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp

private def complTerm (σ Q : H →L[ℂ] H) (v : H) (q δ : ℝ) : ℝ :=
  -Real.negMulLog q - q * RCLike.re ⟪v, cfc (fun x : ℝ ↦ Real.log (x + δ)) σ v⟫_ℂ - q +
    RCLike.re ⟪Q v, σ (Q v)⟫_ℂ

private theorem opRelEntropy_compl_term_lower {σ Q : H →L[ℂ] H} (hσ : IsDensityOp σ)
    {v : H} (hv : ‖v‖ = 1) {q δ : ℝ} (hq0 : 0 ≤ q) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hQv : 0 < q → Q v = v) :
    -δ ≤ complTerm σ Q v q δ ∧ -(Real.negMulLog q + 2 * q) ≤ complTerm σ Q v q δ := by
  refine ⟨?_, ?_⟩ <;> dsimp only [complTerm]
  · rcases eq_or_lt_of_le hq0 with rfl | hq_pos
    · rw [Real.negMulLog_zero]; linarith [hσ.isPositive.re_inner_nonneg_right (Q v)]
    · rw [hQv hq_pos]; set s : ℝ := RCLike.re ⟪v, σ v⟫_ℂ
      have hsδ : 0 < s + δ := by linarith [hσ.isPositive.re_inner_nonneg_right v]
      have hkl := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hsδ hq_pos))
        hq_pos.le
      rw [Real.log_div hsδ.ne' hq_pos.ne',
        show q * ((s + δ) / q - 1) = (s + δ) - q by field_simp [hq_pos.ne']] at hkl
      have hL := mul_le_mul_of_nonneg_left (re_inner_cfc_log_add_le_log_re_inner hσ hv hδ) hq_pos.le
      rw [show -Real.negMulLog q = q * Real.log q by rw [Real.negMulLog, neg_mul, neg_neg]]
      linarith
  · have hlog1 := Real.log_le_log (by linarith [hσ.isPositive.re_inner_nonneg_right v])
      (by linarith [re_inner_le_one_of_isDensityOp hσ hv] : RCLike.re ⟪v, σ v⟫_ℂ + δ ≤ 1 + δ)
    have hL1 : RCLike.re ⟪v, cfc (fun x : ℝ ↦ Real.log (x + δ)) σ v⟫_ℂ ≤ 1 := by
      linarith [re_inner_cfc_log_add_le_log_re_inner hσ hv hδ,
        Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
    linarith [mul_le_of_le_one_right hq0 hL1, hσ.isPositive.re_inner_nonneg_right (Q v)]

private theorem opRelEntropy_compl_tsum {κ : Type*} {ρ σ Q : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hfin : HasFiniteVonNeumannEntropy ρ)
    (hQ_sa : IsSelfAdjoint Q) (hQ_idemp : Q * Q = Q) (hQ_comm : Commute Q ρ)
    (e : HilbertBasis κ ℂ H) {q : κ → ℝ} (hq0 : ∀ j, 0 ≤ q j)
    (hρQ_ev : ∀ j, (Q ∘L ρ) (e j) = (q j : ℂ) • e j) (δ : ℝ) :
    (∀ j, 0 < q j → Q (e j) = e j) ∧ Summable (fun j ↦ Real.negMulLog (q j)) ∧
      Summable (fun j ↦ complTerm σ Q (e j) (q j) δ) ∧
      relProjVal Q ρ σ δ = ∑' j : κ, complTerm σ Q (e j) (q j) δ := by
  let Lδ := cfc (fun x : ℝ ↦ Real.log (x + δ)) σ
  have hQ_adj : Q.adjoint = Q := by rw [← ContinuousLinearMap.star_eq_adjoint, hQ_sa.star_eq]
  have hfin_tc : cfc Real.negMulLog ρ ∈ tcSub H := by rwa [hasFiniteVonNeumannEntropy_def] at hfin
  have hρQ_adj : (Q ∘L ρ).adjoint = Q ∘L ρ := by
    rw [← ContinuousLinearMap.star_eq_adjoint,
      (isPositive_proj_comp hρ.isPositive ⟨hQ_idemp, hQ_sa⟩ hQ_comm).isSelfAdjoint.star_eq]
  have hQσ_mem := mem_tc_left hσ.mem_traceClass Q
  have hQρLδ_mem : (Q ∘L ρ) ∘L Lδ ∈ tcSub H := by
    simpa [ContinuousLinearMap.comp_assoc] using mem_tc_left (mem_tc_right hρ.mem_traceClass Lδ) Q
  have hQσ_cyc : (Q ∘L σ).operatorTrace = ((Q ∘L σ) ∘L Q).operatorTrace := by
    conv_lhs =>
      rw [show Q ∘L σ = (Q ∘L Q) ∘L σ from congrArg (· ∘L σ) (show Q ∘L Q = Q from hQ_idemp).symm,
        ContinuousLinearMap.comp_assoc]
    exact ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hQσ_mem Q
  have hQdiag (j : κ) :=
    re_inner_Q_cfc_negMulLog hρ hQ_idemp hQ_comm (e.orthonormal.1 j) (hq0 j) (hρQ_ev j)
  have hterm_eq (j : κ) : complTerm σ Q (e j) (q j) δ =
      -RCLike.re ⟪e j, (Q ∘L cfc Real.negMulLog ρ) (e j)⟫_ℂ -
        RCLike.re ⟪e j, ((Q ∘L ρ) ∘L Lδ) (e j)⟫_ℂ - RCLike.re ⟪e j, (Q ∘L ρ) (e j)⟫_ℂ +
        RCLike.re ⟪e j, ((Q ∘L σ) ∘L Q) (e j)⟫_ℂ := by
    have hL : RCLike.re ⟪e j, ((Q ∘L ρ) ∘L Lδ) (e j)⟫_ℂ = q j * RCLike.re ⟪e j, Lδ (e j)⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, hρQ_adj,
        hρQ_ev j, inner_smul_left, Complex.conj_ofReal]; simp [Lδ]
    have hq : RCLike.re ⟪e j, (Q ∘L ρ) (e j)⟫_ℂ = q j := by
      rw [hρQ_ev j, inner_smul_right, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]; simp
    have hσj : RCLike.re ⟪e j, ((Q ∘L σ) ∘L Q) (e j)⟫_ℂ = RCLike.re ⟪Q (e j), σ (Q (e j))⟫_ℂ := by
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_left, hQ_adj]
    dsimp only [complTerm]; rw [(hQdiag j).2, hL, hq, hσj]
  have hs1 := hasSum_re_diag (mem_tc_left hfin_tc Q) e
  have hsum_all := (((hs1.neg.sub (hasSum_re_diag hQρLδ_mem e)).sub
    (hasSum_re_diag (mem_tc_left hρ.mem_traceClass Q) e)).add
    (hasSum_re_diag (mem_tc_right hQσ_mem Q) e)).congr_fun hterm_eq
  refine ⟨fun j ↦ (hQdiag j).1, hs1.summable.congr fun j ↦ (hQdiag j).2, hsum_all.summable, ?_⟩
  simp only [relProjVal, show (Q ∘L ρ ∘L Lδ).operatorTrace = ((Q ∘L ρ) ∘L Lδ).operatorTrace by
    rw [← ContinuousLinearMap.comp_assoc], hQσ_cyc, Lδ]
  exact hsum_all.tsum_eq.symm

private theorem opRelEntropy_upper_eta {ρ σ P : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hfin : HasFiniteVonNeumannEntropy ρ)
    (hP : IsFiniteRankCommProj ρ P) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    (relProjVal P ρ σ ε : EReal) ≤
      (-opVonNeumannEntropy ρ : EReal) + opCrossEntropy ρ σ + ((4 * η : ℝ) : EReal) := by
  classical
  rw [isFiniteRankCommProj_def] at hP
  have hfin_tc : cfc Real.negMulLog ρ ∈ tcSub H := by rwa [hasFiniteVonNeumannEntropy_def] at hfin
  have hP_pos := isPositive_proj_comp hρ.isPositive hP.1 hP.2.1
  have hP_mem := mem_tc_right hP.2.2 ρ; let Q : H →L[ℂ] H := 1 - P
  have hQ_sa : IsSelfAdjoint Q := (IsSelfAdjoint.one (R := H →L[ℂ] H)).sub hP.1.isSelfAdjoint
  have hQ_idemp : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, mul_sub, mul_one, one_mul, hP.1.isIdempotentElem.eq]; abel
  have hQ_comm : Commute Q ρ := (Commute.one_left ρ).sub_left hP.2.1
  have hρQ_mem := mem_tc_left hρ.mem_traceClass Q
  obtain ⟨sQ, e, q, hq0, hq_sum, hρQ_ev⟩ := exists_eigenbasis_of_isPositive_mem_traceClass
    (isPositive_proj_comp hρ.isPositive ⟨hQ_idemp, hQ_sa⟩ hQ_comm) hρQ_mem
  have hq_le_one (j : sQ) : q j ≤ 1 := by
    have htr : RCLike.re (P ∘L ρ).operatorTrace + RCLike.re (Q ∘L ρ).operatorTrace = 1 := by
      rw [← map_add, ← ContinuousLinearMap.operatorTrace_add_of_mem_traceClass hP_mem hρQ_mem,
        show P ∘L ρ + Q ∘L ρ = ρ from by ext x; simp [Q], hρ.operatorTrace, RCLike.one_re]
    linarith [hq_sum.tsum_eq ▸ hq_sum.summable.le_tsum j (fun i _ ↦ hq0 i),
      ContinuousLinearMap.re_operatorTrace_nonneg_of_isPositive hP_pos hP_mem]
  obtain ⟨hQe_pos, hsum_nml, _, _⟩ :=
    opRelEntropy_compl_tsum hρ hσ hfin hQ_sa hQ_idemp hQ_comm e hq0 hρQ_ev 1
  obtain ⟨F₁, hF₁⟩ := (hsum_nml.hasSum.eventually (Metric.ball_mem_nhds _ hη)).exists
  obtain ⟨F₂, hF₂⟩ := (hq_sum.summable.hasSum.eventually (Metric.ball_mem_nhds _ hη)).exists
  let F : Finset sQ := F₁ ∪ F₂
  have htail {f : sQ → ℝ} (hf : Summable f) (hf0 : ∀ j, 0 ≤ f j) {G : Finset sQ} (hG : G ⊆ F)
      (hball : dist (∑ j ∈ G, f j) (∑' j, f j) < η) : ∑' j : ↥(F : Set sQ)ᶜ, f j < η := by
    have hs := (hf.sum_add_tsum_compl (s := F)).symm; rw [Real.dist_eq, abs_sub_lt_iff] at hball
    linarith [Finset.sum_le_sum_of_subset_of_nonneg hG fun j _ _ ↦ hf0 j]
  have htail1 := htail hsum_nml (fun j ↦ Real.negMulLog_nonneg (hq0 j) (hq_le_one j))
    Finset.subset_union_left hF₁
  have htail2 := htail hq_sum.summable hq0 Finset.subset_union_right hF₂
  let δ : ℝ := min (min ε 1) (η / (F.card + 1 : ℝ))
  have hδ_pos : 0 < δ := lt_min (lt_min hε one_pos) (by positivity)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_card : (F.card : ℝ) * δ ≤ η :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  let Lδ := cfc (fun x : ℝ ↦ Real.log (x + δ)) σ
  obtain ⟨_, _, hterm_sum, hΨ_tsum⟩ :=
    opRelEntropy_compl_tsum hρ hσ hfin hQ_sa hQ_idemp hQ_comm e hq0 hρQ_ev δ
  have hanti := neg_re_operatorTrace_comp_cfc_log_add_antitone hP_pos hP_mem
    hσ.isPositive hδ_pos ((min_le_left _ _).trans (min_le_left _ _))
  change -RCLike.re ((P ∘L ρ) ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace ≤
    -RCLike.re ((P ∘L ρ) ∘L Lδ).operatorTrace at hanti
  simp only [ContinuousLinearMap.comp_assoc] at hanti
  have hsplit {T : H →L[ℂ] H} (hT : T ∈ tcSub H) :
      RCLike.re T.operatorTrace =
        RCLike.re (P ∘L T).operatorTrace + RCLike.re (Q ∘L T).operatorTrace := by
    rw [← map_add, ← ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
      (mem_tc_left hT P) (mem_tc_left hT Q), show P ∘L T + Q ∘L T = T from by ext x; simp [Q]]
  have hsp1 := hsplit hfin_tc; rw [← opVonNeumannEntropy_def] at hsp1
  have hsp2 := hsplit (mem_tc_right hρ.mem_traceClass Lδ)
  have hsp3 := hsplit hρ.mem_traceClass; rw [hρ.operatorTrace, RCLike.one_re] at hsp3
  have hsp4 := hsplit hσ.mem_traceClass; rw [hσ.operatorTrace, RCLike.one_re] at hsp4
  have hF_sum : -η ≤ ∑ j ∈ F, complTerm σ Q (e j) (q j) δ := by
    have h1 := Finset.sum_le_sum (s := F) fun j _ ↦
      (opRelEntropy_compl_term_lower hσ (e.orthonormal.1 j) (hq0 j) hδ_pos hδ1 (hQe_pos j)).1
    rw [Finset.sum_const, nsmul_eq_mul, mul_neg] at h1; linarith
  have hcompl_sum : -(3 * η) ≤ ∑' j : ↥(F : Set sQ)ᶜ, complTerm σ Q (e j.1) (q j.1) δ := by
    have hs1 : Summable fun j : ↥(F : Set sQ)ᶜ ↦ Real.negMulLog (q j.1) :=
      hsum_nml.subtype (· ∈ (F : Set sQ)ᶜ)
    have hs2 : Summable fun j : ↥(F : Set sQ)ᶜ ↦ q j.1 :=
      hq_sum.summable.subtype (· ∈ (F : Set sQ)ᶜ)
    have hle := Summable.tsum_le_tsum (fun j : ↥(F : Set sQ)ᶜ ↦
        (opRelEntropy_compl_term_lower hσ (e.orthonormal.1 j.1) (hq0 j.1) hδ_pos hδ1
          (hQe_pos j.1)).2) (hs1.add (hs2.mul_left 2)).neg (hterm_sum.subtype _)
    rw [tsum_neg, hs1.tsum_add (hs2.mul_left 2), tsum_mul_left] at hle; linarith
  have hΨ_lower : -(4 * η) ≤ ∑' j : sQ, complTerm σ Q (e j) (q j) δ := by
    linarith [(hterm_sum.sum_add_tsum_compl (s := F)).symm]
  have hreal_bound : relProjVal P ρ σ ε ≤
      (-opVonNeumannEntropy ρ - RCLike.re (ρ ∘L Lδ).operatorTrace) + 4 * η := by
    simp only [relProjVal] at hΨ_tsum ⊢; linarith
  have hδ_le_cross : ((-RCLike.re (ρ ∘L Lδ).operatorTrace : ℝ) : EReal) ≤ opCrossEntropy ρ σ :=
    opCrossEntropy_def ρ σ ▸ le_iSup (fun δ' : {δ' : ℝ // 0 < δ'} ↦
      ((-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + δ'.1)) σ).operatorTrace : ℝ) : EReal))
      ⟨δ, hδ_pos⟩
  exact (EReal.coe_le_coe_iff.mpr hreal_bound).trans (by
    simpa [sub_eq_add_neg, EReal.coe_add, EReal.coe_neg] using
      add_le_add (add_le_add le_rfl hδ_le_cross) le_rfl)

private theorem opRelativeEntropy_le_neg_entropy_add_opCrossEntropy {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hfin : HasFiniteVonNeumannEntropy ρ) :
    opRelativeEntropy ρ σ ≤ (-opVonNeumannEntropy ρ : EReal) + opCrossEntropy ρ σ := by
  rw [opRelativeEntropy_def]
  refine iSup_le fun ⟨P, hP⟩ ↦ ?_; rw [opRelEntropyProj_def]; refine iSup_le fun ⟨ε, hε⟩ ↦ ?_
  rcases eq_or_ne (opCrossEntropy ρ σ) ⊤ with htop | hne_top
  · rw [htop, ← EReal.coe_neg, EReal.coe_add_top]; exact le_top
  · set C : EReal := opCrossEntropy ρ σ
    lift C to ℝ using ⟨hne_top, fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ opCrossEntropy_nonneg hρ hσ)⟩ with c hc
    rw [← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have h4 := opRelEntropy_upper_eta hρ hσ hfin hP hε (by positivity : 0 < η / 4)
    rw [show opCrossEntropy ρ σ = (c : EReal) from hc.symm, ← EReal.coe_neg, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h4
    change relProjVal P ρ σ ε ≤ _; linarith

private theorem neg_entropy_add_opCrossEntropy_le_opRelativeEntropy {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hfin : HasFiniteVonNeumannEntropy ρ) :
    (-opVonNeumannEntropy ρ : EReal) + opCrossEntropy ρ σ ≤ opRelativeEntropy ρ σ := by
  obtain ⟨s, b, lam, _, _, _, hTb⟩ := exists_eigenbasis_of_isDensityOp hρ
  rw [opCrossEntropy_def]; refine ereal_coe_add_iSup_le (-opVonNeumannEntropy ρ) _ fun ⟨ε, hε⟩ ↦ ?_
  let Lε := cfc (fun x : ℝ ↦ Real.log (x + ε)) σ
  let P (F : Finset s) : H →L[ℂ] H := ∑ i ∈ F, rankOne ℂ (b i) (b i)
  have hΦ_le (F : Finset s) : ((relProjVal (P F) ρ σ ε : ℝ) : EReal) ≤ opRelativeEntropy ρ σ :=
    le_trans (opRelEntropyProj_def (P F) ρ σ ▸ le_iSup (fun δ : {δ : ℝ // 0 < δ} ↦
      ((relProjVal (P F) ρ σ δ.1 : ℝ) : EReal)) ⟨ε, hε⟩)
      (opRelativeEntropy_def ρ σ ▸ le_iSup (fun Q : {Q : H →L[ℂ] H // IsFiniteRankCommProj ρ Q} ↦
        opRelEntropyProj Q.1 ρ σ) ⟨P F, isFiniteRankCommProj_finset_rankOne b hTb F⟩)
  have htend_tr {T : H →L[ℂ] H} (hT : T ∈ tcSub H) :
      Tendsto (fun F : Finset s ↦ RCLike.re (P F ∘L T).operatorTrace) atTop
        (𝓝 (RCLike.re T.operatorTrace)) :=
    (hasSum_re_diag hT b).congr fun F ↦ by rw [operatorTrace_finset_rankOne_comp b F T, map_sum]
  have hfin_tc : cfc Real.negMulLog ρ ∈ tcSub H := by rwa [hasFiniteVonNeumannEntropy_def] at hfin
  have ht1 := htend_tr hfin_tc; rw [← opVonNeumannEntropy_def] at ht1
  have ht3 := htend_tr hρ.mem_traceClass; rw [hρ.operatorTrace, RCLike.one_re] at ht3
  have ht4 := htend_tr hσ.mem_traceClass; rw [hσ.operatorTrace, RCLike.one_re] at ht4
  have htend_Φ : Tendsto (fun F ↦ relProjVal (P F) ρ σ ε) atTop
      (𝓝 (-opVonNeumannEntropy ρ - RCLike.re (ρ ∘L Lε).operatorTrace)) := by
    have hsub := ((ht1.neg.sub (htend_tr (mem_tc_right hρ.mem_traceClass Lε))).sub ht3).add ht4
    rwa [show -opVonNeumannEntropy ρ - RCLike.re (ρ ∘L Lε).operatorTrace - 1 + 1 =
      -opVonNeumannEntropy ρ - RCLike.re (ρ ∘L Lε).operatorTrace from by ring] at hsub
  rcases eq_or_ne (opRelativeEntropy ρ σ) ⊤ with htop | hne_top
  · rw [htop]; exact le_top
  · set R : EReal := opRelativeEntropy ρ σ
    lift R to ℝ using ⟨hne_top, fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ opRelativeEntropy_nonneg ρ σ)⟩ with r hr
    exact EReal.coe_le_coe_iff.mpr
      (le_of_tendsto htend_Φ (Eventually.of_forall fun F ↦ EReal.coe_le_coe_iff.mp (hΦ_le F)))

/-- Decomposition `S(ρ ‖ σ) = -S(ρ) + H(ρ, σ)` for every pair of density operators `ρ, σ` such
that `ρ` has finite von Neumann entropy (`HasFiniteVonNeumannEntropy ρ`). -/
theorem opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hfin : HasFiniteVonNeumannEntropy ρ) :
    opRelativeEntropy ρ σ = (-opVonNeumannEntropy ρ : EReal) + opCrossEntropy ρ σ :=
  le_antisymm (opRelativeEntropy_le_neg_entropy_add_opCrossEntropy hρ hσ hfin)
    (neg_entropy_add_opCrossEntropy_le_opRelativeEntropy hρ hσ hfin)

private theorem real_mul_neg_log_ge_negMulLog {lam y : ℝ} (hlam : 0 ≤ lam) (hy : 0 < y) :
    Real.negMulLog lam + lam - y ≤ lam * (-Real.log y) := by
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp; linarith
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hy hlam_pos)
    rw [Real.log_div hy.ne' hlam_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hlam_pos.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hlam_pos.ne', mul_one] at hmul
    rw [Real.negMulLog]; linarith

/-- If a density operator `ρ` has infinite von Neumann entropy (`¬HasFiniteVonNeumannEntropy ρ`),
then its regularized quantum cross-entropy `opCrossEntropy ρ σ` with respect to any density
operator `σ` equals `⊤`. -/
theorem opCrossEntropy_eq_top_of_not_hasFiniteVonNeumannEntropy {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) (hnot : ¬HasFiniteVonNeumannEntropy ρ) :
    opCrossEntropy ρ σ = ⊤ := by
  obtain ⟨s, b, lam, hlam0, hlam1, _, hTb⟩ := exists_eigenbasis_of_isDensityOp hρ
  have hnsum : ¬Summable (fun i : s ↦ Real.negMulLog (lam i)) := by
    rwa [← hasFiniteVonNeumannEntropy_iff_summable_of_eigenbasis
      hρ.isSelfAdjoint b hlam0 hlam1 hTb]
  obtain ⟨sσ, e, ν, hν0, hν1, hν_sum, hev⟩ := exists_eigenbasis_of_isDensityOp hσ
  let p : s → sσ → ℝ := fun i j ↦ ‖⟪b i, e j⟫_ℂ‖ ^ 2
  have hp0 (i : s) (j : sσ) : 0 ≤ p i j := sq_nonneg _
  have hp_j (i : s) : HasSum (p i) 1 := by
    have h1 := hasSum_re_inner_of_eigenbasis e (T := (1 : H →L[ℂ] H))
      (ν := fun _ ↦ (1 : ℝ)) (fun j ↦ by simp) (b i)
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h1
    simpa [p, norm_inner_symm] using h1
  have hp_i (j : sσ) : HasSum (fun i : s ↦ p i j) 1 := by
    have h1 := hasSum_re_inner_of_eigenbasis b (T := (1 : H →L[ℂ] H))
      (ν := fun _ ↦ (1 : ℝ)) (fun i ↦ by simp) (e j)
    rw [one_apply_eq_self, inner_self_eq_norm_sq_to_K, e.orthonormal.1 j] at h1
    simpa [p] using h1
  have hdiag_j (j : sσ) :
      HasSum (fun i : s ↦ lam i * p i j) (RCLike.re ⟪e j, ρ (e j)⟫_ℂ) := by
    simpa [p, mul_comm] using hasSum_re_inner_of_eigenbasis b hTb (e j)
  have he_diag : HasSum (fun j : sσ ↦ RCLike.re ⟪e j, ρ (e j)⟫_ℂ) 1 := by
    have hd := hasSum_re_diag hρ.mem_traceClass e
    rwa [hρ.operatorTrace, RCLike.one_re] at hd
  have hμ_sum (i : s) : Summable (fun j : sσ ↦ p i j * ν j) :=
    (hp_j i).summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hp0 i j) (hν0 j))
      fun j ↦ mul_le_of_le_one_right (hp0 i j) (hν1 j)
  let μ : s → ℝ := fun i ↦ ∑' j : sσ, p i j * ν j
  have hμ0 (i : s) : 0 ≤ μ i := tsum_nonneg fun j ↦ mul_nonneg (hp0 i j) (hν0 j)
  have hμ_fin_le (F : Finset s) : ∑ i ∈ F, μ i ≤ 1 := by
    have hswap : ∑ i ∈ F, μ i = ∑' j : sσ, (∑ i ∈ F, p i j) * ν j := by
      dsimp only [μ]
      rw [← Summable.tsum_finsetSum (fun i _ ↦ hμ_sum i)]
      refine tsum_congr fun j ↦ ?_
      rw [Finset.sum_mul]
    rw [hswap, ← hν_sum.tsum_eq]
    have hsum_L : Summable (fun j : sσ ↦ (∑ i ∈ F, p i j) * ν j) :=
      hν_sum.summable.of_nonneg_of_le
        (fun j ↦ mul_nonneg (Finset.sum_nonneg fun i _ ↦ hp0 i j) (hν0 j))
        (fun j ↦ mul_le_of_le_one_left (hν0 j)
          ((hp_i j).summable.sum_le_tsum F (fun i _ ↦ hp0 i j) |>.trans_eq (hp_i j).tsum_eq))
    exact hsum_L.tsum_le_tsum (fun j ↦ mul_le_of_le_one_left (hν0 j)
      ((hp_i j).summable.sum_le_tsum F (fun i _ ↦ hp0 i j) |>.trans_eq (hp_i j).tsum_eq))
      hν_sum.summable
  by_contra hne_top
  have hbot : opCrossEntropy ρ σ ≠ ⊥ := fun hb ↦
    not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ opCrossEntropy_nonneg hρ hσ)
  set C : EReal := opCrossEntropy ρ σ
  lift C to ℝ using ⟨hne_top, hbot⟩ with M hM
  have hM' : ∃ F : Finset s, M + 4 < ∑ i ∈ F, Real.negMulLog (lam i) := by
    by_contra hcon
    push Not at hcon
    exact hnsum (summable_of_sum_le (fun i ↦ Real.negMulLog_nonneg (hlam0 i) (hlam1 i))
      (fun F ↦ hcon F))
  obtain ⟨F, hF⟩ := hM'
  let ε : ℝ := min 1 (1 / ((F.card : ℝ) + 1))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hε_card : (F.card : ℝ) * ε ≤ 1 := by
    calc (F.card : ℝ) * ε ≤ (F.card : ℝ) * (1 / ((F.card : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hlog1ε : Real.log (1 + ε) ≤ 1 :=
    (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hj_nonneg (j : sσ) : 0 ≤ -Real.log (ν j + ε) + Real.log (1 + ε) := by
    have hle : Real.log (ν j + ε) ≤ Real.log (1 + ε) :=
      Real.log_le_log (by linarith [hν0 j]) (by linarith [hν1 j])
    linarith
  have hj_le (j : sσ) :
      (∑ i ∈ F, lam i * p i j) * (-Real.log (ν j + ε) + Real.log (1 + ε)) ≤
        RCLike.re ⟪e j, ρ (e j)⟫_ℂ * (-Real.log (ν j + ε) + Real.log (1 + ε)) := by
    refine mul_le_mul_of_nonneg_right ?_ (hj_nonneg j)
    rw [← (hdiag_j j).tsum_eq]
    exact (hdiag_j j).summable.sum_le_tsum F (fun i _ ↦ mul_nonneg (hlam0 i) (hp0 i j))
  have hsum_R : Summable (fun j : sσ ↦
      RCLike.re ⟪e j, ρ (e j)⟫_ℂ * (-Real.log (ν j + ε) + Real.log (1 + ε))) := by
    have h1 := (hasSum_re_diag_mul_log_add hρ hσ.isSelfAdjoint e hν0 hev hε).summable
    have h2 := he_diag.summable.mul_right (Real.log (1 + ε))
    exact (h1.add h2).congr fun j ↦ by ring
  have hsum_L : Summable (fun j : sσ ↦
      (∑ i ∈ F, lam i * p i j) * (-Real.log (ν j + ε) + Real.log (1 + ε))) :=
    hsum_R.of_nonneg_of_le (fun j ↦ mul_nonneg
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hlam0 i) (hp0 i j)) (hj_nonneg j)) hj_le
  have h_tsum_le := hsum_L.tsum_le_tsum hj_le hsum_R
  have h_rhs :
      ∑' j : sσ,
          RCLike.re ⟪e j, ρ (e j)⟫_ℂ * (-Real.log (ν j + ε) + Real.log (1 + ε)) =
        -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace +
          Real.log (1 + ε) := by
    have h1 := hasSum_re_diag_mul_log_add hρ hσ.isSelfAdjoint e hν0 hev hε
    have h2 := he_diag.mul_right (Real.log (1 + ε))
    rw [one_mul] at h2
    rw [← (h1.add h2).tsum_eq]
    exact tsum_congr fun j ↦ by ring
  have h_lhs :
      ∑' j : sσ, (∑ i ∈ F, lam i * p i j) * (-Real.log (ν j + ε) + Real.log (1 + ε)) =
        ∑ i ∈ F, lam i * ∑' j : sσ, p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) := by
    have hpi_sum (i : s) :
        Summable
          (fun j : sσ ↦ lam i * (p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)))) := by
      have hbd := (hp_j i).summable.mul_right (lam i * (-Real.log ε + Real.log (1 + ε)))
      refine hbd.of_nonneg_of_le
        (fun j ↦ mul_nonneg (hlam0 i) (mul_nonneg (hp0 i j) (hj_nonneg j))) fun j ↦ ?_
      have hlog_ge : -Real.log (ν j + ε) ≤ -Real.log ε :=
        neg_le_neg (Real.log_le_log hε (by linarith [hν0 j]))
      have h1 :
          (-Real.log (ν j + ε) + Real.log (1 + ε)) ≤ (-Real.log ε + Real.log (1 + ε)) := by
        linarith
      calc lam i * (p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)))
          ≤ lam i * (p i j * (-Real.log ε + Real.log (1 + ε))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (hp0 i j)) (hlam0 i)
        _ = p i j * (lam i * (-Real.log ε + Real.log (1 + ε))) := by ring
    calc ∑' j : sσ, (∑ i ∈ F, lam i * p i j) * (-Real.log (ν j + ε) + Real.log (1 + ε))
        = ∑' j : sσ,
            ∑ i ∈ F, lam i * (p i j * (-Real.log (ν j + ε) + Real.log (1 + ε))) :=
          tsum_congr fun j ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i ∈ F,
            ∑' j : sσ, lam i * (p i j * (-Real.log (ν j + ε) + Real.log (1 + ε))) :=
          Summable.tsum_finsetSum (s := F) fun i _ ↦ hpi_sum i
      _ = ∑ i ∈ F, lam i * ∑' j : sσ, p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) :=
          Finset.sum_congr rfl fun i _ ↦ tsum_mul_left
  have hjensen (i : s) :
      -Real.log (μ i + ε) ≤
        ∑' j : sσ, p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) := by
    have hsum_j :
        Summable (fun j : sσ ↦ p i j * (-Real.log (ν j + ε) + Real.log (1 + ε))) := by
      refine ((hp_j i).summable.mul_right (-Real.log ε + Real.log (1 + ε))).of_nonneg_of_le
        (fun j ↦ mul_nonneg (hp0 i j) (hj_nonneg j)) fun j ↦ ?_
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_log hε (by linarith [hν0 j] : ε ≤ ν j + ε)]) (hp0 i j)
    have htan (j : sσ) :
        p i j * (-Real.log (μ i + ε) - (ν j - μ i) / (μ i + ε) + Real.log (1 + ε)) ≤
          p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) := by
      refine mul_le_mul_of_nonneg_left ?_ (hp0 i j)
      have hν_pos : 0 < ν j + ε := by linarith [hν0 j, hε]
      have hμ_pos : 0 < μ i + ε := by linarith [hμ0 i, hε]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hν_pos hμ_pos)
      rw [Real.log_div hν_pos.ne' hμ_pos.ne'] at hlog
      have hsub : (ν j + ε) / (μ i + ε) - 1 = (ν j - μ i) / (μ i + ε) := by
        field_simp [hμ_pos.ne']; ring
      linarith
    have hsum_tan : HasSum (fun j : sσ ↦
        p i j * (-Real.log (μ i + ε) - (ν j - μ i) / (μ i + ε) + Real.log (1 + ε)))
        (-Real.log (μ i + ε) + Real.log (1 + ε)) := by
      have ha := (hp_j i).mul_right (-Real.log (μ i + ε) + Real.log (1 + ε))
      have hb := (hμ_sum i).hasSum.sub ((hp_j i).mul_right (μ i))
      have hc := hb.div_const (μ i + ε)
      simp only [one_mul] at ha hc
      have hres := ha.sub hc
      change HasSum _
        (-Real.log (μ i + ε) + Real.log (1 + ε) - (μ i - μ i) / (μ i + ε)) at hres
      simp only [sub_self, zero_div, sub_zero] at hres
      exact hres.congr_fun fun j ↦ by ring
    have h1 := hsum_tan.summable.tsum_le_tsum htan hsum_j
    rw [hsum_tan.tsum_eq] at h1
    have hlog_nonneg : 0 ≤ Real.log (1 + ε) := Real.log_nonneg (by linarith)
    linarith
  have hsum_F_lb :
      (∑ i ∈ F, Real.negMulLog (lam i)) - 1 - (F.card : ℝ) * ε ≤
        ∑ i ∈ F, lam i * ∑' j : sσ, p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) := by
    have h1 : ∑ i ∈ F, (Real.negMulLog (lam i) + lam i - μ i - ε) ≤
        ∑ i ∈ F, lam i * (-Real.log (μ i + ε)) :=
      Finset.sum_le_sum fun i _ ↦ by
        linarith [real_mul_neg_log_ge_negMulLog (hlam0 i)
          (by linarith [hμ0 i, hε] : 0 < μ i + ε)]
    have h2 : ∑ i ∈ F, lam i * (-Real.log (μ i + ε)) ≤
        ∑ i ∈ F, lam i * ∑' j : sσ, p i j * (-Real.log (ν j + ε) + Real.log (1 + ε)) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hjensen i) (hlam0 i)
    have hlamF : 0 ≤ ∑ i ∈ F, lam i := Finset.sum_nonneg fun i _ ↦ hlam0 i
    have hμF : ∑ i ∈ F, μ i ≤ 1 := hμ_fin_le F
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    linarith
  have h_eval :
      M + 1 ≤ -RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + ε)) σ).operatorTrace := by
    linarith [h_tsum_le, h_rhs, h_lhs, hsum_F_lb]
  have hle_M : ((M + 1 : ℝ) : EReal) ≤ (M : EReal) := calc
    ((M + 1 : ℝ) : EReal) ≤ opCrossEntropy ρ σ :=
      (EReal.coe_le_coe_iff.mpr h_eval).trans
        (opCrossEntropy_def ρ σ ▸ le_iSup (fun δ : {δ : ℝ // 0 < δ} ↦
          ((-RCLike.re (ρ ∘L cfc (fun x : ℝ ↦ Real.log (x + δ.1))
            σ).operatorTrace : ℝ) : EReal))
          ⟨ε, hε⟩)
    _ = (M : EReal) := hM.symm
  linarith [EReal.coe_le_coe_iff.mp hle_M]

/-- Unconditional entropy–cross-entropy identity `S(ρ ‖ σ) + S_ext(ρ) = H(ρ, σ)` for
**every** pair of density operators `ρ, σ : H →L[ℂ] H`, without assuming
`HasFiniteVonNeumannEntropy ρ`. -/
theorem opRelativeEntropy_add_opVonNeumannEntropyEReal_eq_opCrossEntropy {ρ σ : H →L[ℂ] H}
    (hρ : IsDensityOp ρ) (hσ : IsDensityOp σ) :
    opRelativeEntropy ρ σ + opVonNeumannEntropyEReal ρ = opCrossEntropy ρ σ := by
  by_cases hfin : HasFiniteVonNeumannEntropy ρ
  · rw [opVonNeumannEntropyEReal_of_hasFinite hfin,
      opRelativeEntropy_eq_neg_entropy_add_opCrossEntropy hρ hσ hfin]
    rcases eq_or_ne (opCrossEntropy ρ σ) ⊤ with htop | hne_top
    · rw [htop, ← EReal.coe_neg, EReal.coe_add_top, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    · set C : EReal := opCrossEntropy ρ σ
      lift C to ℝ using ⟨hne_top, fun hb ↦
        not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ opCrossEntropy_nonneg hρ hσ)⟩ with c hc
      rw [← EReal.coe_neg, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      ring
  · rw [opVonNeumannEntropyEReal_of_not_hasFinite hfin,
      opCrossEntropy_eq_top_of_not_hasFiniteVonNeumannEntropy hρ hσ hfin]
    exact EReal.add_top_of_ne_bot fun hb ↦
      not_le_of_gt (EReal.bot_lt_coe 0) (hb ▸ opRelativeEntropy_nonneg ρ σ)

end Decomposition

end Papers.arxiv_2102_06708
