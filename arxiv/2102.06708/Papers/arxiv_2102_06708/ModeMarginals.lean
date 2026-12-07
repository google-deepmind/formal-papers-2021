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

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2102_06708.EntropyDecomposition
public import Papers.arxiv_2102_06708.ThermalOperators
public import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Map
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Basic
import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Pythagoras
import TauCeti.Analysis.InnerProductSpace.L2.Pi
import TauCeti.Analysis.OperatorIdeal.Nuclear.Basic
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Pi.Basis

/-!
# Single-Mode Lifts, Partial-Trace Marginals, and Tensor Products on `BosonFockSpace n`

Single-mode isometric slices, `modeLiftOp`, partial-trace marginals `modeMarginalOp`, and
product operators `modeProdOp` on $n$-mode Boson Fock space, supporting Observation 1 and
Lemma 2 of K. R. Parthasarathy, *"A pedagogical note on the computation of relative entropy of two
$n$-mode gaussian states"*, `arXiv:2102.06708v2`.

## Main declarations

* `modeOneEquiv`, `modeSlice`, `isHilbertSum_modeSlice`: Hilbert-sum decomposition of
  `BosonFockSpace n` along mode `k`.
* `modeLiftOp`, `modeLiftOp_L2piMul`, `modeLiftOp_fockDiagOp`, `commute_modeLiftOp`,
  `modeLiftOp_weylUnitary`: tensor-factor embedding `A ↦ I ⊗ ⋯ ⊗ A ⊗ ⋯ ⊗ I`.
* `modeMarginalOp`, `modeMarginalOp_mem_traceClass`, `operatorTrace_comp_modeMarginalOp`,
  `isDensityOp_modeMarginalOp`, `opCharFun_modeMarginalOp`: partial-trace marginal
  $\rho_k = \mathrm{Tr}_{-k}(\rho)$ and its quantum characteristic function.
* `modeProdOp`, `modeProdOp_L2piMul`, `prodThermalOp_eq_modeProdOp`, `isDensityOp_modeProdOp`:
  $n$-mode product operators and density-operator preservation.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology InnerProductSpace
open scoped BigOperators ComplexOrder MatrixOrder ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2102_06708

section ModeOps

private abbrev tcSub (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Submodule ℂ (H →L[ℂ] H) :=
  ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

private theorem mem_tc_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (hA : A ∈ tcSub H) (B : H →L[ℂ] H) :
    B ∘L A ∈ tcSub H :=
  ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top
    (by simpa [TauCeti.OperatorGauge.mem_finiteSubmodule] using hA) B

/-- Canonical identification between the 1-mode Fock space `BosonFockSpace 1` and `L²(ℝ)`. -/
def modeOneEquiv : BosonFockSpace 1 ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
    (Eventually.of_forall fun x ↦ funext fun i ↦ congrArg x (Fin.eq_zero i).symm)

theorem modeOneEquiv_def :
    modeOneEquiv = MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
      (Eventually.of_forall fun x ↦ funext fun i ↦ congrArg x (Fin.eq_zero i).symm) := by rfl

@[simp]
theorem modeOneEquiv_fockBasis (m : Fin 1 → ℕ) :
    modeOneEquiv (fockBasis 1 m) = TauCeti.hermiteFunctionLp ℂ (m 0) := by
  rw [Lp.ext_iff]
  have h1 : ⇑(modeOneEquiv (fockBasis 1 m)) =ᵐ[volume]
      ⇑(fockBasis 1 m) ∘ ⇑(MeasurableEquiv.funUnique (Fin 1) ℝ).symm :=
    MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ)
      (Eventually.of_forall fun x ↦ funext fun i ↦ congrArg x (Fin.eq_zero i).symm) (fockBasis 1 m)
  have h2 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving
    |>.tendsto_ae.eventually (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin 1) m)
  rw [← fockBasis_def] at h2
  filter_upwards [h1, h2, TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) (m 0)] with x hx1 hx2 hx3
  rw [hx1, Function.comp_apply, hx2, hx3, Fin.prod_univ_one]; simp

@[simp]
theorem modeOneEquiv_symm_hermiteFunctionLp (r : ℕ) :
    modeOneEquiv.symm (TauCeti.hermiteFunctionLp ℂ r) = fockBasis 1 (fun _ ↦ r) := by
  rw [← modeOneEquiv_fockBasis (fun _ ↦ r), LinearIsometryEquiv.symm_apply_apply]

private theorem norm_modeSlice_aux {n : ℕ} (k : Fin n) (m' : {j : Fin n // j ≠ k} → ℕ)
    (v : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖TauCeti.L2piMulSlot k (fun j ↦ if h : j = k then TauCeti.hermiteFunctionLp ℂ 0
      else TauCeti.hermiteFunctionLp ℂ (m' ⟨j, h⟩)) v‖ = ‖v‖ := by
  rw [TauCeti.L2piMulSlot_apply, TauCeti.norm_L2piMul_update, Finset.prod_eq_one fun i hi ↦ by
    simp [Finset.ne_of_mem_erase hi, TauCeti.norm_hermiteFunctionLp], one_mul]

/-- Isometric embedding of the `k`-th mode `BosonFockSpace 1` into `BosonFockSpace n` with the
remaining modes fixed at Fock occupation numbers `m'`. -/
def modeSlice {n : ℕ} (k : Fin n) (m' : {j : Fin n // j ≠ k} → ℕ) :
    BosonFockSpace 1 →ₗᵢ[ℂ] BosonFockSpace n where
  toLinearMap := (TauCeti.L2piMulSlot k fun j ↦ if h : j = k then TauCeti.hermiteFunctionLp ℂ 0
    else TauCeti.hermiteFunctionLp ℂ (m' ⟨j, h⟩)).toLinearMap.comp
      modeOneEquiv.toLinearIsometry.toLinearMap
  norm_map' φ := (norm_modeSlice_aux k m' (modeOneEquiv φ)).trans (modeOneEquiv.norm_map φ)

theorem modeSlice_def {n : ℕ} (k : Fin n) (m' : {j : Fin n // j ≠ k} → ℕ)
    (φ : BosonFockSpace 1) :
    modeSlice k m' φ = TauCeti.L2piMulSlot k (fun j ↦ if h : j = k then
      TauCeti.hermiteFunctionLp ℂ 0 else TauCeti.hermiteFunctionLp ℂ (m' ⟨j, h⟩))
      (modeOneEquiv φ) := by rfl

@[simp]
theorem modeSlice_fockBasis {n : ℕ} (k : Fin n) (m' : {j : Fin n // j ≠ k} → ℕ) (r : Fin 1 → ℕ) :
    modeSlice k m' (fockBasis 1 r) =
      fockBasis n (fun j ↦ if h : j = k then r 0 else m' ⟨j, h⟩) := by
  rw [modeSlice_def, TauCeti.L2piMulSlot_apply, modeOneEquiv_fockBasis, fockBasis_def,
    TauCeti.hermiteFunctionPiBasis_apply]
  exact congrArg TauCeti.L2piMul (funext fun j ↦ by by_cases h : j = k <;> simp [h])

@[simp]
theorem inner_modeSlice {n : ℕ} (k : Fin n) (m'₁ m'₂ : {j : Fin n // j ≠ k} → ℕ)
    (φ₁ φ₂ : BosonFockSpace 1) :
    ⟪modeSlice k m'₁ φ₁, modeSlice k m'₂ φ₂⟫_ℂ = if m'₁ = m'₂ then ⟪φ₁, φ₂⟫_ℂ else 0 := by
  simp only [modeSlice_def, TauCeti.L2piMulSlot_apply, TauCeti.inner_L2piMul]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self, Function.update_self,
    modeOneEquiv.inner_map_map]
  by_cases h : m'₁ = m'₂
  · subst h; rw [ite_eq_left rfl, Finset.prod_eq_one fun i hi ↦ by
      simp [Finset.ne_of_mem_erase hi], mul_one]
  · rw [ite_eq_right h]; obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (by simp [j.2, TauCeti.inner_hermiteFunctionLp, hj]), mul_zero]

theorem isHilbertSum_modeSlice {n : ℕ} (k : Fin n) :
    IsHilbertSum ℂ (fun _ : {j : Fin n // j ≠ k} → ℕ ↦ BosonFockSpace 1) (modeSlice k) := by
  refine IsHilbertSum.mk (fun m'₁ m'₂ hne _ _ ↦ by rw [inner_modeSlice, ite_eq_right hne]) ?_
  rw [← (fockBasis n).dense_span]
  refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr fun _ ⟨m, hm⟩ ↦ ?_)
  subst hm
  have heq : modeSlice k (fun j ↦ m j.1) (fockBasis 1 (fun _ ↦ m k)) = fockBasis n m := by
    rw [modeSlice_fockBasis]
    exact congrArg (fockBasis n) (funext fun j ↦ by by_cases h : j = k <;> simp [h])
  exact heq ▸ le_iSup (fun m' ↦ LinearMap.range (modeSlice k m').toLinearMap) _ ⟨_, rfl⟩

private theorem memℓp_comp_clm {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (w : lp (fun _ : ι ↦ H) 2) : Memℓp (fun m' : ι ↦ A (w m')) 2 :=
  (memℓp_gen_iff (by norm_num)).mpr (((lp.memℓp w).summable (by norm_num)).mul_left
    (‖A‖ ^ (2 : ℝ≥0∞).toReal) |>.of_nonneg_of_le (fun _ ↦ by positivity) fun m' ↦ by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow] using
        pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2)

private theorem norm_lp_comp_clm_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (w : lp (fun _ : ι ↦ H) 2) :
    ‖(⟨fun m' ↦ A (w m'), memℓp_comp_clm A w⟩ : lp (fun _ : ι ↦ H) 2)‖ ≤ ‖A‖ * ‖w‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow]
  have h2 (f : lp (fun _ : ι ↦ H) 2) : ‖f‖ ^ 2 = ∑' m' : ι, ‖f m'‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  rw [h2, h2, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun m' ↦
    (pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm _) 2).trans_eq (mul_pow _ _ _))
    (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_comp_clm A w).summable (by norm_num))
    ((by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp w).summable (by norm_num) : Summable fun m' ↦ ‖w m'‖ ^ 2).mul_left _)

private def lpBlockDiag {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) : lp (fun _ : ι ↦ H) 2 →L[ℂ] lp (fun _ : ι ↦ H) 2 :=
  LinearMap.mkContinuous
    { toFun w := ⟨fun m' ↦ A (w m'), memℓp_comp_clm A w⟩
      map_add' _ _ := by ext _; exact map_add A _ _
      map_smul' _ _ := by ext _; exact map_smul A _ _ } ‖A‖ (norm_lp_comp_clm_le A)

private lemma lpBlockDiag_apply {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (w : lp (fun _ : ι ↦ H) 2) (m' : ι) : lpBlockDiag A w m' = A (w m') := rfl

private lemma lpBlockDiag_one {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lpBlockDiag (ι := ι) (1 : H →L[ℂ] H) = 1 := by ext w m'; rfl

private lemma lpBlockDiag_zero {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    lpBlockDiag (ι := ι) (0 : H →L[ℂ] H) = 0 := by ext w m'; rfl

private lemma lpBlockDiag_add {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : lpBlockDiag (ι := ι) (A + B) = lpBlockDiag A + lpBlockDiag B := by
  ext w m'; rfl

private lemma lpBlockDiag_smul {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (c : ℂ) (A : H →L[ℂ] H) : lpBlockDiag (ι := ι) (c • A) = c • lpBlockDiag A := by
  ext w m'; rfl

private lemma lpBlockDiag_mul {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) : lpBlockDiag (ι := ι) (A * B) = lpBlockDiag A * lpBlockDiag B := by
  ext w m'; rfl

private theorem adjoint_lpBlockDiag (ι : Type*) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →L[ℂ] H) :
    (lpBlockDiag (ι := ι) A).adjoint = lpBlockDiag (ι := ι) A.adjoint := by
  refine ContinuousLinearMap.ext fun w₁ ↦ ext_inner_right ℂ fun w₂ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum, lp.inner_eq_tsum]
  exact tsum_congr fun m' ↦ (ContinuousLinearMap.adjoint_inner_left A (w₂ m') (w₁ m')).symm

private theorem adjoint_l2_equiv_toCLM {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (U : E ≃ₗᵢ[ℂ] F) :
    U.toLinearIsometry.toContinuousLinearMap.adjoint =
      U.symm.toLinearIsometry.toContinuousLinearMap :=
  ContinuousLinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, U y⟫_ℂ = ⟪U.symm x, y⟫_ℂ
    rw [← U.inner_map_map (U.symm x) y, U.apply_symm_apply]

private abbrev modeSplit {n : ℕ} (k : Fin n) := (isHilbertSum_modeSlice k).linearIsometryEquiv

/-- Embedding of single-mode operators into the `k`-th tensor factor on `BosonFockSpace n` as a
contractive unital `⋆`-algebra homomorphism. -/
def modeLiftOp {n : ℕ} (k : Fin n) :
    (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) →⋆ₐ[ℂ]
      (BosonFockSpace n →L[ℂ] BosonFockSpace n) where
  toFun A := (modeSplit k).symm.toLinearIsometry.toContinuousLinearMap ∘L
    lpBlockDiag A ∘L (modeSplit k).toLinearIsometry.toContinuousLinearMap
  map_one' := by
    rw [lpBlockDiag_one]; exact ContinuousLinearMap.ext fun x ↦ by
      simp only [ContinuousLinearMap.comp_apply, one_apply_eq_self,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  map_mul' A B := by
    rw [lpBlockDiag_mul]; exact ContinuousLinearMap.ext fun x ↦ by
      simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.apply_symm_apply]
  map_zero' := by simp [lpBlockDiag_zero]
  map_add' A B := by
    simp [lpBlockDiag_add, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, lpBlockDiag_smul, lpBlockDiag_one]
    exact ContinuousLinearMap.ext fun x ↦ by
      simp only [ContinuousLinearMap.comp_apply, smul_apply, one_apply_eq_self, map_smul,
        LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
        LinearIsometryEquiv.symm_apply_apply]
  map_star' A := by
    simp only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_comp,
      adjoint_l2_equiv_toCLM, adjoint_lpBlockDiag, LinearIsometryEquiv.symm_symm,
      ContinuousLinearMap.comp_assoc]

private lemma modeSplit_modeSlice {n : ℕ} (k : Fin n)
    [DecidableEq ({j : Fin n // j ≠ k} → ℕ)]
    (m' : {j : Fin n // j ≠ k} → ℕ) (φ : BosonFockSpace 1) :
    modeSplit k (modeSlice k m' φ) = lp.single 2 m' φ :=
  (modeSplit k).symm.injective <| by
    rw [(modeSplit k).symm_apply_apply, IsHilbertSum.linearIsometryEquiv_symm_apply_single]

private theorem modeSlice_adjoint_apply {n : ℕ} (k : Fin n) (m' : {j : Fin n // j ≠ k} → ℕ)
    (ψ : BosonFockSpace n) :
    (modeSlice k m').toContinuousLinearMap.adjoint ψ = (modeSplit k ψ) m' := by
  classical
  refine ext_inner_left ℂ fun φ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change ⟪modeSlice k m' φ, ψ⟫_ℂ = ⟪φ, (modeSplit k ψ) m'⟫_ℂ
  rw [← (modeSplit k).inner_map_map, modeSplit_modeSlice, lp.inner_single_left]

theorem modeLiftOp_def {n : ℕ} (k : Fin n) (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)
    (ψ : BosonFockSpace n) :
    modeLiftOp k A ψ = ∑' m' : {j : Fin n // j ≠ k} → ℕ,
      modeSlice k m' (A ((modeSlice k m').toContinuousLinearMap.adjoint ψ)) := by
  change (modeSplit k).symm (lpBlockDiag A (modeSplit k ψ)) = _
  rw [IsHilbertSum.linearIsometryEquiv_symm_apply]
  exact tsum_congr fun m' ↦ by simp [lpBlockDiag_apply, modeSlice_adjoint_apply]

@[simp]
theorem modeLiftOp_apply_modeSlice {n : ℕ} (k : Fin n)
    (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)
    (m' : {j : Fin n // j ≠ k} → ℕ) (φ : BosonFockSpace 1) :
    modeLiftOp k A (modeSlice k m' φ) = modeSlice k m' (A φ) := by
  classical
  have hdiag : lpBlockDiag A (lp.single 2 m' φ) = lp.single 2 m' (A φ) := by
    ext j; simp only [lpBlockDiag_apply, lp.coeFn_single]; by_cases hj : j = m' <;> simp [hj]
  change (modeSplit k).symm (lpBlockDiag A (modeSplit k (modeSlice k m' φ))) = modeSlice k m' (A φ)
  rw [modeSplit_modeSlice, hdiag, IsHilbertSum.linearIsometryEquiv_symm_apply_single]

theorem norm_modeLiftOp_le {n : ℕ} (k : Fin n) (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) :
    ‖modeLiftOp k A‖ ≤ ‖A‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun ψ ↦ by
  change ‖(modeSplit k).symm (lpBlockDiag A (modeSplit k ψ))‖ ≤ ‖A‖ * ‖ψ‖
  rw [(modeSplit k).symm.norm_map]
  exact ((lpBlockDiag A).le_opNorm _).trans <| by
    rw [(modeSplit k).norm_map]
    exact mul_le_mul_of_nonneg_right (LinearMap.mkContinuous_norm_le _ (norm_nonneg A) _)
      (norm_nonneg ψ)

theorem continuous_modeLiftOp {n : ℕ} (k : Fin n) :
    Continuous (modeLiftOp k :
      (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) → (BosonFockSpace n →L[ℂ] BosonFockSpace n)) :=
  ((modeLiftOp k).toLinearMap.mkContinuous 1 fun A ↦
    (norm_modeLiftOp_le k A).trans_eq (one_mul _).symm).continuous

private lemma fockBasis_eq_modeSlice {n : ℕ} (k : Fin n) (m : Fin n → ℕ) :
    fockBasis n m = modeSlice k (fun j ↦ m j.1) (fockBasis 1 (fun _ ↦ m k)) := by
  rw [modeSlice_fockBasis]
  exact congrArg (fockBasis n) (funext fun j ↦ by by_cases h : j = k <;> simp [h])

private theorem ext_fockBasis {n : ℕ} {A B : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (h : ∀ m : Fin n → ℕ, A (fockBasis n m) = B (fockBasis n m)) : A = B :=
  ContinuousLinearMap.ext fun ψ ↦ ((fockBasis n).hasSum_repr ψ).mapL A |>.unique
    ((((fockBasis n).hasSum_repr ψ).mapL B).congr_fun fun m ↦ by rw [map_smul, map_smul, h m])

theorem modeLiftOp_L2piMul {n : ℕ} (k : Fin n) (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)
    (F : Fin n → Lp ℂ 2 (volume : Measure ℝ)) :
    modeLiftOp k A (TauCeti.L2piMul F) =
      TauCeti.L2piMul (Function.update F k (modeOneEquiv (A (modeOneEquiv.symm (F k))))) := by
  apply (fockBasis n).repr.injective; ext a
  rw [(fockBasis n).repr_apply_apply, (fockBasis n).repr_apply_apply]
  have hadj : (modeLiftOp k A).adjoint = modeLiftOp k A.adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, map_star]
  conv_lhs =>
    rw [← ContinuousLinearMap.adjoint_inner_left, hadj, fockBasis_eq_modeSlice k a,
      modeLiftOp_apply_modeSlice, modeSlice_def, TauCeti.L2piMulSlot_apply,
      TauCeti.inner_L2piMul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
  have hk_eq : ⟪modeOneEquiv (A.adjoint (fockBasis 1 (fun _ ↦ a k))), F k⟫_ℂ =
      ⟪TauCeti.hermiteFunctionLp ℂ (a k), modeOneEquiv (A (modeOneEquiv.symm (F k)))⟫_ℂ := by
    rw [← modeOneEquiv.apply_symm_apply (F k), modeOneEquiv.inner_map_map,
      ContinuousLinearMap.adjoint_inner_left, ← modeOneEquiv.inner_map_map, modeOneEquiv_fockBasis]
    simp [modeOneEquiv.apply_symm_apply]
  have hrest :
      (∏ j ∈ Finset.univ.erase k, ⟪Function.update (fun j ↦ if h : j = k then
        TauCeti.hermiteFunctionLp ℂ 0 else TauCeti.hermiteFunctionLp ℂ (a j)) k
          (modeOneEquiv (A.adjoint (fockBasis 1 (fun _ ↦ a k)))) j, F j⟫_ℂ) =
      ∏ j ∈ Finset.univ.erase k, ⟪TauCeti.hermiteFunctionLp ℂ (a j),
        Function.update F k (modeOneEquiv (A (modeOneEquiv.symm (F k)))) j⟫_ℂ :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hk_eq, hrest, fockBasis_def, TauCeti.hermiteFunctionPiBasis_apply, TauCeti.inner_L2piMul,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]

theorem modeLiftOp_fockDiagOp {n : ℕ} (k : Fin n) {w : (Fin 1 → ℕ) → ℝ}
    (hw : Summable fun r : Fin 1 → ℕ ↦ |w r|) (m : Fin n → ℕ) :
    modeLiftOp k (fockDiagOp w) (fockBasis n m) = (w (fun _ ↦ m k) : ℂ) • fockBasis n m := by
  rw [fockBasis_eq_modeSlice k m, modeLiftOp_apply_modeSlice, fockDiagOp_apply_fockBasis hw,
    map_smul]

theorem commute_modeLiftOp {n : ℕ} {j k : Fin n} (hjk : j ≠ k)
    (A B : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) :
    Commute (modeLiftOp j A) (modeLiftOp k B) := ext_fockBasis fun m ↦ by
  simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, fockBasis_def,
    TauCeti.hermiteFunctionPiBasis_apply, modeLiftOp_L2piMul]
  refine congrArg TauCeti.L2piMul (funext fun i ↦ ?_)
  by_cases hij : i = j <;> by_cases hik : i = k
  · exact (hjk (hij.symm.trans hik)).elim
  · subst hij; simp [hjk]
  · subst hik; simp [hjk.symm]
  · simp [hij, hik]

private def weylFactor (z : ℂ) (a b : ℕ) : ℂ :=
  ∫ x : ℝ, (TauCeti.hermiteFunction a x : ℂ) * (Complex.exp (Complex.I *
    ((Real.sqrt 2 * z.im * x - z.re * z.im : ℝ) : ℂ)) *
    (TauCeti.hermiteFunction b (x - Real.sqrt 2 * z.re) : ℂ))

private theorem inner_fockBasis_weylUnitary_eq_prod_F {n : ℕ} (v : Fin n → ℂ) (a b : Fin n → ℕ) :
    ⟪fockBasis n a, weylUnitary v (fockBasis n b)⟫_ℂ =
      ∏ j : Fin n, weylFactor (v j) (a j) (b j) := by
  have hmp : MeasurePreserving (fun ξ : Fin n → ℝ ↦ fun j ↦ ξ j - Real.sqrt 2 * (v j).re)
      (Measure.pi fun _ : Fin n ↦ volume) (Measure.pi fun _ : Fin n ↦ volume) :=
    MeasureTheory.measurePreserving_pi _ _ fun j ↦
      MeasureTheory.measurePreserving_sub_right volume (Real.sqrt 2 * (v j).re)
  dsimp only [weylFactor]
  rw [← MeasureTheory.integral_fintype_prod_eq_prod, L2.inner_def, fockBasis_def]
  refine integral_congr_ae ?_
  filter_upwards [TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) a,
    coeFn_weylUnitary v (TauCeti.hermiteFunctionPiBasis ℂ (Fin n) b),
    hmp.quasiMeasurePreserving.tendsto_ae.eventually
      (TauCeti.coeFn_hermiteFunctionPiBasis ℂ (Fin n) b)] with ξ ha hweyl hshift
  rw [hweyl, weylOp_def, ha, hshift, RCLike.inner_apply, starRingEnd_apply, star_def]
  simp only [Complex.coe_algebraMap, map_prod, Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * ((Real.sqrt 2 * ∑ j : Fin n, (v j).im * ξ j -
      ∑ j : Fin n, (v j).re * (v j).im : ℝ) : ℂ)) =
      ∏ j : Fin n, Complex.exp (Complex.I * ((Real.sqrt 2 * (v j).im * ξ j -
        (v j).re * (v j).im : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, Finset.mul_sum]; congr 1
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [mul_comm _ (∏ j : Fin n, (TauCeti.hermiteFunction (a j) (ξ j) : ℂ)), ← mul_assoc, hexp,
    mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

private theorem inner_fockBasis_weylUnitary_single_eq_prod {n : ℕ} (k : Fin n) (u : Fin 1 → ℂ)
    (a b : Fin n → ℕ) :
    ⟪fockBasis n a, weylUnitary (Pi.single k (u 0)) (fockBasis n b)⟫_ℂ =
      if (fun j : {j : Fin n // j ≠ k} ↦ a j.1) = (fun j ↦ b j.1) then
        ⟪fockBasis 1 (fun _ ↦ a k), weylUnitary u (fockBasis 1 (fun _ ↦ b k))⟫_ℂ
      else 0 := by
  let v : Fin n → ℂ := Pi.single k (u 0)
  rw [inner_fockBasis_weylUnitary_eq_prod_F v a b, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
    show weylFactor (v k) (a k) (b k) =
      ⟪fockBasis 1 (fun _ ↦ a k), weylUnitary u (fockBasis 1 (fun _ ↦ b k))⟫_ℂ by
      rw [inner_fockBasis_weylUnitary_eq_prod_F u, Fin.prod_univ_one]; simp [v]]
  have hrest (j : Fin n) (hjk : j ≠ k) :
      weylFactor (v j) (a j) (b j) = if a j = b j then 1 else 0 := by
    simp only [weylFactor, v, Pi.single_eq_of_ne hjk, Complex.zero_im, Complex.zero_re, mul_zero,
      zero_mul, sub_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, ← Complex.ofReal_mul]
    rw [integral_complex_ofReal, TauCeti.integral_hermiteFunction_mul_hermiteFunction]
    split_ifs <;> simp
  by_cases heq : (fun j : {j : Fin n // j ≠ k} ↦ a j.1) = (fun j ↦ b j.1)
  · rw [ite_eq_left heq, Finset.prod_eq_one fun j hj ↦ by
      have hjk : j ≠ k := Finset.ne_of_mem_erase hj
      rw [hrest j hjk, ite_eq_left (congrFun heq ⟨j, hjk⟩)], mul_one]
  · rw [ite_eq_right heq]; obtain ⟨j, hj⟩ := Function.ne_iff.mp heq
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (by rw [hrest j.1 j.2, ite_eq_right hj]), mul_zero]

theorem modeLiftOp_weylUnitary {n : ℕ} (k : Fin n) (u : Fin 1 → ℂ) :
    modeLiftOp k (weylUnitary u).toLinearIsometry.toContinuousLinearMap =
      (weylUnitary (Pi.single k (u 0))).toLinearIsometry.toContinuousLinearMap :=
  ext_fockBasis fun b ↦ (fockBasis n).repr.injective <| by
    ext a
    simp only [(fockBasis n).repr_apply_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, inner_fockBasis_weylUnitary_single_eq_prod k u a b]
    conv_lhs =>
      rw [fockBasis_eq_modeSlice k a, fockBasis_eq_modeSlice k b, modeLiftOp_apply_modeSlice,
        inner_modeSlice]
    rfl

/-- Partial-trace single-mode marginal $\rho_k = \mathrm{Tr}_{-k}(\rho)$ on `BosonFockSpace 1`
for an $n$-mode operator $\rho$ on `BosonFockSpace n`. -/
def modeMarginalOp {n : ℕ} (k : Fin n) (ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    BosonFockSpace 1 →L[ℂ] BosonFockSpace 1 :=
  ∑' m' : {j : Fin n // j ≠ k} → ℕ,
    (modeSlice k m').toContinuousLinearMap.adjoint ∘L ρ ∘L (modeSlice k m').toContinuousLinearMap

theorem modeMarginalOp_def {n : ℕ} (k : Fin n) (ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n) :
    modeMarginalOp k ρ = ∑' m' : {j : Fin n // j ≠ k} → ℕ,
      (modeSlice k m').toContinuousLinearMap.adjoint ∘L ρ ∘L
        (modeSlice k m').toContinuousLinearMap := by rfl

private theorem hasSum_modeMarginalOp_of_mem_traceClass {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n} (hρ : ρ ∈ tcSub (BosonFockSpace n)) :
    modeMarginalOp k ρ ∈ tcSub (BosonFockSpace 1) ∧ HasSum (fun m' : {j : Fin n // j ≠ k} → ℕ ↦
      (modeSlice k m').toContinuousLinearMap.adjoint ∘L ρ ∘L
        (modeSlice k m').toContinuousLinearMap) (modeMarginalOp k ρ) := by
  let g := (TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
    (BosonFockSpace 1) (BosonFockSpace 1)
  have hg_eq : (g : (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) → ℝ≥0∞) =
      ContinuousLinearMap.nuclearENorm := by
    ext T; simp [g, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass]
  have : CompleteSpace g.Carrier :=
    TauCeti.OperatorGauge.completeSpace_carrier_of_lowerSemicontinuous
      (hg_eq ▸ ContinuousLinearMap.lowerSemicontinuous_nuclearENorm)
  obtain ⟨S₁, S₂, hS₁, hS₂, hfac, _⟩ :=
    ContinuousLinearMap.exists_isHilbertSchmidt_adjoint_comp_of_mem_traceClass hρ
  let Q (m' : {j : Fin n // j ≠ k} → ℕ) := (modeSlice k m').toContinuousLinearMap
  have hQ_pars (v : BosonFockSpace n) : ∑' m', ‖(Q m').adjoint v‖ₑ ^ 2 = ‖v‖ₑ ^ 2 := by
    have hnorm : ∑' m', ‖(Q m').adjoint v‖ ^ 2 = ‖v‖ ^ 2 := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two, (modeSplit k).norm_map, Q,
        modeSlice_adjoint_apply] using
        (lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (modeSplit k v)).symm
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (((lp.memℓp (modeSplit k v)).summable (by norm_num)).congr fun m' ↦ by
        simp [Q, modeSlice_adjoint_apply])]
  have hsq {S : BosonFockSpace n →L[ℂ] BosonFockSpace n} (hS : S.IsHilbertSchmidt) :
      Summable fun m' ↦ (S ∘L Q m').hilbertSchmidtNorm ^ 2 :=
    (NNReal.summable_coe.mpr (ENNReal.summable_toNNReal_of_tsum_ne_top
      ((ContinuousLinearMap.tsum_hilbertSchmidtEnergy_comp_right S (fockBasis n) (fockBasis 1) Q
        hQ_pars).symm ▸ (S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top
        (fockBasis n)).mp hS))).congr fun m' ↦ by
      simpa [ENNReal.toReal] using
        (ContinuousLinearMap.sq_hilbertSchmidtNorm (S ∘L Q m') (fockBasis 1)).symm
  have hterm (m') : (Q m').adjoint ∘L ρ ∘L Q m' = (S₂ ∘L Q m').adjoint ∘L (S₁ ∘L Q m') := by
    rw [hfac, ContinuousLinearMap.adjoint_comp]; simp only [ContinuousLinearMap.comp_assoc]
  let c : ({j : Fin n // j ≠ k} → ℕ) → g.Carrier := fun m' ↦ ⟨(Q m').adjoint ∘L ρ ∘L Q m',
    hterm m' ▸ (hS₂.comp_right (Q m')).adjoint.comp_mem_traceClass (hS₁.comp_right (Q m'))⟩
  have hsum_c : Summable c := .of_norm_bounded (g := fun m' ↦ (1 / 2 : ℝ) *
      ((S₂ ∘L Q m').hilbertSchmidtNorm ^ 2 + (S₁ ∘L Q m').hilbertSchmidtNorm ^ 2))
      (((hsq hS₂).add (hsq hS₁)).mul_left _) fun m' ↦ by
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hS₂.comp_right (Q m')).adjoint.nuclearENorm_comp_le_ofReal (hS₁.comp_right (Q m')))
    rw [← hterm, ContinuousLinearMap.hilbertSchmidtNorm_adjoint, ENNReal.toReal_ofReal
      (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _))] at hto
    rw [TauCeti.OperatorGauge.Carrier.norm_def, hg_eq]
    linarith [sq_nonneg ((S₂ ∘L Q m').hilbertSchmidtNorm - (S₁ ∘L Q m').hilbertSchmidtNorm)]
  have hhas := hsum_c.hasSum.mapL (TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL g)
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMapL_apply] at hhas
  exact ⟨(modeMarginalOp_def k ρ).trans hhas.tsum_eq ▸ (∑' m', c m').mem_finiteSubmodule,
    (modeMarginalOp_def k ρ).trans hhas.tsum_eq ▸ hhas⟩

theorem modeMarginalOp_mem_traceClass {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule) :
    modeMarginalOp k ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace 1) (BosonFockSpace 1)).finiteSubmodule :=
  (hasSum_modeMarginalOp_of_mem_traceClass k hρ).1

theorem operatorTrace_comp_modeMarginalOp {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (A : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) :
    (A ∘L modeMarginalOp k ρ).operatorTrace = (modeLiftOp k A ∘L ρ).operatorTrace := by
  obtain ⟨hmarg, hhas⟩ := hasSum_modeMarginalOp_of_mem_traceClass k hρ
  let e : (Fin 1 → ℕ) × ({j : Fin n // j ≠ k} → ℕ) ≃ (Fin n → ℕ) :=
    ((Equiv.funUnique (Fin 1) ℕ).prodCongr (Equiv.refl _)).trans (Equiv.funSplitAt k ℕ).symm
  have hadj : (modeLiftOp k A).adjoint = modeLiftOp k A.adjoint := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, map_star]
  have hdiag (r : Fin 1 → ℕ) : ⟪fockBasis 1 r, (A ∘L modeMarginalOp k ρ) (fockBasis 1 r)⟫_ℂ =
      ∑' m', ⟪fockBasis n (e (r, m')), (modeLiftOp k A ∘L ρ) (fockBasis n (e (r, m')))⟫_ℂ := by
    have hs := (hhas.mapL (ContinuousLinearMap.apply ℂ (BosonFockSpace 1) (fockBasis 1 r))).mapL
      (innerSL ℂ (A.adjoint (fockBasis 1 r)))
    rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left]
    change (innerSL ℂ (A.adjoint (fockBasis 1 r)))
      ((ContinuousLinearMap.apply ℂ (BosonFockSpace 1) (fockBasis 1 r)) (modeMarginalOp k ρ)) = _
    rw [← hs.tsum_eq]; refine tsum_congr fun m' ↦ ?_
    have hem : fockBasis n (e (r, m')) = modeSlice k m' (fockBasis 1 r) := by
      rw [modeSlice_fockBasis]
      exact congrArg (fockBasis n) (funext fun j ↦ by by_cases hj : j = k <;> simp [hj, e])
    simp only [innerSL_apply_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right, LinearIsometry.coe_toContinuousLinearMap]
    rw [← modeLiftOp_apply_modeSlice, ← hadj, ContinuousLinearMap.adjoint_inner_left, ← hem]
  rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (mem_tc_left hmarg A) (fockBasis 1),
    ← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
      (mem_tc_left hρ (modeLiftOp k A)) (fockBasis n), ← e.tsum_eq]
  simp_rw [hdiag]; exact (e.summable_iff.mpr
    (ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (mem_tc_left hρ (modeLiftOp k A)) (fockBasis n))).tsum_prod.symm

theorem isDensityOp_modeMarginalOp {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n} (hρ : IsDensityOp ρ) :
    IsDensityOp (modeMarginalOp k ρ) := by
  obtain ⟨hmarg, hhas⟩ := hasSum_modeMarginalOp_of_mem_traceClass k hρ.mem_traceClass
  rw [isDensityOp_def]; refine ⟨(ContinuousLinearMap.isPositive_iff_complex _).mpr fun x ↦ ?_,
    hmarg, ?_⟩
  · have hs := (hhas.mapL (ContinuousLinearMap.apply ℂ (BosonFockSpace 1) x)).mapL (innerSL ℂ x)
    have hterm (m' : {j : Fin n // j ≠ k} → ℕ) :
        ⟪x, ((modeSlice k m').toContinuousLinearMap.adjoint ∘L ρ ∘L
          (modeSlice k m').toContinuousLinearMap) x⟫_ℂ =
          ((RCLike.re ⟪ρ (modeSlice k m' x), modeSlice k m' x⟫_ℂ : ℝ) : ℂ) := by
      have hp := ((ContinuousLinearMap.isPositive_iff_complex _).mp hρ.isPositive)
        (modeSlice k m' x)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
        LinearIsometry.coe_toContinuousLinearMap]
      rw [← inner_conj_symm]; change (starRingEnd ℂ) ⟪ρ (modeSlice k m' x), _⟫_ℂ = _
      rw [← hp.1, Complex.conj_ofReal]; rfl
    have hre_sum : Summable fun m' ↦ RCLike.re ⟪ρ (modeSlice k m' x), modeSlice k m' x⟫_ℂ :=
      (Complex.reCLM.summable hs.summable).congr fun m' ↦ by
        simp only [Complex.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
          hterm m', Complex.ofReal_re]
    have heq : ⟪x, modeMarginalOp k ρ x⟫_ℂ =
        ((∑' m', RCLike.re ⟪ρ (modeSlice k m' x), modeSlice k m' x⟫_ℂ : ℝ) : ℂ) := by
      simpa [innerSL_apply_apply] using
        hs.unique ((hre_sum.hasSum.mapL Complex.ofRealCLM).congr_fun fun m' ↦ hterm m')
    rw [← inner_conj_symm, heq, Complex.conj_ofReal]
    exact ⟨rfl, tsum_nonneg fun m' ↦
      (((ContinuousLinearMap.isPositive_iff_complex _).mp hρ.isPositive) (modeSlice k m' x)).2⟩
  · have h := operatorTrace_comp_modeMarginalOp k hρ.mem_traceClass 1
    rw [show (1 : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) ∘L modeMarginalOp k ρ =
        modeMarginalOp k ρ from ContinuousLinearMap.ext fun _ ↦ rfl,
      show modeLiftOp k (1 : BosonFockSpace 1 →L[ℂ] BosonFockSpace 1) ∘L ρ = ρ from by
        rw [map_one]; exact ContinuousLinearMap.ext fun _ ↦ rfl] at h
    rw [h, hρ.operatorTrace]

@[simp]
theorem opCharFun_modeMarginalOp {n : ℕ} (k : Fin n)
    {ρ : BosonFockSpace n →L[ℂ] BosonFockSpace n}
    (hρ : ρ ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
      (BosonFockSpace n) (BosonFockSpace n)).finiteSubmodule)
    (u : Fin 1 → ℂ) : opCharFun (modeMarginalOp k ρ) u = opCharFun ρ (Pi.single k (u 0)) := by
  rw [opCharFun_def, opCharFun_def, operatorTrace_comp_modeMarginalOp k hρ, modeLiftOp_weylUnitary]

/-- The $n$-mode product operator $\bigotimes_{k=0}^{n-1} \sigma_k =
\prod_{k=0}^{n-1} \mathrm{modeLiftOp}\,k\,(\sigma_k)$ on `BosonFockSpace n`. -/
def modeProdOp {n : ℕ} (σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)) :
    BosonFockSpace n →L[ℂ] BosonFockSpace n :=
  (List.ofFn fun k : Fin n ↦ modeLiftOp k (σ k)).prod

theorem modeProdOp_def {n : ℕ} (σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)) :
    modeProdOp σ = (List.ofFn fun k : Fin n ↦ modeLiftOp k (σ k)).prod := by rfl

private theorem list_prod_modeLiftOp_L2piMul {n : ℕ}
    (σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1))
    (F : Fin n → Lp ℂ 2 (volume : Measure ℝ)) : ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun k ↦ modeLiftOp k (σ k)).prod (TauCeti.L2piMul F) = TauCeti.L2piMul fun j ↦
        if j ∈ l then modeOneEquiv (σ j (modeOneEquiv.symm (F j))) else F j
  | [], _ => by simp
  | k :: ks, hnod => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hnod
    rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
      list_prod_modeLiftOp_L2piMul σ F ks hks, modeLiftOp_L2piMul]
    exact congrArg TauCeti.L2piMul (funext fun j ↦ by by_cases hj : j = k <;> simp [hj, hk])

theorem modeProdOp_L2piMul {n : ℕ} (σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1))
    (F : Fin n → Lp ℂ 2 (volume : Measure ℝ)) : modeProdOp σ (TauCeti.L2piMul F) =
      TauCeti.L2piMul fun j : Fin n ↦ modeOneEquiv (σ j (modeOneEquiv.symm (F j))) := by
  rw [modeProdOp_def, List.ofFn_eq_map,
    list_prod_modeLiftOp_L2piMul σ F (List.finRange n) (List.nodup_finRange n)]
  exact congrArg TauCeti.L2piMul (funext fun j ↦ by simp)

private theorem l2piMul_smul_list {n : ℕ} (c : Fin n → ℂ)
    (F : Fin n → Lp ℂ 2 (volume : Measure ℝ)) : ∀ (l : List (Fin n)), l.Nodup →
      TauCeti.L2piMul (fun j ↦ if j ∈ l then c j • F j else F j) =
        (l.map c).prod • TauCeti.L2piMul F
  | [], _ => by simp
  | k :: ks, hnod => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hnod
    let G : Fin n → Lp ℂ 2 (volume : Measure ℝ) := fun j ↦ if j ∈ ks then c j • F j else F j
    have hG_upd : Function.update G k (F k) = G :=
      funext fun j ↦ by by_cases hj : j = k <;> simp [G, hj, hk]
    rw [show (fun j ↦ if j ∈ k :: ks then c j • F j else F j) = Function.update G k (c k • F k)
        from funext fun j ↦ by by_cases hj : j = k <;> simp [G, hj],
      TauCeti.L2piMul_update_smul, hG_upd, l2piMul_smul_list c F ks hks, List.map_cons,
      List.prod_cons, smul_smul]

private theorem l2piMul_smul_univ {n : ℕ} (c : Fin n → ℂ)
    (F : Fin n → Lp ℂ 2 (volume : Measure ℝ)) :
    TauCeti.L2piMul (fun j ↦ c j • F j) = (∏ j : Fin n, c j) • TauCeti.L2piMul F := by
  simpa [show ((List.finRange n).map c).prod = ∏ j : Fin n, c j from rfl] using
    l2piMul_smul_list c F (List.finRange n) (List.nodup_finRange n)

theorem fockDiagOp_prodThermalFockProb_eq_modeProdOp {n : ℕ} {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    fockDiagOp (prodThermalFockProb s) = modeProdOp fun k : Fin n ↦
      fockDiagOp (fun m : Fin 1 → ℕ ↦ extendedThermalFockProb (s k) (m 0)) :=
  ext_fockBasis fun m ↦ by
    rw [fockDiagOp_apply_fockBasis (summable_abs_prodThermalFockProb hs), fockBasis_def,
      TauCeti.hermiteFunctionPiBasis_apply, modeProdOp_L2piMul]
    have heval (j : Fin n) : modeOneEquiv (fockDiagOp
        (fun r : Fin 1 → ℕ ↦ extendedThermalFockProb (s j) (r 0))
        (modeOneEquiv.symm (TauCeti.hermiteFunctionLp ℂ (m j)))) =
        (extendedThermalFockProb (s j) (m j) : ℂ) • TauCeti.hermiteFunctionLp ℂ (m j) := by
      rw [modeOneEquiv_symm_hermiteFunctionLp, fockDiagOp_apply_fockBasis
        (summable_abs_extendedThermalFockProb_one (hs j)), map_smul, modeOneEquiv_fockBasis]
    simp_rw [heval, l2piMul_smul_univ, prodThermalFockProb_def, Complex.ofReal_prod]

theorem prodThermalOp_eq_modeProdOp {n : ℕ} {s : Fin n → EReal}
    (hs : ∀ k : Fin n, (0 : EReal) < s k) :
    prodThermalOp s = modeProdOp fun k : Fin n ↦ thermalOp (s k) := by
  simpa [prodThermalOp_def, thermalOp_def] using fockDiagOp_prodThermalFockProb_eq_modeProdOp hs

private theorem isSelfAdjoint_list_prod_modeLiftOp {n : ℕ}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)} (hσ : ∀ k, IsSelfAdjoint (σ k)) :
    ∀ (l : List (Fin n)), l.Nodup → IsSelfAdjoint (l.map fun k ↦ modeLiftOp k (σ k)).prod
  | [], _ => by simp
  | k :: ks, hnod => by
    obtain ⟨hk, hks⟩ := List.nodup_cons.mp hnod
    have hcomm : Commute (modeLiftOp k (σ k)) (ks.map fun j ↦ modeLiftOp j (σ j)).prod :=
      Commute.list_prod_right _ _ fun _ hmem ↦ by
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
        exact commute_modeLiftOp (by rintro rfl; exact hk hj) _ _
    rw [List.map_cons, List.prod_cons, IsSelfAdjoint, star_mul,
      (isSelfAdjoint_list_prod_modeLiftOp hσ ks hks).star_eq,
      ((hσ k).map (modeLiftOp k)).star_eq, hcomm.eq]

theorem isSelfAdjoint_modeProdOp {n : ℕ}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)} (hσ : ∀ k, IsSelfAdjoint (σ k)) :
    IsSelfAdjoint (modeProdOp σ) := by
  rw [modeProdOp_def, List.ofFn_eq_map]
  exact isSelfAdjoint_list_prod_modeLiftOp hσ _ (List.nodup_finRange n)

theorem modeProdOp_piHilbertBasis_apply {n : ℕ} {κ : Fin n → Type*}
    (B : ∀ k : Fin n, HilbertBasis (κ k) ℂ (BosonFockSpace 1))
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)} {ν : ∀ k, κ k → ℝ}
    (hB : ∀ k m, σ k (B k m) = (ν k m : ℂ) • B k m) (r : ∀ k : Fin n, κ k) :
    modeProdOp σ (TauCeti.piHilbertBasis (fun k ↦ (B k).mapₗᵢ modeOneEquiv) r) =
      ((∏ k, ν k (r k) : ℝ) : ℂ) •
        TauCeti.piHilbertBasis (fun k ↦ (B k).mapₗᵢ modeOneEquiv) r := by
  rw [TauCeti.piHilbertBasis_apply, modeProdOp_L2piMul]
  simp_rw [HilbertBasis.mapₗᵢ_apply, modeOneEquiv.symm_apply_apply, hB, map_smul]
  rw [l2piMul_smul_univ, Complex.ofReal_prod]

private theorem hasSum_prod_of_nonneg : ∀ {n : ℕ} {κ : Fin n → Type*} {ν : ∀ k, κ k → ℝ},
    (∀ k, ∀ m, 0 ≤ ν k m) → (∀ k, HasSum (ν k) 1) → HasSum (fun r : ∀ k, κ k ↦ ∏ k, ν k (r k)) 1
  | 0, κ, _, _, _ => by
      have : Unique (∀ k : Fin 0, κ k) := Pi.uniqueOfIsEmpty _; simp [hasSum_unique]
  | n + 1, κ, ν, h0, hsum => by
      have ih := hasSum_prod_of_nonneg (fun j ↦ h0 j.succ) (fun j ↦ hsum j.succ)
      have hpair := (hsum 0).mul ih (Summable.mul_of_nonneg (hsum 0).summable ih.summable (h0 0)
        fun w ↦ Finset.prod_nonneg fun j _ ↦ h0 j.succ (w j))
      rw [mul_one, ← (Fin.consEquiv κ).hasSum_iff] at *
      exact hpair.congr_fun fun p ↦ by simp [Fin.prod_univ_succ]

theorem isDensityOp_modeProdOp {n : ℕ}
    {σ : Fin n → (BosonFockSpace 1 →L[ℂ] BosonFockSpace 1)} (hσ : ∀ k : Fin n, IsDensityOp (σ k)) :
    IsDensityOp (modeProdOp σ) := by
  choose κ B ν hν0 _ hsum hB using fun k : Fin n ↦ exists_eigenbasis_of_isDensityOp (hσ k)
  let E := TauCeti.piHilbertBasis fun k ↦ (B k).mapₗᵢ modeOneEquiv
  let N (r : ∀ k : Fin n, κ k) := ∏ k, ν k (r k)
  have hE (r) : modeProdOp σ (E r) = (N r : ℂ) • E r := modeProdOp_piHilbertBasis_apply B hB r
  have hprod_sa := isSelfAdjoint_modeProdOp fun k ↦ (hσ k).isSelfAdjoint
  have hprod_pos : (modeProdOp σ).IsPositive :=
    isPositive_of_eigenbasis hprod_sa E (fun r ↦ Finset.prod_nonneg fun k _ ↦ hν0 k (r k)) hE
  have hsum_N : HasSum N 1 := hasSum_prod_of_nonneg hν0 hsum
  let S := cfc Real.sqrt (modeProdOp σ)
  have hSS : S ∘L S = modeProdOp σ := by
    change S * S = modeProdOp σ
    rw [← cfc_mul Real.sqrt Real.sqrt (modeProdOp σ) Real.continuous_sqrt.continuousOn
        Real.continuous_sqrt.continuousOn,
      cfc_congr fun x hx ↦ Real.mul_self_sqrt ((StarOrderedRing.nonneg_iff_spectrum_nonneg _
        hprod_sa).mp (ContinuousLinearMap.nonneg_iff_isPositive.mpr hprod_pos) x hx),
      cfc_id' ℝ _ hprod_sa]
  have hS_adj : S.adjoint = S := by
    rw [← ContinuousLinearMap.star_eq_adjoint, (cfc_predicate Real.sqrt (modeProdOp σ)).star_eq]
  have hdiagC (r) : ⟪E r, modeProdOp σ (E r)⟫_ℂ = (N r : ℂ) := by
    rw [hE r, inner_smul_right, inner_self_eq_norm_sq_to_K, E.orthonormal.1 r]; simp
  have hdiag (r) : ‖S (E r)‖ ^ 2 = N r := Complex.ofReal_injective <| by
    rw [show ((‖S (E r)‖ ^ 2 : ℝ) : ℂ) = ⟪S (E r), S (E r)⟫_ℂ by
        rw [inner_self_eq_norm_sq_to_K]; norm_cast,
      ← ContinuousLinearMap.adjoint_inner_right, hS_adj, ← ContinuousLinearMap.comp_apply,
      hSS, hdiagC]
  have hS_HS : S.IsHilbertSchmidt := (S.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top E).mpr
    ((S.hilbertSchmidtEnergy_ne_top_iff_memℓp E).mpr (memℓp_gen (by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, hdiag] using hsum_N.summable)))
  have hmem : modeProdOp σ ∈ tcSub (BosonFockSpace n) := hSS ▸ hS_HS.comp_mem_traceClass hS_HS
  have htr : (modeProdOp σ).operatorTrace = 1 := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hmem E]
    simp_rw [hdiagC]; simpa using (hsum_N.mapL Complex.ofRealCLM).tsum_eq
  rw [isDensityOp_def]; exact ⟨hprod_pos, hmem, htr⟩

end ModeOps

end Papers.arxiv_2102_06708
