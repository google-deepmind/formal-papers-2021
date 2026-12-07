module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Risheng Liu, Jiaxin Gao, Jin Zhang, Deyu
   Meng, Zhouchen Lin, "Investigating Bi-Level Optimization for Learning and Vision from a
   Unified Perspective: A Survey and Beyond", arXiv:2101.11517 (v3),
   https://arxiv.org/abs/2101.11517. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2101_11517.ExplicitGrad

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Simplified Explicit Gradient Schemes: Truncated RAD, One-Stage RAD, Initialization, and Proxies

Approximate and structured explicit-gradient best-response (EGBR) methods for parametric bi-level
optimization on canonical real normed and Hilbert spaces, formalized under standard Lean axioms:

1. **Truncated Reverse-Mode Automatic Differentiation (TRAD)**: `tradJac`, `tradGrad`, equivalence
   with `M`-step reverse-mode accumulation `radStepGrad_eq_trad`, and contractive geometric
   truncation error bounds `norm_adjoint_fadJac_sub_tradJac_le` and `norm_fadGrad_sub_tradGrad_le`.
2. **One-stage RAD and central finite-difference Hessian-vector products**: fixed-initialization
   one-step cross-Hessian Jacobian `hasFDerivAt_llGradStep_const`, one-stage hypergradient
   `hasGradientAt_oneStage_llGradStep`, central finite-difference quotient `centralDiffHVP`,
   punctured limit `tendsto_centralDiffHVP_hessXY`, and Hilbert cross-Hessian symmetry
   `hessXY_eq_adjoint_hessYX` (`tendsto_centralDiffHVP_adjoint_hessYX`).
3. **Initialization-based, layer-wise, and proxy-based EGBR**: `initUnrollTraj` with telescoping
   identity `initUnrollTraj_eq_sub_sum` and Fréchet derivative formulas `hasFDerivAt_initUnrollTraj`
   and `fderiv_initUnrollTraj_eq_sub_sum`, first-order meta-gradient `fomamlGrad` and difference
   direction `reptileDir`, layer-wise preconditioned trajectory `layerwiseUnrollTraj`, and
   parametric best-response surrogate `proxyULObj` with Lipschitz approximation bound
   `abs_proxyULObj_sub_brValueFn_le`.

## Main declarations

- `Papers.«arxiv-2101.11517».tradJac`, `Papers.«arxiv-2101.11517».tradGrad`,
  `Papers.«arxiv-2101.11517».radStepGrad_eq_trad`,
  `Papers.«arxiv-2101.11517».norm_fadGrad_sub_tradGrad_le`
- `Papers.«arxiv-2101.11517».hasFDerivAt_llGradStep_const`,
  `Papers.«arxiv-2101.11517».hasGradientAt_oneStage_llGradStep`,
  `Papers.«arxiv-2101.11517».centralDiffHVP`,
  `Papers.«arxiv-2101.11517».tendsto_centralDiffHVP_hessXY`,
  `Papers.«arxiv-2101.11517».hessXY_eq_adjoint_hessYX`,
  `Papers.«arxiv-2101.11517».tendsto_centralDiffHVP_adjoint_hessYX`
- `Papers.«arxiv-2101.11517».initUnrollTraj`,
  `Papers.«arxiv-2101.11517».initUnrollTraj_eq_sub_sum`,
  `Papers.«arxiv-2101.11517».hasFDerivAt_initUnrollTraj`,
  `Papers.«arxiv-2101.11517».fderiv_initUnrollTraj_eq_sub_sum`
- `Papers.«arxiv-2101.11517».fomamlGrad`, `Papers.«arxiv-2101.11517».reptileDir`,
  `Papers.«arxiv-2101.11517».layerwiseUnrollTraj`, `Papers.«arxiv-2101.11517».proxyULObj`,
  `Papers.«arxiv-2101.11517».abs_proxyULObj_sub_brValueFn_le`

## Source correspondence (`arXiv:2101.11517`, `Clean.tex`)

- Section V-A, Truncated RAD (`Clean.tex` lines 1224–1238): `tradJac`, `tradGrad`,
  `radStepGrad_eq_trad`, `norm_adjoint_fadJac_sub_tradJac_le`, `norm_fadGrad_sub_tradGrad_le`.
- Section V-A, One-stage RAD & DARTS HVP (`Clean.tex` lines 1240–1261):
  `hasFDerivAt_llGradStep_const`, `hasFDerivAt_llGradStep_one_const`,
  `hasGradientAt_oneStage_llGradStep`, `centralDiffHVP`, `tendsto_centralDiffHVP_hessXY`,
  `hessXY_eq_adjoint_hessYX`, `tendsto_centralDiffHVP_adjoint_hessYX`.
- Sections V-B–V-C (`Eqs. (24)–(30)`): `initUnrollTraj`,
  `initUnrollTraj_eq_sub_sum`, `hasFDerivAt_initUnrollTraj`, `fderiv_initUnrollTraj_eq_sub_sum`,
  `fomamlGrad`, `fomamlGrad_eq_totalHypergrad_of_zero`, `norm_fomamlGrad_sub_totalHypergrad_le`,
  `reptileDir`, `reptileDir_one_step`, `reptileDir_initUnrollTraj`, `layerwiseUnrollTraj`,
  `layerwiseUnrollTraj_eq_sub_sum`, `proxyULObj`, `abs_proxyULObj_sub_brValueFn_le`,
  `hasGradientAt_proxyULObj`.
-/

public section

namespace Papers.arxiv_2101_11517

open scoped NNReal RealInnerProductSpace Topology

/-! ### 1. Truncated Reverse-Mode Automatic Differentiation (TRAD) -/

section TruncatedRAD

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Horizon-`T`, window-`M` truncated best-response Jacobian retaining only the last `M` reverse
stages `t ∈ [T + 1 - M, T + 1)`. -/
def tradJac {U₀ V₀ : Type*} [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (A : ℕ → (V₀ →L[ℝ] V₀)) (B : ℕ → (U₀ →L[ℝ] V₀)) (T M : ℕ) : U₀ →L[ℝ] V₀ :=
  ∑ t ∈ Finset.Ico (T + 1 - M) (T + 1), (stateTransition A t T).comp (B t)

lemma tradJac_def {U₀ V₀ : Type*} [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (A : ℕ → (V₀ →L[ℝ] V₀)) (B : ℕ → (U₀ →L[ℝ] V₀)) (T M : ℕ) :
    tradJac A B T M =
      ∑ t ∈ Finset.Ico (T + 1 - M) (T + 1), (stateTransition A t T).comp (B t) := by rfl

@[simp]
lemma tradJac_zero {U₀ V₀ : Type*} [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    (A : ℕ → (V₀ →L[ℝ] V₀)) (B : ℕ → (U₀ →L[ℝ] V₀)) (T : ℕ) :
    tradJac A B T 0 = 0 := by simp [tradJac_def]

/-- Truncated reverse-mode hypergradient retaining the last `M` backward stages. -/
noncomputable def tradGrad (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V)
    (T M : ℕ) (x : U) : U :=
  partialGradX F x (unrollTraj Ψ₀ Ψ x T) +
    (tradJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T M).adjoint
      (partialGradY F x (unrollTraj Ψ₀ Ψ x T))

lemma tradGrad_def (F : U → V → ℝ) (Ψ₀ : U → V) (Ψ : ℕ → V → U → V) (T M : ℕ) (x : U) :
    tradGrad F Ψ₀ Ψ T M x =
      partialGradX F x (unrollTraj Ψ₀ Ψ x T) +
        (tradJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T M).adjoint
          (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) := by rfl

/-- Running `M ≤ T + 1` backward steps of `radStepGrad` coincides with
`gT + (tradJac A B T M)* lamT`. -/
theorem radStepGrad_eq_trad (A : ℕ → (V →L[ℝ] V)) (B : ℕ → (U →L[ℝ] V))
    (gT : U) (lamT : V) {T M : ℕ} (hM : M ≤ T + 1) :
    radStepGrad A B gT lamT T M = gT + (tradJac A B T M).adjoint lamT := by
  rw [tradJac_def]
  exact radStepGrad_eq_sum_Ico A B gT lamT hM

/-- Operator-norm bound `‖stateTransition A t T‖ ≤ q ^ (T - t)` when each stage operator `A_i`
(`1 ≤ i ≤ T`) is `q`-contractive. -/
lemma norm_stateTransition_le {V₀ : Type*} [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {A : ℕ → (V₀ →L[ℝ] V₀)} {q : ℝ} {T : ℕ} (hq0 : 0 ≤ q)
    (hA : ∀ i, 1 ≤ i → i ≤ T → ‖A i‖ ≤ q) {t : ℕ} (ht : t ≤ T) :
    ‖stateTransition A t T‖ ≤ q ^ (T - t) := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simpa using ContinuousLinearMap.norm_id_le
  | succ k ih =>
    rcases eq_or_lt_of_le ht with rfl | hlt
    · rw [Nat.sub_self, pow_zero, stateTransition_self]
      exact ContinuousLinearMap.norm_id_le
    · have htk : t ≤ k := Nat.lt_succ_iff.mp hlt
      have hsub : k + 1 - t = k - t + 1 := by omega
      rw [stateTransition_succ_of_le A htk, hsub, pow_succ']
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hA (k + 1) (Nat.succ_pos k) le_rfl)
          (ih (fun i hi1 hik ↦ hA i hi1 (Nat.le_succ_of_le hik)) htk)
          (norm_nonneg _) hq0)

private lemma sum_pow_le_inv_one_sub {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k ≤ 1 / (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  rw [geom_sum_eq (ne_of_lt hq1)]
  have hrew : (q ^ N - 1) / (q - 1) = (1 - q ^ N) / (1 - q) := by
    have hne : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1)
    have hne' : 1 - q ≠ 0 := ne_of_gt h1q
    field_simp
    ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq0 N)) h1q.le

/-- Contractive truncation error bound for the adjoint Jacobian difference
`(fadJac A B T - tradJac A B T M)* lamT` when `M ≤ T`, `‖A_i‖ ≤ q < 1`, and `‖B_t‖ ≤ C_B` on
discarded early steps `t ≤ T - M`. -/
theorem norm_adjoint_fadJac_sub_tradJac_le {A : ℕ → (V →L[ℝ] V)} {B : ℕ → (U →L[ℝ] V)}
    {T M : ℕ} {q C_B : ℝ} (lamT : V) (hM : M ≤ T) (hq0 : 0 ≤ q) (hq1 : q < 1) (hCB0 : 0 ≤ C_B)
    (hA : ∀ i, 1 ≤ i → i ≤ T → ‖A i‖ ≤ q) (hB : ∀ t, t ≤ T - M → ‖B t‖ ≤ C_B) :
    ‖(fadJac A B T - tradJac A B T M).adjoint lamT‖ ≤ C_B * ‖lamT‖ * q ^ M / (1 - q) := by
  have hsplit : fadJac A B T - tradJac A B T M =
      ∑ t ∈ Finset.range (T - M + 1), (stateTransition A t T).comp (B t) := by
    rw [fadJac_eq_sum_stateTransition, tradJac_def, Finset.range_eq_Ico]
    have hmid : T + 1 - M ≤ T + 1 := Nat.sub_le (T + 1) M
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le _) hmid, add_sub_cancel_right]
    have hlen : T + 1 - M = T - M + 1 := by omega
    rw [hlen, ← Finset.range_eq_Ico]
  have hnorm_diff : ‖fadJac A B T - tradJac A B T M‖ ≤ C_B * q ^ M / (1 - q) := by
    rw [hsplit]
    calc
      ‖∑ t ∈ Finset.range (T - M + 1), (stateTransition A t T).comp (B t)‖
          ≤ ∑ t ∈ Finset.range (T - M + 1), ‖(stateTransition A t T).comp (B t)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ t ∈ Finset.range (T - M + 1), q ^ (T - t) * C_B := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        have ht_le : t ≤ T - M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have htT : t ≤ T := ht_le.trans (Nat.sub_le T M)
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (norm_stateTransition_le hq0 hA htT) (hB t ht_le)
            (norm_nonneg _) (pow_nonneg hq0 _))
      _ = ∑ k ∈ Finset.range (T - M + 1), C_B * q ^ M * q ^ k := by
        rw [← Finset.sum_range_reflect (fun t ↦ q ^ (T - t) * C_B) (T - M + 1)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k ≤ T - M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hexp : T - (T - M + 1 - 1 - k) = M + k := by omega
        rw [hexp, pow_add]
        ring
      _ = C_B * q ^ M * ∑ k ∈ Finset.range (T - M + 1), q ^ k := by rw [← Finset.mul_sum]
      _ ≤ C_B * q ^ M * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left (sum_pow_le_inv_one_sub hq0 hq1 _)
          (mul_nonneg hCB0 (pow_nonneg hq0 M))
      _ = C_B * q ^ M / (1 - q) := by ring
  calc
    ‖(fadJac A B T - tradJac A B T M).adjoint lamT‖
        ≤ ‖(fadJac A B T - tradJac A B T M).adjoint‖ * ‖lamT‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fadJac A B T - tradJac A B T M‖ * ‖lamT‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ (C_B * q ^ M / (1 - q)) * ‖lamT‖ :=
      mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg lamT)
    _ = C_B * ‖lamT‖ * q ^ M / (1 - q) := by ring

/-- Contractive truncation error bound between the exact hypergradient `fadGrad` (equivalently
`radGrad`) and the `M`-step truncated hypergradient `tradGrad`:
`‖fadGrad - tradGrad‖ ≤ C_B * ‖∂F(x, y_T)/∂y_T‖ * q ^ M / (1 - q)`. -/
theorem norm_fadGrad_sub_tradGrad_le {F : U → V → ℝ} {Ψ₀ : U → V} {Ψ : ℕ → V → U → V}
    {T M : ℕ} {x : U} {q C_B : ℝ} (hM : M ≤ T) (hq0 : 0 ≤ q) (hq1 : q < 1) (hCB0 : 0 ≤ C_B)
    (hA : ∀ i, 1 ≤ i → i ≤ T → ‖stageJacY Ψ₀ Ψ x i‖ ≤ q)
    (hB : ∀ t, t ≤ T - M → ‖stageJacX Ψ₀ Ψ x t‖ ≤ C_B) :
    ‖fadGrad F Ψ₀ Ψ T x - tradGrad F Ψ₀ Ψ T M x‖ ≤
      C_B * ‖partialGradY F x (unrollTraj Ψ₀ Ψ x T)‖ * q ^ M / (1 - q) := by
  have hsub : fadGrad F Ψ₀ Ψ T x - tradGrad F Ψ₀ Ψ T M x =
      (fadJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T -
        tradJac (stageJacY Ψ₀ Ψ x) (stageJacX Ψ₀ Ψ x) T M).adjoint
        (partialGradY F x (unrollTraj Ψ₀ Ψ x T)) := by
    rw [fadGrad_def, tradGrad_def, add_sub_add_left_eq_sub, map_sub, sub_apply]
  rw [hsub]
  exact norm_adjoint_fadJac_sub_tradJac_le _ hM hq0 hq1 hCB0 hA hB

end TruncatedRAD

/-! ### 2. One-Stage RAD and Central Finite-Difference Hessian-Vector Products -/

section OneStageRAD

/-- Fréchet derivative of a single gradient-descent step `x' ↦ llGradStep f η y₀ x'` from fixed
initialization `y₀` with respect to the upper-level variable: `-(η • hessYX f x y₀)`. -/
theorem hasFDerivAt_llGradStep_const {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {η : ℝ} {y₀ : V} {x : U}
    (hf : DifferentiableAt ℝ (fun x' ↦ partialGradY f x' y₀) x) :
    HasFDerivAt (fun x' ↦ llGradStep f η y₀ x') (-(η • hessYX f x y₀)) x := by
  have hgy : HasFDerivAt (fun x' ↦ partialGradY f x' y₀) (hessYX f x y₀) x := by
    rw [hessYX_def]
    exact hf.hasFDerivAt
  have hsub : HasFDerivAt (fun x' ↦ y₀ - η • partialGradY f x' y₀) (0 - η • hessYX f x y₀) x :=
    (hasFDerivAt_const y₀ x).sub (hgy.const_smul η)
  rw [zero_sub] at hsub
  exact hsub.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' ↦ llGradStep_apply f η y₀ x')

/-- Unit-stepsize (`η = 1`) one-stage Jacobian formula
`HasFDerivAt (fun x' ↦ llGradStep f 1 y₀ x') (-hessYX f x y₀) x`. -/
theorem hasFDerivAt_llGradStep_one_const {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {y₀ : V} {x : U}
    (hf : DifferentiableAt ℝ (fun x' ↦ partialGradY f x' y₀) x) :
    HasFDerivAt (fun x' ↦ llGradStep f 1 y₀ x') (-hessYX f x y₀) x := by
  simpa only [one_smul] using hasFDerivAt_llGradStep_const (η := 1) hf

/-- One-stage reverse-mode hypergradient identity for `x' ↦ F x' (llGradStep f η y₀ x')` from
fixed initialization `y₀`: under joint differentiability of `F` at `(x, llGradStep f η y₀ x)` and
differentiability of `x' ↦ partialGradY f x' y₀` at `x`, its Hilbert gradient equals
`partialGradX F x y₁ - η • (hessYX f x y₀).adjoint (partialGradY F x y₁)`. -/
theorem hasGradientAt_oneStage_llGradStep {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {F f : U → V → ℝ} {η : ℝ} {y₀ : V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, llGradStep f η y₀ x))
    (hf : DifferentiableAt ℝ (fun x' ↦ partialGradY f x' y₀) x) :
    HasGradientAt (fun x' ↦ F x' (llGradStep f η y₀ x'))
      (partialGradX F x (llGradStep f η y₀ x) -
        η • (hessYX f x y₀).adjoint (partialGradY F x (llGradStep f η y₀ x))) x := by
  have hg := hasGradientAt_brValueFn_of_hasFDerivAt hF (hasFDerivAt_llGradStep_const (η := η) hf)
  have hadj :
      (-(η • hessYX f x y₀)).adjoint (partialGradY F x (llGradStep f η y₀ x)) =
        -(η • (hessYX f x y₀).adjoint (partialGradY F x (llGradStep f η y₀ x))) := by
    refine ext_inner_right ℝ fun u ↦ ?_
    simp [ContinuousLinearMap.adjoint_inner_left, inner_smul_left]
  rw [hadj, ← sub_eq_add_neg] at hg
  exact hg.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x' ↦ (brValueFn_apply F (fun z ↦ llGradStep f η y₀ z) x').symm)

/-- Central finite-difference Hessian-vector product estimator
`(2 ε)⁻¹ • (∂f(x, y₀ + ε v)/∂x - ∂f(x, y₀ - ε v)/∂x)`. -/
noncomputable def centralDiffHVP {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [AddCommGroup V] [Module ℝ V]
    (f : U → V → ℝ) (x : U) (y₀ v : V) (ε : ℝ) : U :=
  (2 * ε)⁻¹ • (partialGradX f x (y₀ + ε • v) - partialGradX f x (y₀ - ε • v))

lemma centralDiffHVP_def {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [AddCommGroup V] [Module ℝ V]
    (f : U → V → ℝ) (x : U) (y₀ v : V) (ε : ℝ) :
    centralDiffHVP f x y₀ v ε =
      (2 * ε)⁻¹ • (partialGradX f x (y₀ + ε • v) - partialGradX f x (y₀ - ε • v)) := by rfl

@[simp]
lemma centralDiffHVP_apply {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [AddCommGroup V] [Module ℝ V]
    (f : U → V → ℝ) (x : U) (y₀ v : V) (ε : ℝ) :
    centralDiffHVP f x y₀ v ε =
      (2 * ε)⁻¹ • (partialGradX f x (y₀ + ε • v) - partialGradX f x (y₀ - ε • v)) := by rfl

/-- As `ε → 0` (`ε ≠ 0`), the central finite-difference quotient `centralDiffHVP f x y₀ v ε`
converges to `hessXY f x y₀ v`. -/
theorem tendsto_centralDiffHVP_hessXY {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V → ℝ} {x : U} {y₀ v : V}
    (hf : DifferentiableAt ℝ (fun y' ↦ partialGradX f x y') y₀) :
    Filter.Tendsto (centralDiffHVP f x y₀ v) (𝓝[≠] 0) (𝓝 (hessXY f x y₀ v)) := by
  have hg : HasFDerivAt (fun y' ↦ partialGradX f x y') (hessXY f x y₀) y₀ := by
    rw [hessXY_def]
    exact hf.hasFDerivAt
  have hid : HasDerivAt (fun ε : ℝ ↦ ε • v) ((1 : ℝ) • v) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).smul_const v
  rw [one_smul] at hid
  have hp : HasDerivAt (fun ε : ℝ ↦ y₀ + ε • v) (0 + v) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) y₀).add hid
  rw [zero_add] at hp
  have hm : HasDerivAt (fun ε : ℝ ↦ y₀ - ε • v) (0 - v) (0 : ℝ) :=
    (hasDerivAt_const (0 : ℝ) y₀).sub hid
  rw [zero_sub] at hm
  have hg_p : HasFDerivAt (fun y' ↦ partialGradX f x y') (hessXY f x y₀)
      (y₀ + (0 : ℝ) • v) := by simpa using hg
  have hg_m : HasFDerivAt (fun y' ↦ partialGradX f x y') (hessXY f x y₀)
      (y₀ - (0 : ℝ) • v) := by simpa using hg
  have hdiff : HasDerivAt
      (fun ε : ℝ ↦ partialGradX f x (y₀ + ε • v) - partialGradX f x (y₀ - ε • v))
      ((2 : ℝ) • hessXY f x y₀ v) (0 : ℝ) := by
    have hsub : HasDerivAt
        (fun ε : ℝ ↦ partialGradX f x (y₀ + ε • v) - partialGradX f x (y₀ - ε • v))
        (hessXY f x y₀ v - hessXY f x y₀ (-v)) (0 : ℝ) :=
      (hg_p.comp_hasDerivAt (0 : ℝ) hp).sub (hg_m.comp_hasDerivAt (0 : ℝ) hm)
    have hval : hessXY f x y₀ v - hessXY f x y₀ (-v) = (2 : ℝ) • hessXY f x y₀ v := by
      rw [map_neg, sub_neg_eq_add, ← two_smul ℝ]
    rwa [hval] at hsub
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hdiff
  simp only [zero_add, zero_smul, add_zero, sub_zero, sub_self] at hslope
  have hscale := ((continuous_const_smul (2 : ℝ)⁻¹).tendsto ((2 : ℝ) • hessXY f x y₀ v)).comp
    hslope
  convert hscale using 1
  · ext ε
    simp only [Function.comp_apply, centralDiffHVP_apply, smul_smul, mul_inv_rev, mul_comm]
  · rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

private noncomputable def dualProdFstToVec {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ((U × V) →L[ℝ] ℝ) →L[ℝ] U :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (InnerProductSpace.toDual ℝ U).symm (φ.comp (.inl ℝ U V))
      map_add' := fun φ ψ ↦ by
        have h : (φ + ψ).comp (ContinuousLinearMap.inl ℝ U V) =
            φ.comp (.inl ℝ U V) + ψ.comp (.inl ℝ U V) := by ext; rfl
        rw [h, map_add]
      map_smul' := fun c φ ↦ by
        have h : (c • φ).comp (ContinuousLinearMap.inl ℝ U V) =
            c • (φ.comp (.inl ℝ U V)) := by ext; rfl
        rw [h, LinearIsometryEquiv.map_smulₛₗ]
        simp }
    1
    (fun φ ↦ by
      change ‖(InnerProductSpace.toDual ℝ U).symm (φ.comp (.inl ℝ U V))‖ ≤ 1 * ‖φ‖
      rw [one_mul, LinearIsometryEquiv.norm_map]
      exact (φ.opNorm_comp_le (.inl ℝ U V)).trans
        (mul_le_of_le_one_right (norm_nonneg φ)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by simp)))

private noncomputable def dualProdSndToVec {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    ((U × V) →L[ℝ] ℝ) →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ (InnerProductSpace.toDual ℝ V).symm (φ.comp (.inr ℝ U V))
      map_add' := fun φ ψ ↦ by
        have h : (φ + ψ).comp (ContinuousLinearMap.inr ℝ U V) =
            φ.comp (.inr ℝ U V) + ψ.comp (.inr ℝ U V) := by ext; rfl
        rw [h, map_add]
      map_smul' := fun c φ ↦ by
        have h : (c • φ).comp (ContinuousLinearMap.inr ℝ U V) =
            c • (φ.comp (.inr ℝ U V)) := by ext; rfl
        rw [h, LinearIsometryEquiv.map_smulₛₗ]
        simp }
    1
    (fun φ ↦ by
      change ‖(InnerProductSpace.toDual ℝ V).symm (φ.comp (.inr ℝ U V))‖ ≤ 1 * ‖φ‖
      rw [one_mul, LinearIsometryEquiv.norm_map]
      exact (φ.opNorm_comp_le (.inr ℝ U V)).trans
        (mul_le_of_le_one_right (norm_nonneg φ)
          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp)))

private lemma hasFDerivAt_partialGradX_of_contDiffAt {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : U → V → ℝ} {x : U} {y₀ : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y₀)) :
    HasFDerivAt (fun y' ↦ partialGradX f x y')
      (dualProdFstToVec.comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inr ℝ U V))) y₀ := by
  have hev_diff : ∀ᶠ p in 𝓝 (x, y₀), DifferentiableAt ℝ (Function.uncurry f) p := by
    filter_upwards [hf.eventually (by simp)] with p hp
    exact hp.differentiableAt two_ne_zero
  have hcont : ContinuousAt (fun y' : V ↦ (x, y')) y₀ :=
    continuousAt_const.prodMk continuousAt_id
  have hev_eq : (fun y' ↦ partialGradX f x y') =ᶠ[𝓝 y₀]
      fun y' ↦ dualProdFstToVec (fderiv ℝ (Function.uncurry f) (x, y')) := by
    filter_upwards [hcont.eventually hev_diff] with y' hy'
    have hc := hy'.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y')
    have hcf : fderiv ℝ (fun x' ↦ f x' y') x =
        (fderiv ℝ (Function.uncurry f) (x, y')).comp (.inl ℝ U V) := hc.fderiv
    rw [partialGradX_def, gradient, hcf]
    rfl
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun y' ↦ dualProdFstToVec (fderiv ℝ (Function.uncurry f) (x, y')))
      (dualProdFstToVec.comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inr ℝ U V))) y₀ := by
    have h1 : HasFDerivAt (fun y' ↦ fderiv ℝ (Function.uncurry f) (x, y'))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inr ℝ U V)) y₀ :=
      hfd2.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y₀)
    exact dualProdFstToVec.hasFDerivAt.comp y₀ h1
  exact hcomp.congr_of_eventuallyEq hev_eq

private lemma hasFDerivAt_partialGradY_of_contDiffAt {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {x : U} {y₀ : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y₀)) :
    HasFDerivAt (fun x' ↦ partialGradY f x' y₀)
      (dualProdSndToVec.comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inl ℝ U V))) x := by
  have hev_diff : ∀ᶠ p in 𝓝 (x, y₀), DifferentiableAt ℝ (Function.uncurry f) p := by
    filter_upwards [hf.eventually (by simp)] with p hp
    exact hp.differentiableAt two_ne_zero
  have hcont : ContinuousAt (fun x' : U ↦ (x', y₀)) x :=
    continuousAt_id.prodMk continuousAt_const
  have hev_eq : (fun x' ↦ partialGradY f x' y₀) =ᶠ[𝓝 x]
      fun x' ↦ dualProdSndToVec (fderiv ℝ (Function.uncurry f) (x', y₀)) := by
    filter_upwards [hcont.eventually hev_diff] with x' hx'
    have hc : HasFDerivAt (fun y' ↦ f x' y')
        ((fderiv ℝ (Function.uncurry f) (x', y₀)).comp (.inr ℝ U V)) y₀ :=
      hx'.hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right (𝕜 := ℝ) x' y₀)
    rw [partialGradY_def, gradient, hc.fderiv]
    rfl
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt
      (fun x' ↦ dualProdSndToVec (fderiv ℝ (Function.uncurry f) (x', y₀)))
      (dualProdSndToVec.comp
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inl ℝ U V))) x := by
    have h1 : HasFDerivAt (fun x' ↦ fderiv ℝ (Function.uncurry f) (x', y₀))
        ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inl ℝ U V)) x :=
      hfd2.hasFDerivAt.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y₀)
    exact dualProdSndToVec.hasFDerivAt.comp x h1
  exact hcomp.congr_of_eventuallyEq hev_eq

/-- Symmetry of mixed Hilbert Hessians: when `Function.uncurry f` is `C²` at `(x, y₀)`,
`hessXY f x y₀ = (hessYX f x y₀).adjoint`. -/
theorem hessXY_eq_adjoint_hessYX {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {x : U} {y₀ : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y₀)) :
    hessXY f x y₀ = (hessYX f x y₀).adjoint := by
  have hxy := hasFDerivAt_partialGradX_of_contDiffAt hf
  have hyx := hasFDerivAt_partialGradY_of_contDiffAt hf
  have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry f) (x, y₀) :=
    hf.isSymmSndFDerivAt (by simp)
  ext v
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [hessXY_def, hxy.fderiv, ContinuousLinearMap.adjoint_inner_left, hessYX_def, hyx.fderiv]
  have hL :
      inner ℝ
        ((dualProdFstToVec.comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inr ℝ U V))) v) u =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) (0, v) (u, 0) := by
    change inner ℝ ((InnerProductSpace.toDual ℝ U).symm
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) (0, v)).comp (.inl ℝ U V))) u = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hR :
      inner ℝ v
        ((dualProdSndToVec.comp
          ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀)).comp (.inl ℝ U V))) u) =
        fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) (u, 0) (0, v) := by
    rw [real_inner_comm]
    change inner ℝ ((InnerProductSpace.toDual ℝ V).symm
      ((fderiv ℝ (fderiv ℝ (Function.uncurry f)) (x, y₀) (u, 0)).comp (.inr ℝ U V))) v = _
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), LinearIsometryEquiv.apply_symm_apply]
    rfl
  rw [hL, hR]
  exact hsymm.eq (0, v) (u, 0)

/-- When `Function.uncurry f` is `C²` at `(x, y₀)`, the central finite-difference quotient
`centralDiffHVP f x y₀ v ε` converges as `ε → 0` (`ε ≠ 0`) to `(hessYX f x y₀).adjoint v`. -/
theorem tendsto_centralDiffHVP_adjoint_hessYX {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : U → V → ℝ} {x : U} {y₀ v : V}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, y₀)) :
    Filter.Tendsto (centralDiffHVP f x y₀ v) (𝓝[≠] 0) (𝓝 ((hessYX f x y₀).adjoint v)) := by
  rw [← hessXY_eq_adjoint_hessYX hf]
  exact tendsto_centralDiffHVP_hessXY (hasFDerivAt_partialGradX_of_contDiffAt hf).differentiableAt

end OneStageRAD

/-! ### 3. Initialization-Based, Layer-Wise, and Proxy-Based EGBR -/

section InitAndProxyEGBR

/-- Initialization-coupled lower-level trajectory `y_0 = Ψ₀(x)`,
`y_{t + 1} = y_t - d_{t + 1}(y_t)` in which the upper-level variable `x` enters explicitly only
through initialization. -/
def initUnrollTraj {U V : Type*} [AddCommGroup V]
    (Ψ₀ : U → V) (d : ℕ → V → V) (x : U) : ℕ → V
  | 0 => Ψ₀ x
  | t + 1 => initUnrollTraj Ψ₀ d x t - d (t + 1) (initUnrollTraj Ψ₀ d x t)

@[simp]
lemma initUnrollTraj_zero {U V : Type*} [AddCommGroup V]
    (Ψ₀ : U → V) (d : ℕ → V → V) (x : U) :
    initUnrollTraj Ψ₀ d x 0 = Ψ₀ x := by rfl

@[simp]
lemma initUnrollTraj_succ {U V : Type*} [AddCommGroup V]
    (Ψ₀ : U → V) (d : ℕ → V → V) (x : U) (t : ℕ) :
    initUnrollTraj Ψ₀ d x (t + 1) =
      initUnrollTraj Ψ₀ d x t - d (t + 1) (initUnrollTraj Ψ₀ d x t) := by rfl

/-- Telescoping representation `y_T = Ψ₀(x) - ∑_{t = 0}^{T - 1} d_{t + 1}(y_t)` of an
initialization-based trajectory. -/
theorem initUnrollTraj_eq_sub_sum {U V : Type*} [AddCommGroup V]
    (Ψ₀ : U → V) (d : ℕ → V → V) (x : U) (T : ℕ) :
    initUnrollTraj Ψ₀ d x T =
      Ψ₀ x - ∑ t ∈ Finset.range T, d (t + 1) (initUnrollTraj Ψ₀ d x t) := by
  induction T with
  | zero => simp
  | succ t ih =>
    rw [initUnrollTraj_succ]
    nth_rw 1 [ih]
    rw [Finset.sum_range_succ, sub_sub]

/-- Multiplicative chain-rule Fréchet derivative of the initialization-coupled trajectory
`x' ↦ initUnrollTraj Ψ₀ d x' T`: its Fréchet derivative at `x` equals
`(stateTransition (fun t ↦ id - fderiv ℝ (d t) (y_{t - 1})) 0 T).comp (fderiv ℝ Ψ₀ x)`. -/
theorem hasFDerivAt_initUnrollTraj {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ₀ : U → V} {d : ℕ → V → V} {T : ℕ} {x : U}
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hd : ∀ t, 1 ≤ t → t ≤ T → DifferentiableAt ℝ (d t) (initUnrollTraj Ψ₀ d x (t - 1))) :
    HasFDerivAt (fun x' ↦ initUnrollTraj Ψ₀ d x' T)
      ((stateTransition
          (fun t ↦ ContinuousLinearMap.id ℝ V - fderiv ℝ (d t) (initUnrollTraj Ψ₀ d x (t - 1)))
          0 T).comp (fderiv ℝ Ψ₀ x)) x := by
  induction T with
  | zero =>
    simpa only [initUnrollTraj_zero, stateTransition_zero, ContinuousLinearMap.id_comp] using
      hΨ₀.hasFDerivAt
  | succ t ih =>
    have iht := ih (fun s hs1 hst ↦ hd s hs1 (Nat.le_succ_of_le hst))
    have hdt : DifferentiableAt ℝ (d (t + 1)) (initUnrollTraj Ψ₀ d x t) :=
      hd (t + 1) (Nat.succ_pos t) le_rfl
    have hstep : HasFDerivAt
        (fun x' ↦ initUnrollTraj Ψ₀ d x' t - d (t + 1) (initUnrollTraj Ψ₀ d x' t))
        (((ContinuousLinearMap.id ℝ V - fderiv ℝ (d (t + 1)) (initUnrollTraj Ψ₀ d x t)).comp
          (stateTransition
            (fun s ↦ ContinuousLinearMap.id ℝ V - fderiv ℝ (d s) (initUnrollTraj Ψ₀ d x (s - 1)))
            0 t)).comp (fderiv ℝ Ψ₀ x)) x := by
      have hcomp := hdt.hasFDerivAt.comp x iht
      have hsub := iht.sub hcomp
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp,
        ← ContinuousLinearMap.comp_assoc]
      exact hsub
    rw [stateTransition_succ_of_le _ (Nat.zero_le t)]
    exact hstep.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x' ↦ initUnrollTraj_succ Ψ₀ d x' t)

/-- Additive Jacobian expansion of the initialization-coupled trajectory:
`∂y_T(x)/∂x = ∂Ψ₀(x)/∂x - ∑_{t = 0}^{T - 1} (∂d_{t + 1}(y_t)/∂y_t) ∘ (∂y_t(x)/∂x)`. -/
theorem fderiv_initUnrollTraj_eq_sub_sum {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ₀ : U → V} {d : ℕ → V → V} {T : ℕ} {x : U}
    (hΨ₀ : DifferentiableAt ℝ Ψ₀ x)
    (hd : ∀ t, 1 ≤ t → t ≤ T → DifferentiableAt ℝ (d t) (initUnrollTraj Ψ₀ d x (t - 1))) :
    fderiv ℝ (fun x' ↦ initUnrollTraj Ψ₀ d x' T) x =
      fderiv ℝ Ψ₀ x -
        ∑ t ∈ Finset.range T,
          (fderiv ℝ (d (t + 1)) (initUnrollTraj Ψ₀ d x t)).comp
            (fderiv ℝ (fun x' ↦ initUnrollTraj Ψ₀ d x' t) x) := by
  induction T with
  | zero => simp
  | succ t ih =>
    have iht_diff : DifferentiableAt ℝ (fun x' ↦ initUnrollTraj Ψ₀ d x' t) x :=
      (hasFDerivAt_initUnrollTraj hΨ₀
        (fun s hs1 hst ↦ hd s hs1 (Nat.le_succ_of_le hst))).differentiableAt
    have hdt : DifferentiableAt ℝ (d (t + 1)) (initUnrollTraj Ψ₀ d x t) :=
      hd (t + 1) (Nat.succ_pos t) le_rfl
    have hsucc : HasFDerivAt (fun x' ↦ initUnrollTraj Ψ₀ d x' (t + 1))
        (fderiv ℝ (fun x' ↦ initUnrollTraj Ψ₀ d x' t) x -
          (fderiv ℝ (d (t + 1)) (initUnrollTraj Ψ₀ d x t)).comp
            (fderiv ℝ (fun x' ↦ initUnrollTraj Ψ₀ d x' t) x)) x := by
      have hsub := iht_diff.hasFDerivAt.sub (hdt.hasFDerivAt.comp x iht_diff.hasFDerivAt)
      exact hsub.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x' ↦ initUnrollTraj_succ Ψ₀ d x' t)
    rw [hsucc.fderiv, Finset.sum_range_succ]
    nth_rw 1 [ih (fun s hs1 hst ↦ hd s hs1 (Nat.le_succ_of_le hst))]
    rw [sub_sub]

/-- First-order model-agnostic meta-learning (FOMAML) hypergradient approximation
`∂F(x, y_T)/∂x + (∂Ψ₀(x)/∂x)* ∂F(x, y_T)/∂y_T`, omitting second-order inner-step derivatives. -/
noncomputable def fomamlGrad {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : U → V → ℝ) (Ψ₀ : U → V) (yT : V) (x : U) : U :=
  partialGradX F x yT + (fderiv ℝ Ψ₀ x).adjoint (partialGradY F x yT)

lemma fomamlGrad_def {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : U → V → ℝ) (Ψ₀ : U → V) (yT : V) (x : U) :
    fomamlGrad F Ψ₀ yT x =
      partialGradX F x yT + (fderiv ℝ Ψ₀ x).adjoint (partialGradY F x yT) := by rfl

@[simp]
lemma fomamlGrad_apply {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : U → V → ℝ) (Ψ₀ : U → V) (yT : V) (x : U) :
    fomamlGrad F Ψ₀ yT x =
      partialGradX F x yT + (fderiv ℝ Ψ₀ x).adjoint (partialGradY F x yT) := by rfl

private lemma initUnrollTraj_zero_step {U V : Type*} [AddCommGroup V]
    (Ψ₀ : U → V) (x : U) (T : ℕ) :
    initUnrollTraj Ψ₀ 0 x T = Ψ₀ x := by
  rw [initUnrollTraj_eq_sub_sum]
  simp

/-- When all inner descent increments vanish (`d = 0`), `fomamlGrad` recovers the exact
hypergradient `totalHypergrad` of `x' ↦ initUnrollTraj Ψ₀ 0 x' T`. -/
theorem fomamlGrad_eq_totalHypergrad_of_zero {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : U → V → ℝ) (Ψ₀ : U → V) (T : ℕ) (x : U) :
    fomamlGrad F Ψ₀ (initUnrollTraj Ψ₀ 0 x T) x =
      totalHypergrad F (fun x' ↦ initUnrollTraj Ψ₀ 0 x' T) x := by
  have htraj : (fun x' ↦ initUnrollTraj Ψ₀ 0 x' T) = Ψ₀ :=
    funext fun x' ↦ initUnrollTraj_zero_step Ψ₀ x' T
  rw [fomamlGrad_def, totalHypergrad_def, directGradX_def, indirectGrad_def, htraj]

/-- Norm bound on the discrepancy between the first-order approximation `fomamlGrad` and the exact
hypergradient `totalHypergrad` along a trajectory mapping `yT : U → V`. -/
theorem norm_fomamlGrad_sub_totalHypergrad_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (F : U → V → ℝ) (Ψ₀ yT : U → V) (x : U) :
    ‖fomamlGrad F Ψ₀ (yT x) x - totalHypergrad F yT x‖ ≤
      ‖fderiv ℝ Ψ₀ x - fderiv ℝ yT x‖ * ‖partialGradY F x (yT x)‖ := by
  have hsub : fomamlGrad F Ψ₀ (yT x) x - totalHypergrad F yT x =
      (fderiv ℝ Ψ₀ x - fderiv ℝ yT x).adjoint (partialGradY F x (yT x)) := by
    rw [fomamlGrad_def, totalHypergrad_def, directGradX_def, indirectGrad_def,
      add_sub_add_left_eq_sub, map_sub, sub_apply]
  rw [hsub]
  calc
    ‖(fderiv ℝ Ψ₀ x - fderiv ℝ yT x).adjoint (partialGradY F x (yT x))‖
        ≤ ‖(fderiv ℝ Ψ₀ x - fderiv ℝ yT x).adjoint‖ * ‖partialGradY F x (yT x)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖fderiv ℝ Ψ₀ x - fderiv ℝ yT x‖ * ‖partialGradY F x (yT x)‖ := by
      rw [LinearIsometryEquiv.norm_map]

/-- Scaled terminal displacement `α⁻¹ • (x - y_T)` used by difference-based meta-gradient
approximations. -/
noncomputable def reptileDir {U : Type*} [AddCommGroup U] [Module ℝ U]
    (x yT : U) (α : ℝ) : U :=
  α⁻¹ • (x - yT)

lemma reptileDir_def {U : Type*} [AddCommGroup U] [Module ℝ U]
    (x yT : U) (α : ℝ) :
    reptileDir x yT α = α⁻¹ • (x - yT) := by rfl

@[simp]
lemma reptileDir_apply {U : Type*} [AddCommGroup U] [Module ℝ U]
    (x yT : U) (α : ℝ) :
    reptileDir x yT α = α⁻¹ • (x - yT) := by rfl

/-- For a single step `y₁ = x - α • g` with nonzero stepsize `α ≠ 0`, `reptileDir x y₁ α = g`. -/
theorem reptileDir_one_step {U : Type*} [AddCommGroup U] [Module ℝ U]
    (x g : U) {α : ℝ} (hα : α ≠ 0) :
    reptileDir x (x - α • g) α = g := by
  rw [reptileDir_apply, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Over `T` inner steps `y_{t + 1} = y_t - α • g_{t + 1}(y_t)` initialized at `y_0 = x`,
`reptileDir` equals the sum of all `T` inner descent directions when `α ≠ 0`. -/
theorem reptileDir_initUnrollTraj {U : Type*} [AddCommGroup U] [Module ℝ U]
    (g : ℕ → U → U) (x : U) (T : ℕ) {α : ℝ} (hα : α ≠ 0) :
    reptileDir x (initUnrollTraj id (fun t y ↦ α • g t y) x T) α =
      ∑ t ∈ Finset.range T, g (t + 1) (initUnrollTraj id (fun s y ↦ α • g s y) x t) := by
  rw [reptileDir_apply, initUnrollTraj_eq_sub_sum, id_eq, sub_sub_cancel, ← Finset.smul_sum,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Layer-wise preconditioned lower-level trajectory
`y_0 = Ψ₀(x)`, `y_{t + 1} = y_t - P(y_t, ω) (d_{t + 1}(y_t))`. -/
def layerwiseUnrollTraj {U V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ₀ : U → V) (P : V → W → (V →L[ℝ] V)) (ω : W) (d : ℕ → V → V) (x : U) : ℕ → V
  | 0 => Ψ₀ x
  | t + 1 =>
      layerwiseUnrollTraj Ψ₀ P ω d x t -
        P (layerwiseUnrollTraj Ψ₀ P ω d x t) ω
          (d (t + 1) (layerwiseUnrollTraj Ψ₀ P ω d x t))

@[simp]
lemma layerwiseUnrollTraj_zero {U V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ₀ : U → V) (P : V → W → (V →L[ℝ] V)) (ω : W) (d : ℕ → V → V) (x : U) :
    layerwiseUnrollTraj Ψ₀ P ω d x 0 = Ψ₀ x := by rfl

@[simp]
lemma layerwiseUnrollTraj_succ {U V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ₀ : U → V) (P : V → W → (V →L[ℝ] V)) (ω : W) (d : ℕ → V → V) (x : U) (t : ℕ) :
    layerwiseUnrollTraj Ψ₀ P ω d x (t + 1) =
      layerwiseUnrollTraj Ψ₀ P ω d x t -
        P (layerwiseUnrollTraj Ψ₀ P ω d x t) ω
          (d (t + 1) (layerwiseUnrollTraj Ψ₀ P ω d x t)) := by rfl

private lemma layerwiseUnrollTraj_eq_initUnrollTraj {U V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ₀ : U → V) (P : V → W → (V →L[ℝ] V)) (ω : W) (d : ℕ → V → V) (x : U) (T : ℕ) :
    layerwiseUnrollTraj Ψ₀ P ω d x T =
      initUnrollTraj Ψ₀ (fun t y ↦ P y ω (d t y)) x T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [ih]

/-- Telescoping representation `y_T = Ψ₀(x) - ∑_{t = 0}^{T - 1} P(y_t, ω) d_{t + 1}(y_t)` of a
layer-wise preconditioned trajectory. -/
theorem layerwiseUnrollTraj_eq_sub_sum {U V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ψ₀ : U → V) (P : V → W → (V →L[ℝ] V)) (ω : W) (d : ℕ → V → V) (x : U) (T : ℕ) :
    layerwiseUnrollTraj Ψ₀ P ω d x T =
      Ψ₀ x - ∑ t ∈ Finset.range T,
        P (layerwiseUnrollTraj Ψ₀ P ω d x t) ω
          (d (t + 1) (layerwiseUnrollTraj Ψ₀ P ω d x t)) := by
  simp_rw [layerwiseUnrollTraj_eq_initUnrollTraj]
  exact initUnrollTraj_eq_sub_sum Ψ₀ (fun t y ↦ P y ω (d t y)) x T

/-- Proxy upper-level objective `F(x, Ψ_θ(x))` induced by substituting a parametric best-response
surrogate `Ψ_θ : U → V` into the upper-level objective. -/
def proxyULObj {U V : Type*} (F : U → V → ℝ) (Ψθ : U → V) (x : U) : ℝ :=
  brValueFn F Ψθ x

lemma proxyULObj_def {U V : Type*} (F : U → V → ℝ) (Ψθ : U → V) (x : U) :
    proxyULObj F Ψθ x = brValueFn F Ψθ x := by rfl

@[simp]
lemma proxyULObj_apply {U V : Type*} (F : U → V → ℝ) (Ψθ : U → V) (x : U) :
    proxyULObj F Ψθ x = F x (Ψθ x) := by
  rw [proxyULObj_def, brValueFn_apply]

/-- When `y ↦ F(x, y)` is `L_Fy`-Lipschitz, the objective gap between `proxyULObj F Ψθ x` and the
exact best-response value `brValueFn F yStar x` is bounded by `L_Fy * ‖Ψθ x - yStar x‖`. -/
theorem abs_proxyULObj_sub_brValueFn_le {U V : Type*} [SeminormedAddCommGroup V]
    {F : U → V → ℝ} (Ψθ yStar : U → V) {x : U} {L_Fy : ℝ≥0}
    (hF : LipschitzWith L_Fy (F x)) :
    |proxyULObj F Ψθ x - brValueFn F yStar x| ≤ (L_Fy : ℝ) * ‖Ψθ x - yStar x‖ := by
  rw [proxyULObj_apply, brValueFn_apply, ← Real.dist_eq, ← dist_eq_norm]
  exact hF.dist_le_mul (Ψθ x) (yStar x)

/-- Hilbert gradient of `proxyULObj F Ψθ` at `x` when `F` is jointly differentiable at `(x, Ψθ x)`
and the proxy map `Ψθ` is differentiable at `x`. -/
theorem hasGradientAt_proxyULObj {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {F : U → V → ℝ} {Ψθ : U → V} {x : U}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (x, Ψθ x))
    (hΨθ : DifferentiableAt ℝ Ψθ x) :
    HasGradientAt (proxyULObj F Ψθ) (totalHypergrad F Ψθ x) x := by
  rw [show proxyULObj F Ψθ = brValueFn F Ψθ from funext (proxyULObj_def F Ψθ)]
  exact hasGradientAt_brValueFn hF hΨθ

end InitAndProxyEGBR

end Papers.arxiv_2101_11517
