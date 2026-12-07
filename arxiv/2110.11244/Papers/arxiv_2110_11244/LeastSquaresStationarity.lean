module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elizabeth Foster, Amritanshu Pandey, Larry
   Pileggi, "Three-Phase Infeasibility Analysis for Distribution Grid Studies",
   arXiv:2110.11244, https://arxiv.org/abs/2110.11244, DOI:
   https://doi.org/10.1016/j.epsr.2022.108486. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2110_11244.ECFDifferentiability

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Three-Phase Infeasibility Analysis: Least-Squares Network and Lagrangian Stationarity

Adjoint network-variable stationarity equations and Fréchet derivative characterizations of the
least-squares Three-Phase Infeasibility Analysis (TPIA) Lagrangian (`leastSquaresLagrangian`) for
both variable-`Q` and PQ-bus networks.

## Main declarations

- `Papers.arxiv_2110_11244.IsNetworkStationary`,
  `Papers.arxiv_2110_11244.isNetworkStationary_iff_matrix`
- `Papers.arxiv_2110_11244.IsPQNetworkStationary`,
  `Papers.arxiv_2110_11244.isPQNetworkStationary_iff_matrix`
- `Papers.arxiv_2110_11244.fderiv_leastSquaresLagrangian_eq_zero_iff`,
  `Papers.arxiv_2110_11244.fderiv_leastSquaresLagrangian_pq_eq_zero_iff`

## Source correspondence

Anchored to `arXiv:2110.11244` (`arXiv:2110.11244`, `v1`):

- `Methodology.tex` (lines 33, 58): first-order stationarity conditions of the least-squares TPIA
  Lagrangian.

## Formalization Notes

None.
-/

public section

open Filter Set Optimization
open scoped Topology BigOperators Matrix

namespace Papers.arxiv_2110_11244

/-! ### 3. Network Stationarity Equations and Least-Squares Stationarity -/

section Stationarity
variable {ι : Type*} [Fintype ι]

/-- Network-variable KKT stationarity equations `(8c)`–`(8e)` for `(vR, vI, q)` with dual
variables `(lamR, lamI)`. -/
@[expose] def IsNetworkStationary (net : ACNetwork ι) (vR vI q lamR lamI : ι → ℝ) : Prop :=
  nonlinearCurrentRealDerivQ vR vI * lamR + nonlinearCurrentImagDerivQ vR vI * lamI = 0 ∧
  net.conductance.transpose *ᵥ lamR + nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
    net.susceptance.transpose *ᵥ lamI +
    nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI = 0 ∧
  -(net.susceptance.transpose *ᵥ lamR) +
    nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
    net.conductance.transpose *ᵥ lamI +
    nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI = 0

/-- Definitional unfolding of `IsNetworkStationary`. -/
theorem isNetworkStationary_def (net : ACNetwork ι) (vR vI q lamR lamI : ι → ℝ) :
    IsNetworkStationary net vR vI q lamR lamI =
      (nonlinearCurrentRealDerivQ vR vI * lamR + nonlinearCurrentImagDerivQ vR vI * lamI = 0 ∧
       net.conductance.transpose *ᵥ lamR +
         nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
         net.susceptance.transpose *ᵥ lamI +
         nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI = 0 ∧
       -(net.susceptance.transpose *ᵥ lamR) +
         nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
         net.conductance.transpose *ᵥ lamI +
         nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI = 0) := rfl

@[grind =] theorem isNetworkStationary_iff (net : ACNetwork ι)
    (vR vI q lamR lamI : ι → ℝ) :
    IsNetworkStationary net vR vI q lamR lamI ↔
      nonlinearCurrentRealDerivQ vR vI * lamR + nonlinearCurrentImagDerivQ vR vI * lamI = 0 ∧
      net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI = 0 ∧
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI = 0 := Iff.rfl

/-- Matrix-Jacobian form of `IsNetworkStationary` matching the paper's `(Gᵀ + ∂I/∂V) λ` notation. -/
theorem isNetworkStationary_iff_matrix [DecidableEq ι] (net : ACNetwork ι)
    (vR vI q lamR lamI : ι → ℝ) :
    IsNetworkStationary net vR vI q lamR lamI ↔
      nonlinearCurrentRealJacQ vR vI *ᵥ lamR + nonlinearCurrentImagJacQ vR vI *ᵥ lamI = 0 ∧
      (net.conductance.transpose + nonlinearCurrentRealJacVR net.activePower vR vI q) *ᵥ lamR +
        (net.susceptance.transpose + nonlinearCurrentImagJacVR net.activePower vR vI q) *ᵥ lamI =
          0 ∧
      (-net.susceptance.transpose + nonlinearCurrentRealJacVI net.activePower vR vI q) *ᵥ lamR +
        (net.conductance.transpose + nonlinearCurrentImagJacVI net.activePower vR vI q) *ᵥ lamI =
          0 := by
  simp only [isNetworkStationary_iff net, Matrix.add_mulVec, Matrix.neg_mulVec,
    nonlinearCurrentRealJacQ_mulVec, nonlinearCurrentImagJacQ_mulVec,
    nonlinearCurrentRealJacVR_mulVec, nonlinearCurrentImagJacVR_mulVec,
    nonlinearCurrentRealJacVI_mulVec, nonlinearCurrentImagJacVI_mulVec, add_assoc]

/-- PQ-bus network stationarity equations `(8d)`–`(8e)` at fixed `q = net.reactivePower`. -/
@[expose] def IsPQNetworkStationary (net : ACNetwork ι) (vR vI lamR lamI : ι → ℝ) : Prop :=
  net.conductance.transpose *ᵥ lamR +
    nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
    net.susceptance.transpose *ᵥ lamI +
    nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI = 0 ∧
  -(net.susceptance.transpose *ᵥ lamR) +
    nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
    net.conductance.transpose *ᵥ lamI +
    nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI = 0

/-- Definitional unfolding of `IsPQNetworkStationary`. -/
theorem isPQNetworkStationary_def (net : ACNetwork ι) (vR vI lamR lamI : ι → ℝ) :
    IsPQNetworkStationary net vR vI lamR lamI =
      (net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI = 0 ∧
       -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI = 0) := rfl

@[grind =] theorem isPQNetworkStationary_iff (net : ACNetwork ι)
    (vR vI lamR lamI : ι → ℝ) :
    IsPQNetworkStationary net vR vI lamR lamI ↔
      net.conductance.transpose *ᵥ lamR +
        nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
        net.susceptance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI = 0 ∧
      -(net.susceptance.transpose *ᵥ lamR) +
        nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
        net.conductance.transpose *ᵥ lamI +
        nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI = 0 :=
  Iff.rfl

/-- Matrix-Jacobian form of `IsPQNetworkStationary`. -/
theorem isPQNetworkStationary_iff_matrix [DecidableEq ι] (net : ACNetwork ι)
    (vR vI lamR lamI : ι → ℝ) :
    IsPQNetworkStationary net vR vI lamR lamI ↔
      (net.conductance.transpose +
          nonlinearCurrentRealJacVR net.activePower vR vI net.reactivePower) *ᵥ lamR +
        (net.susceptance.transpose +
          nonlinearCurrentImagJacVR net.activePower vR vI net.reactivePower) *ᵥ lamI = 0 ∧
      (-net.susceptance.transpose +
          nonlinearCurrentRealJacVI net.activePower vR vI net.reactivePower) *ᵥ lamR +
        (net.conductance.transpose +
          nonlinearCurrentImagJacVI net.activePower vR vI net.reactivePower) *ᵥ lamI = 0 := by
  simp only [isPQNetworkStationary_iff net, Matrix.add_mulVec, Matrix.neg_mulVec,
    nonlinearCurrentRealJacVR_mulVec, nonlinearCurrentImagJacVR_mulVec,
    nonlinearCurrentRealJacVI_mulVec, nonlinearCurrentImagJacVI_mulVec, add_assoc]

/-- `IsNetworkStationary` at `q = net.reactivePower` implies `IsPQNetworkStationary`. -/
theorem IsNetworkStationary.to_isPQNetworkStationary {net : ACNetwork ι}
    {vR vI lamR lamI : ι → ℝ} (h : IsNetworkStationary net vR vI net.reactivePower lamR lamI) :
    IsPQNetworkStationary net vR vI lamR lamI := ⟨h.2.1, h.2.2⟩

/-- `C^n` regularity of `(ifR, ifI) ↦ leastSquaresObj ifR ifI`. -/
theorem contDiffAt_leastSquaresObj {n : WithTop ℕ∞} (ifR ifI : ι → ℝ) :
    ContDiffAt ℝ n (fun x : (ι → ℝ) × (ι → ℝ) ↦ leastSquaresObj x.1 x.2) (ifR, ifI) := by
  rw [show (fun x : (ι → ℝ) × (ι → ℝ) ↦ leastSquaresObj x.1 x.2) =
      fun x ↦ (1 / 2 : ℝ) * (∑ i, (x.1 i) ^ 2) + (1 / 2 : ℝ) * (∑ i, (x.2 i) ^ 2) from
    funext fun x ↦ leastSquaresObj_def x.1 x.2]
  exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ (((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffAt).pow 2)).add
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).contDiff.contDiffAt).pow 2))

/-- Explicit Fréchet derivative of `(ifR, ifI) ↦ leastSquaresObj ifR ifI`. -/
theorem hasFDerivAt_leastSquaresObj (ifR ifI : ι → ℝ) :
    HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ leastSquaresObj x.1 x.2)
      ((∑ i : ι, ifR i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)).coprod
        (∑ i : ι, ifI i • (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ)))
      (ifR, ifI) := by
  rw [show (fun x : (ι → ℝ) × (ι → ℝ) ↦ leastSquaresObj x.1 x.2) =
      fun x ↦ (1 / 2 : ℝ) * (∑ i, (x.1 i) ^ 2) + (1 / 2 : ℝ) * (∑ i, (x.2 i) ^ 2) from
    funext fun x ↦ leastSquaresObj_def x.1 x.2]
  have h1 : HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, (x.1 i) ^ 2)
      (∑ i : ι, (2 * ifR i) • ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)))) (ifR, ifI) :=
    HasFDerivAt.fun_sum fun i _ ↦ (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  have h2 : HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ ∑ i, (x.2 i) ^ 2)
      (∑ i : ι, (2 * ifI i) • ((ContinuousLinearMap.proj i).comp
        (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)))) (ifR, ifI) :=
    HasFDerivAt.fun_sum fun i _ ↦ (((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))).hasFDerivAt.pow 2).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ ↦ by simp)
  refine ((h1.const_mul (1 / 2 : ℝ)).add (h2.const_mul (1 / 2 : ℝ))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨difR, difI⟩ ↦ ?_
  simp only [add_apply, smul_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coprod_apply, smul_eq_mul, Finset.mul_sum]
  exact congr_arg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ by ring)

private def primalToSlack (ι : Type*) : TPIAPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) _).prod
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))
private def primalToNet (ι : Type*) : TPIAPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)
private def pqPrimalToSlack (ι : Type*) : TPIAPQPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.fst ℝ (ι → ℝ) _).prod
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))
private def pqPrimalToNet (ι : Type*) : TPIAPQPrimal ι →L[ℝ] (ι → ℝ) × (ι → ℝ) :=
  (ContinuousLinearMap.snd ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _)
private def primalIfR (i : ι) : TPIAPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)
private def primalIfI (i : ι) : TPIAPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))
private def pqPrimalIfR (i : ι) : TPIAPQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) _)
private def pqPrimalIfI (i : ι) : TPIAPQPrimal ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (ι → ℝ) _).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) _))

/-- `C^n` regularity of `(leastSquaresNLP net).obj`. -/
theorem contDiffAt_leastSquaresNLP_obj {n : WithTop ℕ∞} (net : ACNetwork ι) (x : TPIAPrimal ι) :
    ContDiffAt ℝ n (leastSquaresNLP net).obj x := by
  rw [show (leastSquaresNLP net).obj = fun y : TPIAPrimal ι ↦
      leastSquaresObj (primalToSlack ι y).1 (primalToSlack ι y).2 from
    funext fun y ↦ leastSquaresNLP_obj net y]
  exact (contDiffAt_leastSquaresObj x.1 x.2.1).comp x (primalToSlack ι).contDiff.contDiffAt

/-- `C^n` regularity of `(leastSquaresNLP net).eqCon c` under `IsNonvanishingVoltage`. -/
theorem contDiffAt_leastSquaresNLP_eqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (c : ι ⊕ ι) :
    ContDiffAt ℝ n ((leastSquaresNLP net).eqCon c) (ifR, ifI, vR, vI, q) := by
  cases c with
  | inl i =>
    rw [show (leastSquaresNLP net).eqCon (.inl i) = fun y : TPIAPrimal ι ↦
        kclResidualReal net (primalToNet ι y).1 (primalToNet ι y).2.1 (primalToNet ι y).2.2 i -
          primalIfR i y from funext fun y ↦ leastSquaresNLP_eqCon_inl net y i]
    exact ((contDiffAt_kclResidualReal net hV i).comp (ifR, ifI, vR, vI, q)
      (primalToNet ι).contDiff.contDiffAt).sub (primalIfR i).contDiff.contDiffAt
  | inr i =>
    rw [show (leastSquaresNLP net).eqCon (.inr i) = fun y : TPIAPrimal ι ↦
        kclResidualImag net (primalToNet ι y).1 (primalToNet ι y).2.1 (primalToNet ι y).2.2 i -
          primalIfI i y from funext fun y ↦ leastSquaresNLP_eqCon_inr net y i]
    exact ((contDiffAt_kclResidualImag net hV i).comp (ifR, ifI, vR, vI, q)
      (primalToNet ι).contDiff.contDiffAt).sub (primalIfI i).contDiff.contDiffAt

/-- `C^n` regularity of `(leastSquaresPQNLP net).obj`. -/
theorem contDiffAt_leastSquaresPQNLP_obj {n : WithTop ℕ∞} (net : ACNetwork ι)
    (x : TPIAPQPrimal ι) :
    ContDiffAt ℝ n (leastSquaresPQNLP net).obj x := by
  rw [show (leastSquaresPQNLP net).obj = fun y : TPIAPQPrimal ι ↦
      leastSquaresObj (pqPrimalToSlack ι y).1 (pqPrimalToSlack ι y).2 from
    funext fun y ↦ leastSquaresPQNLP_obj net y]
  exact (contDiffAt_leastSquaresObj x.1 x.2.1).comp x (pqPrimalToSlack ι).contDiff.contDiffAt

/-- `C^n` regularity of `(leastSquaresPQNLP net).eqCon c` under `IsNonvanishingVoltage`. -/
theorem contDiffAt_leastSquaresPQNLP_eqCon {n : WithTop ℕ∞} (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (c : ι ⊕ ι) :
    ContDiffAt ℝ n ((leastSquaresPQNLP net).eqCon c) (ifR, ifI, vR, vI) := by
  cases c with
  | inl i =>
    rw [show (leastSquaresPQNLP net).eqCon (.inl i) = fun y : TPIAPQPrimal ι ↦
        kclResidualReal net (pqPrimalToNet ι y).1 (pqPrimalToNet ι y).2 net.reactivePower i -
          pqPrimalIfR i y from funext fun y ↦ leastSquaresPQNLP_eqCon_inl net y i]
    exact ((contDiffAt_kclResidualReal_fixedQ net net.reactivePower hV i).comp
      (ifR, ifI, vR, vI) (pqPrimalToNet ι).contDiff.contDiffAt).sub
        (pqPrimalIfR i).contDiff.contDiffAt
  | inr i =>
    rw [show (leastSquaresPQNLP net).eqCon (.inr i) = fun y : TPIAPQPrimal ι ↦
        kclResidualImag net (pqPrimalToNet ι y).1 (pqPrimalToNet ι y).2 net.reactivePower i -
          pqPrimalIfI i y from funext fun y ↦ leastSquaresPQNLP_eqCon_inr net y i]
    exact ((contDiffAt_kclResidualImag_fixedQ net net.reactivePower hV i).comp
      (ifR, ifI, vR, vI) (pqPrimalToNet ι).contDiff.contDiffAt).sub
        (pqPrimalIfI i).contDiff.contDiffAt

private lemma fderiv_obj_comp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : E →L[ℝ] (ι → ℝ) × (ι → ℝ)) (x d : E) :
    fderiv ℝ (fun y ↦ leastSquaresObj (π y).1 (π y).2) x d =
      (∑ i, (π x).1 i * (π d).1 i) + (∑ i, (π x).2 i * (π d).2 i) := by
  have h := (hasFDerivAt_leastSquaresObj (π x).1 (π x).2).comp x π.hasFDerivAt
  change fderiv ℝ ((fun z : (ι → ℝ) × (ι → ℝ) ↦ leastSquaresObj z.1 z.2) ∘ π) x d = _
  rw [h.fderiv]; simp

private lemma fderiv_kclSub_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : F → ℝ} {g' : StrongDual ℝ F}
    (π : E →L[ℝ] F) (ℓ : StrongDual ℝ E) (x : E) (hg : HasFDerivAt g g' (π x)) (d : E) :
    fderiv ℝ (fun y ↦ g (π y) - ℓ y) x d = fderiv ℝ g (π x) (π d) - ℓ d := by
  have h1 : HasFDerivAt (fun y ↦ g (π y)) ((fderiv ℝ g (π x)).comp π) x :=
    (hg.comp x π.hasFDerivAt).congr_fderiv (by rw [hg.fderiv])
  rw [(h1.fun_sub ℓ.hasFDerivAt).fderiv]; rfl

/-- Directional Fréchet derivative of `(leastSquaresNLP net).eqCon (.inl i)`. -/
theorem fderiv_leastSquaresNLP_eqCon_inl_apply (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) (d : TPIAPrimal ι) :
    fderiv ℝ ((leastSquaresNLP net).eqCon (.inl i)) (ifR, ifI, vR, vI, q) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (d.2.2.1, d.2.2.2.1, d.2.2.2.2) - d.1 i := by
  rw [show (leastSquaresNLP net).eqCon (.inl i) = fun y : TPIAPrimal ι ↦
      kclResidualReal net (primalToNet ι y).1 (primalToNet ι y).2.1 (primalToNet ι y).2.2 i -
        primalIfR i y from funext fun y ↦ leastSquaresNLP_eqCon_inl net y i]
  exact fderiv_kclSub_apply (primalToNet ι) (primalIfR i) (ifR, ifI, vR, vI, q)
    (hasFDerivAt_kclResidualReal net hV i) d

/-- Directional Fréchet derivative of `(leastSquaresNLP net).eqCon (.inr i)`. -/
theorem fderiv_leastSquaresNLP_eqCon_inr_apply (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) (d : TPIAPrimal ι) :
    fderiv ℝ ((leastSquaresNLP net).eqCon (.inr i)) (ifR, ifI, vR, vI, q) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2.1 z.2.2 i)
        (vR, vI, q) (d.2.2.1, d.2.2.2.1, d.2.2.2.2) - d.2.1 i := by
  rw [show (leastSquaresNLP net).eqCon (.inr i) = fun y : TPIAPrimal ι ↦
      kclResidualImag net (primalToNet ι y).1 (primalToNet ι y).2.1 (primalToNet ι y).2.2 i -
        primalIfI i y from funext fun y ↦ leastSquaresNLP_eqCon_inr net y i]
  exact fderiv_kclSub_apply (primalToNet ι) (primalIfI i) (ifR, ifI, vR, vI, q)
    (hasFDerivAt_kclResidualImag net hV i) d

/-- Directional Fréchet derivative of `(leastSquaresPQNLP net).eqCon (.inl i)`. -/
theorem fderiv_leastSquaresPQNLP_eqCon_inl_apply (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) (d : TPIAPQPrimal ι) :
    fderiv ℝ ((leastSquaresPQNLP net).eqCon (.inl i)) (ifR, ifI, vR, vI) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualReal net z.1 z.2 net.reactivePower i)
        (vR, vI) (d.2.2.1, d.2.2.2) - d.1 i := by
  rw [show (leastSquaresPQNLP net).eqCon (.inl i) = fun y : TPIAPQPrimal ι ↦
      kclResidualReal net (pqPrimalToNet ι y).1 (pqPrimalToNet ι y).2 net.reactivePower i -
        pqPrimalIfR i y from funext fun y ↦ leastSquaresPQNLP_eqCon_inl net y i]
  exact fderiv_kclSub_apply (pqPrimalToNet ι) (pqPrimalIfR i) (ifR, ifI, vR, vI)
    (hasFDerivAt_kclResidualReal_fixedQ net net.reactivePower hV i) d

/-- Directional Fréchet derivative of `(leastSquaresPQNLP net).eqCon (.inr i)`. -/
theorem fderiv_leastSquaresPQNLP_eqCon_inr_apply (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (i : ι) (d : TPIAPQPrimal ι) :
    fderiv ℝ ((leastSquaresPQNLP net).eqCon (.inr i)) (ifR, ifI, vR, vI) d =
      fderiv ℝ (fun z : (ι → ℝ) × (ι → ℝ) ↦ kclResidualImag net z.1 z.2 net.reactivePower i)
        (vR, vI) (d.2.2.1, d.2.2.2) - d.2.1 i := by
  rw [show (leastSquaresPQNLP net).eqCon (.inr i) = fun y : TPIAPQPrimal ι ↦
      kclResidualImag net (pqPrimalToNet ι y).1 (pqPrimalToNet ι y).2 net.reactivePower i -
        pqPrimalIfI i y from funext fun y ↦ leastSquaresPQNLP_eqCon_inr net y i]
  exact fderiv_kclSub_apply (pqPrimalToNet ι) (pqPrimalIfI i) (ifR, ifI, vR, vI)
    (hasFDerivAt_kclResidualImag_fixedQ net net.reactivePower hV i) d

private lemma dotProduct_transpose_rearrange (G B : Matrix ι ι ℝ) (lamR lamI dvR dvI : ι → ℝ) :
    (∑ i, lamR i * (G *ᵥ dvR) i) - (∑ i, lamR i * (B *ᵥ dvI) i) +
        ((∑ i, lamI i * (B *ᵥ dvR) i) + (∑ i, lamI i * (G *ᵥ dvI) i)) =
      (∑ k, (G.transpose *ᵥ lamR) k * dvR k) + (∑ k, (B.transpose *ᵥ lamI) k * dvR k) +
        (-(∑ k, (B.transpose *ᵥ lamR) k * dvI k) + (∑ k, (G.transpose *ᵥ lamI) k * dvI k)) := by
  have hmul (M : Matrix ι ι ℝ) (lam v : ι → ℝ) :
      (∑ i, lam i * (M *ᵥ v) i) = ∑ k, (M.transpose *ᵥ lam) k * v k := by
    change lam ⬝ᵥ (M *ᵥ v) = (M.transpose *ᵥ lam) ⬝ᵥ v
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [hmul G lamR dvR, hmul B lamR dvI, hmul B lamI dvR, hmul G lamI dvI]; ring

private lemma sum_mul_assoc_swap (a b c : ι → ℝ) :
    (∑ i, a i * (b i * c i)) = ∑ i, b i * a i * c i :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma fderiv_leastSquaresLagrangian_eval (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI : ι → ℝ) (difR difI dvR dvI dq : ι → ℝ) :
    fderiv ℝ (fun x : TPIAPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lamR lamI)
      (ifR, ifI, vR, vI, q) (difR, difI, dvR, dvI, dq) =
      (ifR - lamR) ⬝ᵥ difR + (ifI - lamI) ⬝ᵥ difI +
        (net.conductance.transpose *ᵥ lamR +
          nonlinearCurrentRealDerivVR net.activePower vR vI q * lamR +
          net.susceptance.transpose *ᵥ lamI +
          nonlinearCurrentImagDerivVR net.activePower vR vI q * lamI) ⬝ᵥ dvR +
        (-(net.susceptance.transpose *ᵥ lamR) +
          nonlinearCurrentRealDerivVI net.activePower vR vI q * lamR +
          net.conductance.transpose *ᵥ lamI +
          nonlinearCurrentImagDerivVI net.activePower vR vI q * lamI) ⬝ᵥ dvI +
        (nonlinearCurrentRealDerivQ vR vI * lamR +
          nonlinearCurrentImagDerivQ vR vI * lamI) ⬝ᵥ dq := by
  have heq : (fun x : TPIAPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lamR lamI) =
      fun x ↦ (leastSquaresNLP net).lagrangian x (Sum.elim (-lamR) (-lamI)) Empty.elim :=
    funext fun ⟨a, b, c, d, e⟩ ↦ (leastSquaresNLP_lagrangian_eq net a b c d e lamR lamI).symm
  rw [heq, (leastSquaresNLP net).fderiv_lagrangian (Sum.elim (-lamR) (-lamI)) Empty.elim
    ((contDiffAt_leastSquaresNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_leastSquaresNLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ Empty.elim j)]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_empty, sub_zero, smul_eq_mul,
    fderiv_leastSquaresNLP_eqCon_inl_apply net hV, fderiv_leastSquaresNLP_eqCon_inr_apply net hV,
    fderiv_kclResidualReal_apply net hV, fderiv_kclResidualImag_apply net hV]
  rw [show (leastSquaresNLP net).obj = fun y ↦
      leastSquaresObj (primalToSlack ι y).1 (primalToSlack ι y).2 from
    funext fun y ↦ leastSquaresNLP_obj net y, fderiv_obj_comp_apply]
  have hT := dotProduct_transpose_rearrange net.conductance net.susceptance lamR lamI dvR dvI
  simp only [primalToSlack, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', dotProduct, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, Pi.mul_apply, sub_mul, add_mul, neg_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [sum_mul_assoc_swap]; linarith [hT]

/-- Exact characterization of least-squares Lagrangian stationarity `(8a)`–`(8e)`. -/
theorem fderiv_leastSquaresLagrangian_eq_zero_iff (net : ACNetwork ι)
    {ifR ifI vR vI q : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (lamR lamI : ι → ℝ) :
    fderiv ℝ (fun x : TPIAPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lamR lamI)
      (ifR, ifI, vR, vI, q) = 0 ↔
      ifR - lamR = 0 ∧ ifI - lamI = 0 ∧ IsNetworkStationary net vR vI q lamR lamI := by
  classical
  constructor
  · intro h
    have heval : ∀ difR difI dvR dvI dq : ι → ℝ,
        fderiv ℝ (fun x : TPIAPrimal ι ↦
          leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 lamR lamI)
          (ifR, ifI, vR, vI, q) (difR, difI, dvR, dvI, dq) = 0 := fun _ _ _ _ _ ↦ by
      rw [h]; rfl
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_,
      funext fun k ↦ ?_⟩
    · have hk := heval (Pi.single k 1) 0 0 0 0
      rw [fderiv_leastSquaresLagrangian_eval net hV] at hk; simpa [dotProduct_single_one] using hk
    · have hk := heval 0 (Pi.single k 1) 0 0 0
      rw [fderiv_leastSquaresLagrangian_eval net hV] at hk; simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 0 (Pi.single k 1)
      rw [fderiv_leastSquaresLagrangian_eval net hV] at hk; simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 (Pi.single k 1) 0 0
      rw [fderiv_leastSquaresLagrangian_eval net hV] at hk; simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 (Pi.single k 1) 0
      rw [fderiv_leastSquaresLagrangian_eval net hV] at hk; simpa [dotProduct_single_one] using hk
  · rintro ⟨hR, hI, hQ, hVR, hVI⟩
    refine ContinuousLinearMap.ext fun ⟨difR, difI, dvR, dvI, dq⟩ ↦ ?_
    rw [fderiv_leastSquaresLagrangian_eval net hV, hR, hI, hQ, hVR, hVI]; simp

private lemma fderiv_leastSquaresLagrangian_pq_eval (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI)
    (lamR lamI : ι → ℝ) (difR difI dvR dvI : ι → ℝ) :
    fderiv ℝ (fun x : TPIAPQPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2 net.reactivePower lamR lamI)
      (ifR, ifI, vR, vI) (difR, difI, dvR, dvI) =
      (ifR - lamR) ⬝ᵥ difR + (ifI - lamI) ⬝ᵥ difI +
        (net.conductance.transpose *ᵥ lamR +
          nonlinearCurrentRealDerivVR net.activePower vR vI net.reactivePower * lamR +
          net.susceptance.transpose *ᵥ lamI +
          nonlinearCurrentImagDerivVR net.activePower vR vI net.reactivePower * lamI) ⬝ᵥ dvR +
        (-(net.susceptance.transpose *ᵥ lamR) +
          nonlinearCurrentRealDerivVI net.activePower vR vI net.reactivePower * lamR +
          net.conductance.transpose *ᵥ lamI +
          nonlinearCurrentImagDerivVI net.activePower vR vI net.reactivePower * lamI) ⬝ᵥ dvI := by
  have heq : (fun x : TPIAPQPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2 net.reactivePower lamR lamI) =
      fun x ↦ (leastSquaresPQNLP net).lagrangian x (Sum.elim (-lamR) (-lamI)) Empty.elim :=
    funext fun ⟨a, b, c, d⟩ ↦ (leastSquaresPQNLP_lagrangian_eq net a b c d lamR lamI).symm
  rw [heq, (leastSquaresPQNLP net).fderiv_lagrangian (Sum.elim (-lamR) (-lamI)) Empty.elim
    ((contDiffAt_leastSquaresPQNLP_obj net _).differentiableAt one_ne_zero)
    (fun c ↦ (contDiffAt_leastSquaresPQNLP_eqCon net hV c).differentiableAt one_ne_zero)
    (fun j ↦ Empty.elim j)]
  simp only [sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_empty, sub_zero, smul_eq_mul,
    fderiv_leastSquaresPQNLP_eqCon_inl_apply net hV,
    fderiv_leastSquaresPQNLP_eqCon_inr_apply net hV,
    fderiv_kclResidualReal_fixedQ_apply net net.reactivePower hV,
    fderiv_kclResidualImag_fixedQ_apply net net.reactivePower hV]
  rw [show (leastSquaresPQNLP net).obj = fun y ↦
      leastSquaresObj (pqPrimalToSlack ι y).1 (pqPrimalToSlack ι y).2 from
    funext fun y ↦ leastSquaresPQNLP_obj net y, fderiv_obj_comp_apply]
  have hT := dotProduct_transpose_rearrange net.conductance net.susceptance lamR lamI dvR dvI
  simp only [pqPrimalToSlack, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', dotProduct, Pi.sub_apply,
    Pi.add_apply, Pi.neg_apply, Pi.mul_apply, sub_mul, add_mul, neg_mul, mul_add, mul_sub,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp_rw [sum_mul_assoc_swap]; linarith [hT]

/-- Exact characterization of PQ-bus least-squares Lagrangian stationarity. -/
theorem fderiv_leastSquaresLagrangian_pq_eq_zero_iff (net : ACNetwork ι)
    {ifR ifI vR vI : ι → ℝ} (hV : IsNonvanishingVoltage vR vI) (lamR lamI : ι → ℝ) :
    fderiv ℝ (fun x : TPIAPQPrimal ι ↦
      leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2 net.reactivePower lamR lamI)
      (ifR, ifI, vR, vI) = 0 ↔
      ifR - lamR = 0 ∧ ifI - lamI = 0 ∧ IsPQNetworkStationary net vR vI lamR lamI := by
  classical
  constructor
  · intro h
    have heval : ∀ difR difI dvR dvI : ι → ℝ,
        fderiv ℝ (fun x : TPIAPQPrimal ι ↦
          leastSquaresLagrangian net x.1 x.2.1 x.2.2.1 x.2.2.2 net.reactivePower lamR lamI)
          (ifR, ifI, vR, vI) (difR, difI, dvR, dvI) = 0 := fun _ _ _ _ ↦ by
      rw [h]; rfl
    refine ⟨funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_, funext fun k ↦ ?_⟩
    · have hk := heval (Pi.single k 1) 0 0 0
      rw [fderiv_leastSquaresLagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 (Pi.single k 1) 0 0
      rw [fderiv_leastSquaresLagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 (Pi.single k 1) 0
      rw [fderiv_leastSquaresLagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
    · have hk := heval 0 0 0 (Pi.single k 1)
      rw [fderiv_leastSquaresLagrangian_pq_eval net hV] at hk
      simpa [dotProduct_single_one] using hk
  · rintro ⟨hR, hI, hVR, hVI⟩
    refine ContinuousLinearMap.ext fun ⟨difR, difI, dvR, dvI⟩ ↦ ?_
    rw [fderiv_leastSquaresLagrangian_pq_eval net hV, hR, hI, hVR, hVI]; simp

end Stationarity

end Papers.arxiv_2110_11244
