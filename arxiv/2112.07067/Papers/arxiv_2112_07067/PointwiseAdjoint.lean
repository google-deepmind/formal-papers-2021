module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Kevin Collins, Prachi
   Gupta, Christine M. Isborn, "Dynamic Learning of Correlation Potentials for a Time-Dependent
   Kohn-Sham System", arXiv:2112.07067 (v2), https://arxiv.org/abs/2112.07067. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2112_07067.Defs

/-!
# Pointwise Correlation-Potential Adjoint Method for Discretized TDKS

Formalization of the first discrete-time adjoint method in Bhat–Collins–Gupta–Isborn
(`arXiv:2112.07067v2`, Section 2 `\label{eqn:lag}`–`\label{eqn:nablavc}` and Appendix A.3
`\label{sect:adjderiv}`) for learning pointwise correlation potential values `v^C(x_j, t_k)`.

## Main declarations

- `discreteDensityLoss`: squared electron-density discrepancy objective `J_pt(Φ^R, Φ^I)`.
- `pointwiseLagrangian`: real-variable augmented Lagrangian `L_pt(Φ^R, Φ^I, Λ^R, Λ^I, v^C)`.
- `pointwiseLossGradR` / `pointwiseLossGradI`: state gradients of `discreteDensityLoss`.
- `pointwiseAdjointRecursion`: backward-in-time adjoint system (`eqn:adjsys` /
  `eqn:adjsysappendix`) using `ContinuousLinearMap.adjoint` on `EuclideanSpace ℝ (Fin (J + 1))`.
- `hasFDerivAt_pointwiseLagrangian_state` & `pointwiseAdjoint_stationarity`: exact Fréchet
  derivative of `pointwiseLagrangian` with respect to `(Φ^R, Φ^I)` and its vanishing on
  variations with `δφ_0^R = δφ_0^I = 0`.
- `hasFDerivAt_pointwiseReducedLoss`: reduced-gradient chain rule (`eqn:nablavc`) along a
  differentiable forward TDKS trajectory.

## Source correspondence

- `adjtdks.tex`, Section 2.
- `adjtdks.tex`, Appendix A.3.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2112_07067

open scoped InnerProductSpace

/-- Squared electron-density discrepancy objective
`J_pt(Φ^R, Φ^I) = (1 / 2) ∑_{k=0}^K ∑_{j=0}^J (2 (Φ^R_{k,j})^2 + 2 (Φ^I_{k,j})^2 - ñ_{k,j})^2`. -/
noncomputable def discreteDensityLoss {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
    (2 * (ΦR k).ofLp j ^ 2 + 2 * (ΦI k).ofLp j ^ 2 - nRef k j) ^ 2

theorem discreteDensityLoss_def {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    discreteDensityLoss ΦR ΦI nRef =
      (1 / 2 : ℝ) * ∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
        (2 * (ΦR k).ofLp j ^ 2 + 2 * (ΦI k).ofLp j ^ 2 - nRef k j) ^ 2 := by
  unfold discreteDensityLoss; rfl

theorem discreteDensityLoss_eq_sum_discreteElectronDensity {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    discreteDensityLoss ΦR ΦI nRef =
      (1 / 2 : ℝ) * ∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
        (discreteElectronDensity (joinComplex (ΦR k).ofLp (ΦI k).ofLp) j - nRef k j) ^ 2 := by
  rw [discreteDensityLoss_def]
  refine congrArg ((1 / 2 : ℝ) * ·)
    (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [discreteElectronDensity_def, joinComplex_apply, Complex.normSq_mk]
  ring

/-- Real-variable Lagrangian `L_pt(Φ^R, Φ^I, Λ^R, Λ^I, v^C)` coupling `discreteDensityLoss`
with the real and imaginary discrete-time propagation constraints `φ_{k+1} = F_{Δt}(φ_k, v^C_k)`. -/
noncomputable def pointwiseLagrangian {K J : ℕ} {VC : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → VC →
      EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (vC : Fin K → VC)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) : ℝ :=
  discreteDensityLoss ΦR ΦI nRef -
    ∑ k : Fin K,
      (⟪ΛR k.succ, ΦR k.succ - FR (ΦR k.castSucc) (ΦI k.castSucc) (vC k)⟫_ℝ +
       ⟪ΛI k.succ, ΦI k.succ - FI (ΦR k.castSucc) (ΦI k.castSucc) (vC k)⟫_ℝ)

theorem pointwiseLagrangian_def {K J : ℕ} {VC : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → VC →
      EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (vC : Fin K → VC)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    pointwiseLagrangian FR FI ΦR ΦI ΛR ΛI vC nRef =
      discreteDensityLoss ΦR ΦI nRef -
        ∑ k : Fin K,
          (⟪ΛR k.succ, ΦR k.succ - FR (ΦR k.castSucc) (ΦI k.castSucc) (vC k)⟫_ℝ +
           ⟪ΛI k.succ, ΦI k.succ - FI (ΦR k.castSucc) (ΦI k.castSucc) (vC k)⟫_ℝ) := by
  unfold pointwiseLagrangian; rfl

/-- Real-part gradient `4 (2 |φ_k|^2 - ñ_k) ∘ φ_k^R` of `discreteDensityLoss` at step `k`. -/
def pointwiseLossGradR {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 fun j ↦
    4 * (2 * ((ΦR k).ofLp j ^ 2 + (ΦI k).ofLp j ^ 2) - nRef k j) * (ΦR k).ofLp j

@[simp]
theorem pointwiseLossGradR_apply {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    (pointwiseLossGradR ΦR ΦI nRef k).ofLp j =
      4 * (2 * ((ΦR k).ofLp j ^ 2 + (ΦI k).ofLp j ^ 2) - nRef k j) * (ΦR k).ofLp j := by
  unfold pointwiseLossGradR; rfl

/-- Imaginary-part gradient `4 (2 |φ_k|^2 - ñ_k) ∘ φ_k^I` of `discreteDensityLoss` at step `k`. -/
def pointwiseLossGradI {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin (J + 1)) :=
  WithLp.toLp 2 fun j ↦
    4 * (2 * ((ΦR k).ofLp j ^ 2 + (ΦI k).ofLp j ^ 2) - nRef k j) * (ΦI k).ofLp j

@[simp]
theorem pointwiseLossGradI_apply {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    (pointwiseLossGradI ΦR ΦI nRef k).ofLp j =
      4 * (2 * ((ΦR k).ofLp j ^ 2 + (ΦI k).ofLp j ^ 2) - nRef k j) * (ΦI k).ofLp j := by
  unfold pointwiseLossGradI; rfl

/-- Auxiliary backward induction from `m = 0` (time `K`) to `m = K` (time `0`) computing the
adjoint pair `(λ_{K - m}^R, λ_{K - m}^I)`. -/
noncomputable def pointwiseAdjointBackward {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    (m : ℕ) → m ≤ K → EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))
  | 0, _ =>
      (pointwiseLossGradR ΦR ΦI nRef (Fin.last K),
       pointwiseLossGradI ΦR ΦI nRef (Fin.last K))
  | m + 1, hm =>
      let prev :=
        pointwiseAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef m (Nat.le_of_succ_le hm)
      let k : Fin K := ⟨K - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hm⟩
      (pointwiseLossGradR ΦR ΦI nRef k.castSucc +
         ContinuousLinearMap.adjoint (DFR_φR k) prev.1 +
         ContinuousLinearMap.adjoint (DFI_φR k) prev.2,
       pointwiseLossGradI ΦR ΦI nRef k.castSucc +
         ContinuousLinearMap.adjoint (DFR_φI k) prev.1 +
         ContinuousLinearMap.adjoint (DFI_φI k) prev.2)

/-- Backward-in-time adjoint recursion `(λ_k^R, λ_k^I)` for `0 ≤ k ≤ K` defined by backward
induction from `k = K` down to `k = 0`. -/
noncomputable def pointwiseAdjointRecursion {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) :=
  pointwiseAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef (K - k.1) (Nat.sub_le K k.1)

/-- Terminal condition (`eqn:adjfin` / `eqn:adjfinappendix`) at `k = K`:
`λ_K = 4 [(2 |φ_K|^2 - ñ_K) ∘ φ_K]`. -/
theorem pointwiseAdjointRecursion_terminal {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef (Fin.last K) =
      (pointwiseLossGradR ΦR ΦI nRef (Fin.last K),
       pointwiseLossGradI ΦR ΦI nRef (Fin.last K)) := by
  unfold pointwiseAdjointRecursion
  simp [pointwiseAdjointBackward]

/-- Backward step (`eqn:adjeqn` / `eqn:adjReqn`–`eqn:adjIeqn`) for every `k < K`:
`λ_k^R = 4 (2 |φ_k|^2 - ñ_k) ∘ φ_k^R + (D_{φ^R} F^R)^* λ_{k+1}^R + (D_{φ^R} F^I)^* λ_{k+1}^I`,
and similarly for `λ_k^I`. -/
theorem pointwiseAdjointRecursion_step {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin K) :
    pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef k.castSucc =
      let next := pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef k.succ
      (pointwiseLossGradR ΦR ΦI nRef k.castSucc +
         ContinuousLinearMap.adjoint (DFR_φR k) next.1 +
         ContinuousLinearMap.adjoint (DFI_φR k) next.2,
       pointwiseLossGradI ΦR ΦI nRef k.castSucc +
         ContinuousLinearMap.adjoint (DFR_φI k) next.1 +
         ContinuousLinearMap.adjoint (DFI_φI k) next.2) := by
  unfold pointwiseAdjointRecursion
  have hstep : ∀ (m : ℕ) (hm : m + 1 ≤ K),
      pointwiseAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef (m + 1) hm =
        let prev :=
          pointwiseAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef m (Nat.le_of_succ_le hm)
        let idx : Fin K := ⟨K - (m + 1), Nat.sub_lt_of_pos_le (Nat.succ_pos m) hm⟩
        (pointwiseLossGradR ΦR ΦI nRef idx.castSucc +
           ContinuousLinearMap.adjoint (DFR_φR idx) prev.1 +
           ContinuousLinearMap.adjoint (DFI_φR idx) prev.2,
         pointwiseLossGradI ΦR ΦI nRef idx.castSucc +
           ContinuousLinearMap.adjoint (DFR_φI idx) prev.1 +
           ContinuousLinearMap.adjoint (DFI_φI idx) prev.2) := fun _ _ ↦ rfl
  have hk1 : K - (k.castSucc : Fin (K + 1)).1 = (K - (k.1 + 1)) + 1 := by
    simp only [Fin.val_castSucc]
    omega
  have hk2 : K - (k.succ : Fin (K + 1)).1 = K - (k.1 + 1) := by
    simp only [Fin.val_succ]
  have hkidx : (⟨K - ((K - (k.1 + 1)) + 1),
      Nat.sub_lt_of_pos_le (Nat.succ_pos _) (by omega)⟩ : Fin K) = k := by
    ext
    simp only
    omega
  simp only [hk1]
  rw [hstep]
  simp only [hkidx, hk2]

private lemma inner_euclidean_eq_sum {J : ℕ} (u v : EuclideanSpace ℝ (Fin (J + 1))) :
    ⟪u, v⟫_ℝ = ∑ j : Fin (J + 1), u.ofLp j * v.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma hasFDerivAt_congr_deriv {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f'₁ f'₂ : E →L[𝕜] F} {x : E}
    (h : HasFDerivAt f f'₁ x) (heq : f'₁ = f'₂) : HasFDerivAt f f'₂ x :=
  heq ▸ h

private lemma hasFDerivAt_lossTerm {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K + 1)) (j : Fin (J + 1)) :
    HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        (1 / 2 : ℝ) * (2 * (p.1 k).ofLp j ^ 2 + 2 * (p.2 k).ofLp j ^ 2 - nRef k j) ^ 2)
      (((pointwiseLossGradR ΦR ΦI nRef k).ofLp j) •
          ((EuclideanSpace.proj j).comp
            ((ContinuousLinearMap.proj k).comp
              (ContinuousLinearMap.fst ℝ
                (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))) +
       ((pointwiseLossGradI ΦR ΦI nRef k).ofLp j) •
          ((EuclideanSpace.proj j).comp
            ((ContinuousLinearMap.proj k).comp
              (ContinuousLinearMap.snd ℝ
                (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))))
      (ΦR, ΦI) := by
  set projR := (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.fst ℝ
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))
  set projI := (EuclideanSpace.proj j).comp
    ((ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.snd ℝ
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))
  have hR : HasFDerivAt (fun p ↦ (p.1 k).ofLp j) projR (ΦR, ΦI) := projR.hasFDerivAt
  have hI : HasFDerivAt (fun p ↦ (p.2 k).ofLp j) projI (ΦR, ΦI) := projI.hasFDerivAt
  have hR2 : HasFDerivAt (fun p ↦ (p.1 k).ofLp j ^ 2)
      ((2 * (ΦR k).ofLp j) • projR) (ΦR, ΦI) := by
    simpa [pow_two, two_mul, add_smul] using hR.fun_mul hR
  have hI2 : HasFDerivAt (fun p ↦ (p.2 k).ofLp j ^ 2)
      ((2 * (ΦI k).ofLp j) • projI) (ΦR, ΦI) := by
    simpa [pow_two, two_mul, add_smul] using hI.fun_mul hI
  have hInner : HasFDerivAt
      (fun p ↦ 2 * (p.1 k).ofLp j ^ 2 + 2 * (p.2 k).ofLp j ^ 2 - nRef k j)
      ((2 : ℝ) • ((2 * (ΦR k).ofLp j) • projR) + (2 : ℝ) • ((2 * (ΦI k).ofLp j) • projI))
      (ΦR, ΦI) :=
    ((hR2.const_mul 2).add (hI2.const_mul 2)).sub_const (nRef k j)
  have hmul : HasFDerivAt
      (fun p ↦ (2 * (p.1 k).ofLp j ^ 2 + 2 * (p.2 k).ofLp j ^ 2 - nRef k j) ^ 2)
      ((2 * (ΦR k).ofLp j ^ 2 + 2 * (ΦI k).ofLp j ^ 2 - nRef k j) •
          ((2 : ℝ) • ((2 * (ΦR k).ofLp j) • projR) + (2 : ℝ) • ((2 * (ΦI k).ofLp j) • projI)) +
       (2 * (ΦR k).ofLp j ^ 2 + 2 * (ΦI k).ofLp j ^ 2 - nRef k j) •
          ((2 : ℝ) • ((2 * (ΦR k).ofLp j) • projR) + (2 : ℝ) • ((2 * (ΦI k).ofLp j) • projI)))
      (ΦR, ΦI) := by
    simpa only [← pow_two] using hInner.fun_mul hInner
  refine hasFDerivAt_congr_deriv (hmul.const_mul (1 / 2 : ℝ))
    (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [pointwiseLossGradR_apply, pointwiseLossGradI_apply, add_apply, smul_apply,
    smul_eq_mul]
  ring

/-- Fréchet derivative of `discreteDensityLoss` with respect to `(Φ^R, Φ^I)`. -/
theorem hasFDerivAt_discreteDensityLoss {K J : ℕ}
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        discreteDensityLoss p.1 p.2 nRef)
      (∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
        (((pointwiseLossGradR ΦR ΦI nRef k).ofLp j) •
            ((EuclideanSpace.proj j).comp
              ((ContinuousLinearMap.proj k).comp
                (ContinuousLinearMap.fst ℝ
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))) +
         ((pointwiseLossGradI ΦR ΦI nRef k).ofLp j) •
            ((EuclideanSpace.proj j).comp
              ((ContinuousLinearMap.proj k).comp
                (ContinuousLinearMap.snd ℝ
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))))))))
      (ΦR, ΦI) := by
  have hsum : HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        ∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
          (1 / 2 : ℝ) * (2 * (p.1 k).ofLp j ^ 2 + 2 * (p.2 k).ofLp j ^ 2 - nRef k j) ^ 2)
      (∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
        (((pointwiseLossGradR ΦR ΦI nRef k).ofLp j) •
            ((EuclideanSpace.proj j).comp
              ((ContinuousLinearMap.proj k).comp
                (ContinuousLinearMap.fst ℝ
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))))) +
         ((pointwiseLossGradI ΦR ΦI nRef k).ofLp j) •
            ((EuclideanSpace.proj j).comp
              ((ContinuousLinearMap.proj k).comp
                (ContinuousLinearMap.snd ℝ
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
                  (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))))))))
      (ΦR, ΦI) :=
    HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun j _ ↦
      hasFDerivAt_lossTerm ΦR ΦI nRef k j
  have heq :
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        ∑ k : Fin (K + 1), ∑ j : Fin (J + 1),
          (1 / 2 : ℝ) * (2 * (p.1 k).ofLp j ^ 2 + 2 * (p.2 k).ofLp j ^ 2 - nRef k j) ^ 2) =
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        discreteDensityLoss p.1 p.2 nRef) := by
    ext p
    rw [discreteDensityLoss_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
  rwa [heq] at hsum

/-- Continuous linear functional representing the directional derivative of `pointwiseLagrangian`
with respect to `(Φ^R, Φ^I)`. -/
noncomputable def pointwiseLagrangianStateFDeriv {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    ((Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
      (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))) →L[ℝ] ℝ :=
  let fst := ContinuousLinearMap.fst ℝ
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
  let snd := ContinuousLinearMap.snd ℝ
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
  (∑ k : Fin (K + 1),
    ((innerSL ℝ (pointwiseLossGradR ΦR ΦI nRef k)).comp ((ContinuousLinearMap.proj k).comp fst) +
     (innerSL ℝ (pointwiseLossGradI ΦR ΦI nRef k)).comp ((ContinuousLinearMap.proj k).comp snd))) -
  ∑ k : Fin K,
    ((innerSL ℝ (ΛR k.succ)).comp
        ((ContinuousLinearMap.proj k.succ).comp fst -
         (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd)) +
     (innerSL ℝ (ΛI k.succ)).comp
        ((ContinuousLinearMap.proj k.succ).comp snd -
         (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd)))

@[simp]
theorem pointwiseLagrangianStateFDeriv_apply {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (δΦR δΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) :
    pointwiseLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI ΛR ΛI nRef (δΦR, δΦI) =
      (∑ k : Fin (K + 1),
        (⟪pointwiseLossGradR ΦR ΦI nRef k, δΦR k⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k, δΦI k⟫_ℝ)) -
      ∑ k : Fin K,
        (⟪ΛR k.succ, δΦR k.succ - DFR_φR k (δΦR k.castSucc) - DFR_φI k (δΦI k.castSucc)⟫_ℝ +
         ⟪ΛI k.succ, δΦI k.succ - DFI_φR k (δΦR k.castSucc) - DFI_φI k (δΦI k.castSucc)⟫_ℝ) := by
  unfold pointwiseLagrangianStateFDeriv
  simp only [sub_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply]

/-- Joint Fréchet derivative of `pointwiseLagrangian` with respect to `(Φ^R, Φ^I)`
(Appendix A.3 `\label{sect:adjderiv}`). -/
theorem hasFDerivAt_pointwiseLagrangian_state {K J : ℕ} {VC : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → VC →
      EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (vC : Fin K → VC)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hFR : ∀ k : Fin K,
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) ↦
          FR q.1 q.2 (vC k))
        ((DFR_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
         (DFR_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))))
        (ΦR k.castSucc, ΦI k.castSucc))
    (hFI : ∀ k : Fin K,
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) ↦
          FI q.1 q.2 (vC k))
        ((DFI_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
         (DFI_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))))
        (ΦR k.castSucc, ΦI k.castSucc)) :
    HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        pointwiseLagrangian FR FI p.1 p.2 ΛR ΛI vC nRef)
      (pointwiseLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI ΛR ΛI nRef)
      (ΦR, ΦI) := by
  let fst := ContinuousLinearMap.fst ℝ
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
  let snd := ContinuousLinearMap.snd ℝ
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
  have hLoss : HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        discreteDensityLoss p.1 p.2 nRef)
      (∑ k : Fin (K + 1),
        ((innerSL ℝ (pointwiseLossGradR ΦR ΦI nRef k)).comp
            ((ContinuousLinearMap.proj k).comp fst) +
         (innerSL ℝ (pointwiseLossGradI ΦR ΦI nRef k)).comp
            ((ContinuousLinearMap.proj k).comp snd)))
      (ΦR, ΦI) := by
    refine hasFDerivAt_congr_deriv (hasFDerivAt_discreteDensityLoss ΦR ΦI nRef)
      (ContinuousLinearMap.ext fun ⟨δΦR, δΦI⟩ ↦ ?_)
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, fst, snd]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_euclidean_eq_sum, inner_euclidean_eq_sum, ← Finset.sum_add_distrib]
    rfl
  have hCon : HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        ∑ k : Fin K,
          (⟪ΛR k.succ, p.1 k.succ - FR (p.1 k.castSucc) (p.2 k.castSucc) (vC k)⟫_ℝ +
           ⟪ΛI k.succ, p.2 k.succ - FI (p.1 k.castSucc) (p.2 k.castSucc) (vC k)⟫_ℝ))
      (∑ k : Fin K,
        ((innerSL ℝ (ΛR k.succ)).comp
            ((ContinuousLinearMap.proj k.succ).comp fst -
             (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
             (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd)) +
         (innerSL ℝ (ΛI k.succ)).comp
            ((ContinuousLinearMap.proj k.succ).comp snd -
             (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
             (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd))))
      (ΦR, ΦI) := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    let pairMap := (((ContinuousLinearMap.proj k.castSucc).comp fst).prod
      ((ContinuousLinearMap.proj k.castSucc).comp snd))
    have hFR_comp : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          FR (p.1 k.castSucc) (p.2 k.castSucc) (vC k))
        ((DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) +
         (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv
        (HasFDerivAt.comp (g := fun q : EuclideanSpace ℝ (Fin (J + 1)) ×
          EuclideanSpace ℝ (Fin (J + 1)) ↦ FR q.1 q.2 (vC k))
          (ΦR, ΦI) (hFR k) pairMap.hasFDerivAt)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [pairMap]
    have hFI_comp : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          FI (p.1 k.castSucc) (p.2 k.castSucc) (vC k))
        ((DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) +
         (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv
        (HasFDerivAt.comp (g := fun q : EuclideanSpace ℝ (Fin (J + 1)) ×
          EuclideanSpace ℝ (Fin (J + 1)) ↦ FI q.1 q.2 (vC k))
          (ΦR, ΦI) (hFI k) pairMap.hasFDerivAt)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [pairMap]
    have hDiffR : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          p.1 k.succ - FR (p.1 k.castSucc) (p.2 k.castSucc) (vC k))
        ((ContinuousLinearMap.proj k.succ).comp fst -
         (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv (((ContinuousLinearMap.proj k.succ).comp fst).hasFDerivAt.sub
        hFR_comp) (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [sub_sub]
    have hDiffI : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          p.2 k.succ - FI (p.1 k.castSucc) (p.2 k.castSucc) (vC k))
        ((ContinuousLinearMap.proj k.succ).comp snd -
         (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv (((ContinuousLinearMap.proj k.succ).comp snd).hasFDerivAt.sub
        hFI_comp) (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [sub_sub]
    have hInnerR : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          ⟪ΛR k.succ, p.1 k.succ - FR (p.1 k.castSucc) (p.2 k.castSucc) (vC k)⟫_ℝ)
        ((innerSL ℝ (ΛR k.succ)).comp
          ((ContinuousLinearMap.proj k.succ).comp fst -
           (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
           (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd)))
        (ΦR, ΦI) :=
      (innerSL ℝ (ΛR k.succ)).hasFDerivAt.comp (ΦR, ΦI) hDiffR
    have hInnerI : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          ⟪ΛI k.succ, p.2 k.succ - FI (p.1 k.castSucc) (p.2 k.castSucc) (vC k)⟫_ℝ)
        ((innerSL ℝ (ΛI k.succ)).comp
          ((ContinuousLinearMap.proj k.succ).comp snd -
           (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp fst) -
           (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp snd)))
        (ΦR, ΦI) :=
      (innerSL ℝ (ΛI k.succ)).hasFDerivAt.comp (ΦR, ΦI) hDiffI
    exact hInnerR.add hInnerI
  exact hLoss.sub hCon

private lemma sum_succ_eq_sum_castSucc_of_zero {K : ℕ} {E : Type*} [AddCommMonoid E]
    (f : Fin (K + 1) → E) (hf0 : f 0 = 0) :
    ∑ k : Fin K, f k.succ = (∑ k : Fin K, f k.castSucc) + f (Fin.last K) := by
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  rw [hf0, zero_add] at h1
  rw [← h1, h2]

/-- Telescoping index-shift identity (Appendix A.3 lines 377–390) isolating the coefficients of
`δφ_k^R, δφ_k^I` for `1 ≤ k ≤ K` whenever `δφ_0^R = δφ_0^I = 0`. -/
theorem pointwiseLagrangianStateFDeriv_telescoped {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (δΦR δΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (h0R : δΦR 0 = 0) (h0I : δΦI 0 = 0) :
    pointwiseLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI ΛR ΛI nRef (δΦR, δΦI) =
      (∑ k : Fin K,
        (⟪pointwiseLossGradR ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ) - ΛR k.castSucc,
          δΦR k.castSucc⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ) - ΛI k.castSucc,
          δΦI k.castSucc⟫_ℝ)) +
      (⟪pointwiseLossGradR ΦR ΦI nRef (Fin.last K) - ΛR (Fin.last K), δΦR (Fin.last K)⟫_ℝ +
       ⟪pointwiseLossGradI ΦR ΦI nRef (Fin.last K) - ΛI (Fin.last K), δΦI (Fin.last K)⟫_ℝ) := by
  rw [pointwiseLagrangianStateFDeriv_apply]
  have hLossSplit :
      (∑ k : Fin (K + 1),
        (⟪pointwiseLossGradR ΦR ΦI nRef k, δΦR k⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k, δΦI k⟫_ℝ)) =
      (∑ k : Fin K,
        (⟪pointwiseLossGradR ΦR ΦI nRef k.castSucc, δΦR k.castSucc⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k.castSucc, δΦI k.castSucc⟫_ℝ)) +
      (⟪pointwiseLossGradR ΦR ΦI nRef (Fin.last K), δΦR (Fin.last K)⟫_ℝ +
       ⟪pointwiseLossGradI ΦR ΦI nRef (Fin.last K), δΦI (Fin.last K)⟫_ℝ) :=
    Fin.sum_univ_castSucc _
  have hLamR :
      (∑ k : Fin K, ⟪ΛR k.succ, δΦR k.succ⟫_ℝ) =
      (∑ k : Fin K, ⟪ΛR k.castSucc, δΦR k.castSucc⟫_ℝ) +
        ⟪ΛR (Fin.last K), δΦR (Fin.last K)⟫_ℝ :=
    sum_succ_eq_sum_castSucc_of_zero (fun k ↦ ⟪ΛR k, δΦR k⟫_ℝ) (by simp [h0R])
  have hLamI :
      (∑ k : Fin K, ⟪ΛI k.succ, δΦI k.succ⟫_ℝ) =
      (∑ k : Fin K, ⟪ΛI k.castSucc, δΦI k.castSucc⟫_ℝ) +
        ⟪ΛI (Fin.last K), δΦI (Fin.last K)⟫_ℝ :=
    sum_succ_eq_sum_castSucc_of_zero (fun k ↦ ⟪ΛI k, δΦI k⟫_ℝ) (by simp [h0I])
  have hAdj :
      (∑ k : Fin K,
        (⟪ΛR k.succ, δΦR k.succ - DFR_φR k (δΦR k.castSucc) - DFR_φI k (δΦI k.castSucc)⟫_ℝ +
         ⟪ΛI k.succ, δΦI k.succ - DFI_φR k (δΦR k.castSucc) - DFI_φI k (δΦI k.castSucc)⟫_ℝ)) =
      (∑ k : Fin K, ⟪ΛR k.succ, δΦR k.succ⟫_ℝ) +
      (∑ k : Fin K, ⟪ΛI k.succ, δΦI k.succ⟫_ℝ) -
      ∑ k : Fin K,
        (⟪ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ), δΦR k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ), δΦI k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ), δΦR k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ), δΦI k.castSucc⟫_ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φR k),
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φI k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φR k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φI k)]
    ring
  rw [hLossSplit, hAdj, hLamR, hLamI]
  have hTerms :
      (∑ k : Fin K,
        (⟪pointwiseLossGradR ΦR ΦI nRef k.castSucc, δΦR k.castSucc⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k.castSucc, δΦI k.castSucc⟫_ℝ)) -
      ((∑ k : Fin K, ⟪ΛR k.castSucc, δΦR k.castSucc⟫_ℝ) +
       (∑ k : Fin K, ⟪ΛI k.castSucc, δΦI k.castSucc⟫_ℝ)) +
      (∑ k : Fin K,
        (⟪ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ), δΦR k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ), δΦI k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ), δΦR k.castSucc⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ), δΦI k.castSucc⟫_ℝ)) =
      ∑ k : Fin K,
        (⟪pointwiseLossGradR ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ) - ΛR k.castSucc,
          δΦR k.castSucc⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ) - ΛI k.castSucc,
          δΦI k.castSucc⟫_ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_sub_left, inner_add_left, inner_add_left,
      inner_sub_left, inner_add_left, inner_add_left]
    ring
  rw [inner_sub_left, inner_sub_left]
  linarith [hTerms]

/-- Lagrangian stationarity (`sect:adjderiv`): if `(Λ^R, Λ^I)` solves `pointwiseAdjointRecursion`
for `1 ≤ k ≤ K`, then the state Fréchet derivative of `pointwiseLagrangian` vanishes on all
variations `(δΦ^R, δΦ^I)` with `δφ_0^R = δφ_0^I = 0`. -/
theorem pointwiseAdjoint_stationarity {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hAdj : ∀ k : Fin (K + 1), 1 ≤ k.1 →
      (ΛR k, ΛI k) = pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef k)
    (δΦR δΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (h0R : δΦR 0 = 0) (h0I : δΦI 0 = 0) :
    pointwiseLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI ΛR ΛI nRef (δΦR, δΦI) = 0 := by
  rw [pointwiseLagrangianStateFDeriv_telescoped DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI ΛR ΛI nRef
    δΦR δΦI h0R h0I]
  have hStepZero : ∀ k : Fin K,
      ⟪pointwiseLossGradR ΦR ΦI nRef k.castSucc +
          ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ) +
          ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ) - ΛR k.castSucc,
        δΦR k.castSucc⟫_ℝ +
      ⟪pointwiseLossGradI ΦR ΦI nRef k.castSucc +
          ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ) +
          ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ) - ΛI k.castSucc,
        δΦI k.castSucc⟫_ℝ = 0 := by
    intro k
    by_cases hk : k.1 = 0
    · have hk0 : k.castSucc = 0 := by ext; exact hk
      simp [hk0, h0R, h0I]
    · have hkpos : 1 ≤ (k.castSucc : Fin (K + 1)).1 := by
        simp only [Fin.val_castSucc]; omega
      have hsucc : 1 ≤ (k.succ : Fin (K + 1)).1 := by
        simp only [Fin.val_succ]; omega
      have hCurr := hAdj k.castSucc hkpos
      have hNext := hAdj k.succ hsucc
      rw [pointwiseAdjointRecursion_step] at hCurr
      have hN1 : (pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef k.succ).1 =
          ΛR k.succ := (congrArg Prod.fst hNext).symm
      have hN2 : (pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI ΦR ΦI nRef k.succ).2 =
          ΛI k.succ := (congrArg Prod.snd hNext).symm
      have hLR : ΛR k.castSucc =
          pointwiseLossGradR ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φR k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φR k) (ΛI k.succ) := by
        have h1 := congrArg Prod.fst hCurr
        dsimp only at h1
        rw [hN1, hN2] at h1
        exact h1
      have hLI : ΛI k.castSucc =
          pointwiseLossGradI ΦR ΦI nRef k.castSucc +
            ContinuousLinearMap.adjoint (DFR_φI k) (ΛR k.succ) +
            ContinuousLinearMap.adjoint (DFI_φI k) (ΛI k.succ) := by
        have h2 := congrArg Prod.snd hCurr
        dsimp only at h2
        rw [hN1, hN2] at h2
        exact h2
      simp [hLR, hLI]
  have hLastZero :
      ⟪pointwiseLossGradR ΦR ΦI nRef (Fin.last K) - ΛR (Fin.last K), δΦR (Fin.last K)⟫_ℝ +
      ⟪pointwiseLossGradI ΦR ΦI nRef (Fin.last K) - ΛI (Fin.last K), δΦI (Fin.last K)⟫_ℝ = 0 := by
    by_cases hK : K = 0
    · subst hK
      have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
      simp [hlast0, h0R, h0I]
    · have hlastpos : 1 ≤ (Fin.last K : Fin (K + 1)).1 := by simp; omega
      have hLast := hAdj (Fin.last K) hlastpos
      rw [pointwiseAdjointRecursion_terminal] at hLast
      have hLR : ΛR (Fin.last K) = pointwiseLossGradR ΦR ΦI nRef (Fin.last K) :=
        congrArg Prod.fst hLast
      have hLI : ΛI (Fin.last K) = pointwiseLossGradI ΦR ΦI nRef (Fin.last K) :=
        congrArg Prod.snd hLast
      simp [hLR, hLI]
  simp [Finset.sum_eq_zero fun k _ ↦ hStepZero k, hLastZero]

/-- Reduced-gradient formula (`eqn:nablavc`, lines 168–169): along any differentiable forward
trajectory `(Φ^R(v^C), Φ^I(v^C))` satisfying `φ_0(v^C) = φ_init` and
`φ_{k+1}(v^C) = F_{Δt}(φ_k(v^C), v^C_k)` for `k < K`, the directional derivative of
`v^C ↦ discreteDensityLoss (Φ^R v^C) (Φ^I v^C) nRef` at `v^C` in direction `δv^C` is
`∑_{ℓ=0}^{K-1} (⟪λ_{ℓ+1}^R, D_{v^C_ℓ} F^R (δv^C_ℓ)⟫ + ⟪λ_{ℓ+1}^I, D_{v^C_ℓ} F^I (δv^C_ℓ)⟫)`. -/
theorem hasFDerivAt_pointwiseReducedLoss {K J : ℕ} {VC : Type*}
    [NormedAddCommGroup VC] [NormedSpace ℝ VC]
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → VC →
      EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_φR DFI_φR DFR_φI DFI_φI :
      Fin K → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_vC DFI_vC :
      Fin K → VC →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : (Fin K → VC) → Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (DΦR DΦI : (Fin K → VC) →L[ℝ] (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))))
    (φInitR φInitI : EuclideanSpace ℝ (Fin (J + 1)))
    (ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (vC : Fin K → VC)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hInitR : ∀ u, ΦR u 0 = φInitR)
    (hInitI : ∀ u, ΦI u 0 = φInitI)
    (hDynR : ∀ u (k : Fin K), ΦR u k.succ = FR (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
    (hDynI : ∀ u (k : Fin K), ΦI u k.succ = FI (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
    (hΦR : HasFDerivAt ΦR DΦR vC)
    (hΦI : HasFDerivAt ΦI DΦI vC)
    (hFR : ∀ k : Fin K,
      HasFDerivAt
        (fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) × VC ↦
          FR q.1.1 q.1.2 q.2)
        (((DFR_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFR_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) VC) +
         (DFR_vC k).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) VC))
        ((ΦR vC k.castSucc, ΦI vC k.castSucc), vC k))
    (hFI : ∀ k : Fin K,
      HasFDerivAt
        (fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) × VC ↦
          FI q.1.1 q.1.2 q.2)
        (((DFI_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFI_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) VC) +
         (DFI_vC k).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) VC))
        ((ΦR vC k.castSucc, ΦI vC k.castSucc), vC k))
    (hAdj : ∀ k : Fin (K + 1), 1 ≤ k.1 →
      (ΛR k, ΛI k) =
        pointwiseAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI (ΦR vC) (ΦI vC) nRef k) :
    HasFDerivAt
      (fun u : Fin K → VC ↦ discreteDensityLoss (ΦR u) (ΦI u) nRef)
      (∑ ℓ : Fin K,
        ((innerSL ℝ (ΛR ℓ.succ)).comp ((DFR_vC ℓ).comp (ContinuousLinearMap.proj ℓ)) +
         (innerSL ℝ (ΛI ℓ.succ)).comp ((DFI_vC ℓ).comp (ContinuousLinearMap.proj ℓ))))
      vC := by
  have hLagEq :
      (fun u : Fin K → VC ↦ discreteDensityLoss (ΦR u) (ΦI u) nRef) =
      (fun u : Fin K → VC ↦ pointwiseLagrangian FR FI (ΦR u) (ΦI u) ΛR ΛI u nRef) := by
    ext u
    rw [pointwiseLagrangian_def]
    simp [hDynR u, hDynI u]
  rw [hLagEq]
  have hΦR_at : ∀ k : Fin (K + 1),
      HasFDerivAt (fun u : Fin K → VC ↦ ΦR u k)
        ((ContinuousLinearMap.proj k).comp DΦR) vC := by
    intro k
    let projK : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (J + 1)) := ContinuousLinearMap.proj k
    exact projK.hasFDerivAt.comp vC hΦR
  have hΦI_at : ∀ k : Fin (K + 1),
      HasFDerivAt (fun u : Fin K → VC ↦ ΦI u k)
        ((ContinuousLinearMap.proj k).comp DΦI) vC := by
    intro k
    let projK : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (J + 1)) := ContinuousLinearMap.proj k
    exact projK.hasFDerivAt.comp vC hΦI
  have hDΦR0 : ∀ δvC : Fin K → VC, DΦR δvC 0 = 0 := by
    intro δvC
    have hc := hΦR_at 0
    have hc' : HasFDerivAt (fun _ : Fin K → VC ↦ φInitR) 0 vC :=
      hasFDerivAt_const (𝕜 := ℝ) φInitR vC
    have hEqFun : (fun u : Fin K → VC ↦ ΦR u 0) = (fun _ ↦ φInitR) := funext hInitR
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δvC
  have hDΦI0 : ∀ δvC : Fin K → VC, DΦI δvC 0 = 0 := by
    intro δvC
    have hc := hΦI_at 0
    have hc' : HasFDerivAt (fun _ : Fin K → VC ↦ φInitI) 0 vC :=
      hasFDerivAt_const (𝕜 := ℝ) φInitI vC
    have hEqFun : (fun u : Fin K → VC ↦ ΦI u 0) = (fun _ ↦ φInitI) := funext hInitI
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δvC
  have hLossU : HasFDerivAt
      (fun u : Fin K → VC ↦ discreteDensityLoss (ΦR u) (ΦI u) nRef)
      ((∑ k : Fin (K + 1),
        ((innerSL ℝ (pointwiseLossGradR (ΦR vC) (ΦI vC) nRef k)).comp
            ((ContinuousLinearMap.proj k).comp DΦR) +
         (innerSL ℝ (pointwiseLossGradI (ΦR vC) (ΦI vC) nRef k)).comp
            ((ContinuousLinearMap.proj k).comp DΦI))))
      vC := by
    have hcomp := HasFDerivAt.comp
      (g := fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦ discreteDensityLoss p.1 p.2 nRef)
      vC (hasFDerivAt_discreteDensityLoss (ΦR vC) (ΦI vC) nRef) (hΦR.prodMk hΦI)
    refine hasFDerivAt_congr_deriv hcomp (ContinuousLinearMap.ext fun δvC ↦ ?_)
    simp only [sum_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_euclidean_eq_sum, inner_euclidean_eq_sum, ← Finset.sum_add_distrib]
    rfl
  have hConU : HasFDerivAt
      (fun u : Fin K → VC ↦
        ∑ k : Fin K,
          (⟪ΛR k.succ, ΦR u k.succ - FR (ΦR u k.castSucc) (ΦI u k.castSucc) (u k)⟫_ℝ +
           ⟪ΛI k.succ, ΦI u k.succ - FI (ΦR u k.castSucc) (ΦI u k.castSucc) (u k)⟫_ℝ))
      (∑ k : Fin K,
        ((innerSL ℝ (ΛR k.succ)).comp
            ((ContinuousLinearMap.proj k.succ).comp DΦR -
             (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) -
             (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) -
             (DFR_vC k).comp (ContinuousLinearMap.proj k)) +
         (innerSL ℝ (ΛI k.succ)).comp
            ((ContinuousLinearMap.proj k.succ).comp DΦI -
             (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) -
             (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) -
             (DFI_vC k).comp (ContinuousLinearMap.proj k))))
      vC := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    let projL : (Fin K → VC) →L[ℝ] VC := ContinuousLinearMap.proj k
    have hkProj : HasFDerivAt (fun u : Fin K → VC ↦ u k) (ContinuousLinearMap.proj k) vC :=
      projL.hasFDerivAt
    have hArg : HasFDerivAt
        (fun u : Fin K → VC ↦ ((ΦR u k.castSucc, ΦI u k.castSucc), u k))
        ((((ContinuousLinearMap.proj k.castSucc).comp DΦR).prod
          ((ContinuousLinearMap.proj k.castSucc).comp DΦI)).prod
          (ContinuousLinearMap.proj k))
        vC :=
      ((hΦR_at k.castSucc).prodMk (hΦI_at k.castSucc)).prodMk hkProj
    have hFR_u : HasFDerivAt
        (fun u : Fin K → VC ↦ FR (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
        ((DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) +
         (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) +
         (DFR_vC k).comp (ContinuousLinearMap.proj k))
        vC := by
      refine hasFDerivAt_congr_deriv
        (HasFDerivAt.comp (g := fun q : (EuclideanSpace ℝ (Fin (J + 1)) ×
          EuclideanSpace ℝ (Fin (J + 1))) × VC ↦ FR q.1.1 q.1.2 q.2) vC (hFR k) hArg)
        (ContinuousLinearMap.ext fun δvC ↦ ?_)
      simp [add_assoc]
    have hFI_u : HasFDerivAt
        (fun u : Fin K → VC ↦ FI (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
        ((DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) +
         (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) +
         (DFI_vC k).comp (ContinuousLinearMap.proj k))
        vC := by
      refine hasFDerivAt_congr_deriv
        (HasFDerivAt.comp (g := fun q : (EuclideanSpace ℝ (Fin (J + 1)) ×
          EuclideanSpace ℝ (Fin (J + 1))) × VC ↦ FI q.1.1 q.1.2 q.2) vC (hFI k) hArg)
        (ContinuousLinearMap.ext fun δvC ↦ ?_)
      simp [add_assoc]
    have hDiffR : HasFDerivAt
        (fun u : Fin K → VC ↦ ΦR u k.succ - FR (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
        ((ContinuousLinearMap.proj k.succ).comp DΦR -
         (DFR_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) -
         (DFR_vC k).comp (ContinuousLinearMap.proj k))
        vC := by
      refine hasFDerivAt_congr_deriv ((hΦR_at k.succ).sub hFR_u)
        (ContinuousLinearMap.ext fun δvC ↦ ?_)
      simp [sub_sub]
    have hDiffI : HasFDerivAt
        (fun u : Fin K → VC ↦ ΦI u k.succ - FI (ΦR u k.castSucc) (ΦI u k.castSucc) (u k))
        ((ContinuousLinearMap.proj k.succ).comp DΦI -
         (DFI_φR k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦR) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj k.castSucc).comp DΦI) -
         (DFI_vC k).comp (ContinuousLinearMap.proj k))
        vC := by
      refine hasFDerivAt_congr_deriv ((hΦI_at k.succ).sub hFI_u)
        (ContinuousLinearMap.ext fun δvC ↦ ?_)
      simp [sub_sub]
    exact ((innerSL ℝ (ΛR k.succ)).hasFDerivAt.comp vC hDiffR).add
      ((innerSL ℝ (ΛI k.succ)).hasFDerivAt.comp vC hDiffI)
  refine hasFDerivAt_congr_deriv (hLossU.sub hConU) (ContinuousLinearMap.ext fun δvC ↦ ?_)
  have hStat := pointwiseAdjoint_stationarity DFR_φR DFI_φR DFR_φI DFI_φI
    (ΦR vC) (ΦI vC) ΛR ΛI nRef hAdj (DΦR δvC) (DΦI δvC) (hDΦR0 δvC) (hDΦI0 δvC)
  rw [pointwiseLagrangianStateFDeriv_apply] at hStat
  simp only [sub_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  have hSplitSum :
      (∑ k : Fin K,
        (⟪ΛR k.succ,
            DΦR δvC k.succ - DFR_φR k (DΦR δvC k.castSucc) -
              DFR_φI k (DΦI δvC k.castSucc) - DFR_vC k (δvC k)⟫_ℝ +
         ⟪ΛI k.succ,
            DΦI δvC k.succ - DFI_φR k (DΦR δvC k.castSucc) -
              DFI_φI k (DΦI δvC k.castSucc) - DFI_vC k (δvC k)⟫_ℝ)) =
      (∑ k : Fin K,
        (⟪ΛR k.succ,
            DΦR δvC k.succ - DFR_φR k (DΦR δvC k.castSucc) -
              DFR_φI k (DΦI δvC k.castSucc)⟫_ℝ +
         ⟪ΛI k.succ,
            DΦI δvC k.succ - DFI_φR k (DΦR δvC k.castSucc) -
              DFI_φI k (DΦI δvC k.castSucc)⟫_ℝ)) -
      (∑ k : Fin K,
        (⟪ΛR k.succ, DFR_vC k (δvC k)⟫_ℝ + ⟪ΛI k.succ, DFI_vC k (δvC k)⟫_ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sub_right]
    ring
  linarith [hStat, hSplitSum]

end Papers.arxiv_2112_07067
