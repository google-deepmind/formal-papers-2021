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

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Papers.arxiv_2112_07067.PointwiseAdjoint

/-!
# Two-Step Memory Correlation-Potential Adjoint Method for Discretized TDKS

Formalization of the second discrete-time adjoint method in Bhat–Collins–Gupta–Isborn
(`arXiv:2112.07067v2`, Section 2 `\label{eqn:newlag}`–`\label{eqn:nablatheta}`) for learning
parametric correlation-potential functionals `v^C(φ_k, φ_{k-1}; θ)` with two-step memory.

## Main declarations

- `memIdxPrev` / `memIdxCurr` / `memIdxNext`: time-grid index embeddings `k - 1`, `k`, `k + 1`
  for `k ∈ {1, ..., K - 1}`.
- `memoryLagrangian`: two-step memory augmented Lagrangian `L_mem(Φ^R, Φ^I, Λ^R, Λ^I, θ)`.
- `memoryAdjointRecursion`: backward-in-time delay-difference adjoint recursion (`eqn:newadj`)
  from `k = K` down to `k = 1`, with corrected evaluation point `(φ_{K-1}, φ_{K-2}; θ)` at
  `k = K - 1`.
- `hasFDerivAt_memoryLagrangian_state` & `memoryAdjoint_stationarity`: exact Fréchet derivative
  of `memoryLagrangian` with respect to `(Φ^R, Φ^I)` and its vanishing on variations with
  `δφ_0 = δφ_1 = 0`.
- `hasFDerivAt_memoryReducedLoss`: parameter-gradient chain rule (`eqn:nablatheta`) along a
  differentiable forward two-step memory trajectory.
- `erratum_lambKm1_counterexample`: explicit counterexample on `K = 3, J = 0` demonstrating that
  evaluating `D_φ F` at `(φ_K, φ_{K-1}; θ)` as printed in `eqn:lambKm1` yields a wrong
  multiplier `λ_{K-1}` and falsifies the parameter-gradient formula `eqn:nablatheta`.

## Source correspondence

- `adjtdks.tex`, Section 2.

## Formalization Notes

- In `adjtdks.tex`, Section 2, Equation `\label{eqn:lambKm1}` (line 201), the Jacobian terms
  `∇_φ F^R` and `∇_φ F^I` in the expression for `λ_{K-1}` are printed evaluated at
  `(φ_K, φ_{K-1}; θ)` rather than `(φ_{K-1}, φ_{K-2}; θ)`. In the Lagrangian `\label{eqn:newlag}`,
  `φ_{K-1}` enters the constraint only through the `k = K - 1` summand
  `F_{Δt}(φ_{K-1}, φ_{K-2}; θ)` (and `\label{eqn:newadjiter}` at `k = K - 1` with `λ_{K+1} = 0`
  likewise evaluates `J_φ F_{Δt}` at `(φ_{K-1}, φ_{K-2}; θ)`). Both the repaired recursion and an
  explicit counterexample (`erratum_lambKm1_counterexample`) to the printed formula are formalized
  below.
-/

public section

namespace Papers.arxiv_2112_07067

open scoped InnerProductSpace

/-- Previous time index `m - 1 ∈ {0, ..., K - 2}` corresponding to constraint index
`k : Fin (K - 1)` (where `m = k + 1`). -/
def memIdxPrev {K : ℕ} (k : Fin (K - 1)) : Fin (K + 1) :=
  ⟨k.1, by omega⟩

@[simp]
theorem memIdxPrev_val {K : ℕ} (k : Fin (K - 1)) : (memIdxPrev k).1 = k.1 := by
  unfold memIdxPrev; rfl

/-- Current time index `m = k + 1 ∈ {1, ..., K - 1}` corresponding to constraint index
`k : Fin (K - 1)`. -/
def memIdxCurr {K : ℕ} (k : Fin (K - 1)) : Fin (K + 1) :=
  ⟨k.1 + 1, by omega⟩

@[simp]
theorem memIdxCurr_val {K : ℕ} (k : Fin (K - 1)) : (memIdxCurr k).1 = k.1 + 1 := by
  unfold memIdxCurr; rfl

/-- Next time index `m + 1 = k + 2 ∈ {2, ..., K}` corresponding to constraint index
`k : Fin (K - 1)`. -/
def memIdxNext {K : ℕ} (k : Fin (K - 1)) : Fin (K + 1) :=
  ⟨k.1 + 2, by omega⟩

@[simp]
theorem memIdxNext_val {K : ℕ} (k : Fin (K - 1)) : (memIdxNext k).1 = k.1 + 2 := by
  unfold memIdxNext; rfl

/-- Two-step memory Lagrangian `L_mem(Φ^R, Φ^I, Λ^R, Λ^I, θ)` (`eqn:newlag`, lines 189–191):
`J_pt(Φ^R, Φ^I) - ∑_{k=1}^{K-1} (⟪λ_{k+1}^R, φ_{k+1}^R - F^R(φ_k, φ_{k-1}; θ)⟫ +
⟪λ_{k+1}^I, φ_{k+1}^I - F^I(φ_k, φ_{k-1}; θ)⟫)`. -/
noncomputable def memoryLagrangian {K J : ℕ} {Θ : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) →
      EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → Θ →
      EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (θ : Θ)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) : ℝ :=
  discreteDensityLoss ΦR ΦI nRef -
    ∑ k : Fin (K - 1),
      (⟪ΛR (memIdxNext k),
          ΦR (memIdxNext k) -
            FR (ΦR (memIdxCurr k)) (ΦI (memIdxCurr k))
              (ΦR (memIdxPrev k)) (ΦI (memIdxPrev k)) θ⟫_ℝ +
       ⟪ΛI (memIdxNext k),
          ΦI (memIdxNext k) -
            FI (ΦR (memIdxCurr k)) (ΦI (memIdxCurr k))
              (ΦR (memIdxPrev k)) (ΦI (memIdxPrev k)) θ⟫_ℝ)

theorem memoryLagrangian_def {K J : ℕ} {Θ : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) →
      EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → Θ →
      EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (θ : Θ)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    memoryLagrangian FR FI ΦR ΦI ΛR ΛI θ nRef =
      discreteDensityLoss ΦR ΦI nRef -
        ∑ k : Fin (K - 1),
          (⟪ΛR (memIdxNext k),
              ΦR (memIdxNext k) -
                FR (ΦR (memIdxCurr k)) (ΦI (memIdxCurr k))
                  (ΦR (memIdxPrev k)) (ΦI (memIdxPrev k)) θ⟫_ℝ +
           ⟪ΛI (memIdxNext k),
              ΦI (memIdxNext k) -
                FI (ΦR (memIdxCurr k)) (ΦI (memIdxCurr k))
                  (ΦR (memIdxPrev k)) (ΦI (memIdxPrev k)) θ⟫_ℝ) := by
  unfold memoryLagrangian; rfl

/-- Auxiliary backward induction `d` steps back from `K` computing `(λ_{K - d}^R, λ_{K - d}^I)`
for the delay-difference adjoint system (`eqn:newadj`). -/
noncomputable def memoryAdjointBackward {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))
  | 0 =>
      (pointwiseLossGradR ΦR ΦI nRef (Fin.last K),
       pointwiseLossGradI ΦR ΦI nRef (Fin.last K))
  | 1 =>
      if hK : 2 ≤ K then
        let lamK :=
          memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
            ΦR ΦI nRef 0
        let kLast : Fin (K - 1) := ⟨K - 2, by omega⟩
        let mLast : Fin (K + 1) := ⟨K - 1, by omega⟩
        (pointwiseLossGradR ΦR ΦI nRef mLast +
           ContinuousLinearMap.adjoint (DFR_φR kLast) lamK.1 +
           ContinuousLinearMap.adjoint (DFI_φR kLast) lamK.2,
         pointwiseLossGradI ΦR ΦI nRef mLast +
           ContinuousLinearMap.adjoint (DFR_φI kLast) lamK.1 +
           ContinuousLinearMap.adjoint (DFI_φI kLast) lamK.2)
      else (0, 0)
  | d + 2 =>
      if hm : d + 2 < K then
        let lamNext :=
          memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
            ΦR ΦI nRef (d + 1)
        let lamNext2 :=
          memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
            ΦR ΦI nRef d
        let m : Fin (K + 1) := ⟨K - (d + 2), by omega⟩
        let k : Fin (K - 1) := ⟨K - (d + 2) - 1, by omega⟩
        let kNext : Fin (K - 1) := ⟨K - (d + 2), by omega⟩
        (pointwiseLossGradR ΦR ΦI nRef m +
           ContinuousLinearMap.adjoint (DFR_φR k) lamNext.1 +
           ContinuousLinearMap.adjoint (DFI_φR k) lamNext.2 +
           ContinuousLinearMap.adjoint (DFR_φ'R kNext) lamNext2.1 +
           ContinuousLinearMap.adjoint (DFI_φ'R kNext) lamNext2.2,
         pointwiseLossGradI ΦR ΦI nRef m +
           ContinuousLinearMap.adjoint (DFR_φI k) lamNext.1 +
           ContinuousLinearMap.adjoint (DFI_φI k) lamNext.2 +
           ContinuousLinearMap.adjoint (DFR_φ'I kNext) lamNext2.1 +
           ContinuousLinearMap.adjoint (DFI_φ'I kNext) lamNext2.2)
      else (0, 0)

/-- Delay-difference backward adjoint recursion `(λ_m^R, λ_m^I)` (`eqn:newadj`, lines 195–204)
defined by backward induction from `m = K` down to `m = 0`. -/
noncomputable def memoryAdjointRecursion {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (m : Fin (K + 1)) : EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) :=
  memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
    ΦR ΦI nRef (K - m.1)

/-- Terminal condition (`eqn:lambK`) at `m = K`: `λ_K = 4 [(2 |φ_K|^2 - ñ_K) ∘ φ_K]`. -/
theorem memoryAdjointRecursion_terminal {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef (Fin.last K) =
      (pointwiseLossGradR ΦR ΦI nRef (Fin.last K),
       pointwiseLossGradI ΦR ΦI nRef (Fin.last K)) := by
  unfold memoryAdjointRecursion
  simp [memoryAdjointBackward]

/-- Penultimate step (`eqn:lambKm1`, repaired evaluation at `(φ_{K-1}, φ_{K-2}; θ)`) for `K ≥ 2`:
`λ_{K-1} = 4 [(2 |φ_{K-1}|^2 - ñ_{K-1}) ∘ φ_{K-1}] + (D_φ F(φ_{K-1}, φ_{K-2}; θ))^* λ_K`. -/
theorem memoryAdjointRecursion_penultimate {K J : ℕ} (hK : 2 ≤ K)
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef ⟨K - 1, by omega⟩ =
      let lamK :=
        memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef (Fin.last K)
      let kLast : Fin (K - 1) := ⟨K - 2, by omega⟩
      (pointwiseLossGradR ΦR ΦI nRef ⟨K - 1, by omega⟩ +
         ContinuousLinearMap.adjoint (DFR_φR kLast) lamK.1 +
         ContinuousLinearMap.adjoint (DFI_φR kLast) lamK.2,
       pointwiseLossGradI ΦR ΦI nRef ⟨K - 1, by omega⟩ +
         ContinuousLinearMap.adjoint (DFR_φI kLast) lamK.1 +
         ContinuousLinearMap.adjoint (DFI_φI kLast) lamK.2) := by
  unfold memoryAdjointRecursion
  have h1 : K - (⟨K - 1, by omega⟩ : Fin (K + 1)).1 = 1 := by simp only; omega
  have h0 : K - (Fin.last K : Fin (K + 1)).1 = 0 := by simp only [Fin.val_last]; omega
  rw [h1, h0]
  simp [memoryAdjointBackward, hK]

/-- Two-step delay-difference backward step (`eqn:newadjiter`) for `1 ≤ m ≤ K - 2`
(indexed by `k : Fin (K - 2)` with `m = k + 1`):
`λ_m = 4 (2 |φ_m|^2 - ñ_m) ∘ φ_m + (D_φ F(φ_m, φ_{m-1}; θ))^* λ_{m+1} +
(D_{φ'} F(φ_{m+1}, φ_m; θ))^* λ_{m+2}`. -/
theorem memoryAdjointRecursion_step {K J : ℕ} (hK : 2 ≤ K)
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (k : Fin (K - 2)) :
    let m : Fin (K + 1) := ⟨k.1 + 1, by omega⟩
    let mNext : Fin (K + 1) := ⟨k.1 + 2, by omega⟩
    let mNext2 : Fin (K + 1) := ⟨k.1 + 3, by omega⟩
    let kCurr : Fin (K - 1) := ⟨k.1, by omega⟩
    let kNext : Fin (K - 1) := ⟨k.1 + 1, by omega⟩
    memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef m =
      let lamNext :=
        memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef mNext
      let lamNext2 :=
        memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef mNext2
      (pointwiseLossGradR ΦR ΦI nRef m +
         ContinuousLinearMap.adjoint (DFR_φR kCurr) lamNext.1 +
         ContinuousLinearMap.adjoint (DFI_φR kCurr) lamNext.2 +
         ContinuousLinearMap.adjoint (DFR_φ'R kNext) lamNext2.1 +
         ContinuousLinearMap.adjoint (DFI_φ'R kNext) lamNext2.2,
       pointwiseLossGradI ΦR ΦI nRef m +
         ContinuousLinearMap.adjoint (DFR_φI kCurr) lamNext.1 +
         ContinuousLinearMap.adjoint (DFI_φI kCurr) lamNext.2 +
         ContinuousLinearMap.adjoint (DFR_φ'I kNext) lamNext2.1 +
         ContinuousLinearMap.adjoint (DFI_φ'I kNext) lamNext2.2) := by
  dsimp only
  unfold memoryAdjointRecursion
  set d := K - (k.1 + 3)
  have hm0 : K - (⟨k.1 + 1, by omega⟩ : Fin (K + 1)).1 = d + 2 := by simp only [d]; omega
  have hm1 : K - (⟨k.1 + 2, by omega⟩ : Fin (K + 1)).1 = d + 1 := by simp only [d]; omega
  have hm2 : K - (⟨k.1 + 3, by omega⟩ : Fin (K + 1)).1 = d := by simp only [d]
  have hd : d + 2 < K := by omega
  have hFinM : (⟨K - (d + 2), by omega⟩ : Fin (K + 1)) = ⟨k.1 + 1, by omega⟩ := by
    ext; dsimp only [d]; omega
  have hFinK : (⟨K - (d + 2) - 1, by omega⟩ : Fin (K - 1)) = ⟨k.1, by omega⟩ := by
    ext; dsimp only [d]; omega
  have hFinKNext : (⟨K - (d + 2), by omega⟩ : Fin (K - 1)) = ⟨k.1 + 1, by omega⟩ := by
    ext; dsimp only [d]; omega
  have hstep : ∀ d' : ℕ, d' + 2 < K →
      memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef (d' + 2) =
      let lamNext :=
        memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef (d' + 1)
      let lamNext2 :=
        memoryAdjointBackward DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef d'
      let m' : Fin (K + 1) := ⟨K - (d' + 2), by omega⟩
      let k' : Fin (K - 1) := ⟨K - (d' + 2) - 1, by omega⟩
      let kNext' : Fin (K - 1) := ⟨K - (d' + 2), by omega⟩
      (pointwiseLossGradR ΦR ΦI nRef m' +
         ContinuousLinearMap.adjoint (DFR_φR k') lamNext.1 +
         ContinuousLinearMap.adjoint (DFI_φR k') lamNext.2 +
         ContinuousLinearMap.adjoint (DFR_φ'R kNext') lamNext2.1 +
         ContinuousLinearMap.adjoint (DFI_φ'R kNext') lamNext2.2,
       pointwiseLossGradI ΦR ΦI nRef m' +
         ContinuousLinearMap.adjoint (DFR_φI k') lamNext.1 +
         ContinuousLinearMap.adjoint (DFI_φI k') lamNext.2 +
         ContinuousLinearMap.adjoint (DFR_φ'I kNext') lamNext2.1 +
         ContinuousLinearMap.adjoint (DFI_φ'I kNext') lamNext2.2) :=
    fun d' hd' ↦ by simp [memoryAdjointBackward, hd']
  rw [hm0, hstep d hd]
  simp only [hm1, hFinM, hFinK, hFinKNext]

private lemma inner_euclidean_eq_sum_mem {J : ℕ} (u v : EuclideanSpace ℝ (Fin (J + 1))) :
    ⟪u, v⟫_ℝ = ∑ j : Fin (J + 1), u.ofLp j * v.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

private lemma hasFDerivAt_congr_deriv_mem {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {f'₁ f'₂ : E →L[𝕜] F} {x : E}
    (h : HasFDerivAt f f'₁ x) (heq : f'₁ = f'₂) : HasFDerivAt f f'₂ x :=
  heq ▸ h

/-- Continuous linear functional representing the directional derivative of `memoryLagrangian`
with respect to `(Φ^R, Φ^I)`. -/
noncomputable def memoryLagrangianStateFDeriv {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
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
  (∑ m : Fin (K + 1),
    ((innerSL ℝ (pointwiseLossGradR ΦR ΦI nRef m)).comp ((ContinuousLinearMap.proj m).comp fst) +
     (innerSL ℝ (pointwiseLossGradI ΦR ΦI nRef m)).comp ((ContinuousLinearMap.proj m).comp snd))) -
  ∑ k : Fin (K - 1),
    ((innerSL ℝ (ΛR (memIdxNext k))).comp
        ((ContinuousLinearMap.proj (memIdxNext k)).comp fst -
         (DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
         (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
         (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd)) +
     (innerSL ℝ (ΛI (memIdxNext k))).comp
        ((ContinuousLinearMap.proj (memIdxNext k)).comp snd -
         (DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
         (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
         (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd)))

@[simp]
theorem memoryLagrangianStateFDeriv_apply {K J : ℕ}
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (δΦR δΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) :
    memoryLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI ΛR ΛI nRef (δΦR, δΦI) =
      (∑ m : Fin (K + 1),
        (⟪pointwiseLossGradR ΦR ΦI nRef m, δΦR m⟫_ℝ +
         ⟪pointwiseLossGradI ΦR ΦI nRef m, δΦI m⟫_ℝ)) -
      ∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k),
            δΦR (memIdxNext k) - DFR_φR k (δΦR (memIdxCurr k)) - DFR_φI k (δΦI (memIdxCurr k)) -
              DFR_φ'R k (δΦR (memIdxPrev k)) - DFR_φ'I k (δΦI (memIdxPrev k))⟫_ℝ +
         ⟪ΛI (memIdxNext k),
            δΦI (memIdxNext k) - DFI_φR k (δΦR (memIdxCurr k)) - DFI_φI k (δΦI (memIdxCurr k)) -
              DFI_φ'R k (δΦR (memIdxPrev k)) - DFI_φ'I k (δΦI (memIdxPrev k))⟫_ℝ) := by
  unfold memoryLagrangianStateFDeriv
  simp only [sub_apply, sum_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply]

/-- Joint Fréchet derivative of `memoryLagrangian` with respect to `(Φ^R, Φ^I)`. -/
theorem hasFDerivAt_memoryLagrangian_state {K J : ℕ} {Θ : Type*}
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) →
      EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → Θ →
      EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (θ : Θ)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hFR : ∀ k : Fin (K - 1),
      HasFDerivAt
        (fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ↦
          FR q.1.1 q.1.2 q.2.1 q.2.2 θ)
        (((DFR_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFR_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) +
         ((DFR_φ'R k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFR_φ'I k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))))
        ((ΦR (memIdxCurr k), ΦI (memIdxCurr k)), (ΦR (memIdxPrev k), ΦI (memIdxPrev k))))
    (hFI : ∀ k : Fin (K - 1),
      HasFDerivAt
        (fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ↦
          FI q.1.1 q.1.2 q.2.1 q.2.2 θ)
        (((DFI_φR k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFI_φI k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) +
         ((DFI_φ'R k).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
          (DFI_φ'I k).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.snd ℝ
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))))
        ((ΦR (memIdxCurr k), ΦI (memIdxCurr k)), (ΦR (memIdxPrev k), ΦI (memIdxPrev k)))) :
    HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        memoryLagrangian FR FI p.1 p.2 ΛR ΛI θ nRef)
      (memoryLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI ΛR ΛI nRef)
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
      (∑ m : Fin (K + 1),
        ((innerSL ℝ (pointwiseLossGradR ΦR ΦI nRef m)).comp
            ((ContinuousLinearMap.proj m).comp fst) +
         (innerSL ℝ (pointwiseLossGradI ΦR ΦI nRef m)).comp
            ((ContinuousLinearMap.proj m).comp snd)))
      (ΦR, ΦI) := by
    refine hasFDerivAt_congr_deriv_mem (hasFDerivAt_discreteDensityLoss ΦR ΦI nRef)
      (ContinuousLinearMap.ext fun ⟨δΦR, δΦI⟩ ↦ ?_)
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      innerSL_apply_apply, smul_eq_mul, fst, snd]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_euclidean_eq_sum_mem, inner_euclidean_eq_sum_mem, ← Finset.sum_add_distrib]
    rfl
  have hCon : HasFDerivAt
      (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
          (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
        ∑ k : Fin (K - 1),
          (⟪ΛR (memIdxNext k),
              p.1 (memIdxNext k) -
                FR (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
                  (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ⟫_ℝ +
           ⟪ΛI (memIdxNext k),
              p.2 (memIdxNext k) -
                FI (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
                  (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ⟫_ℝ))
      (∑ k : Fin (K - 1),
        ((innerSL ℝ (ΛR (memIdxNext k))).comp
            ((ContinuousLinearMap.proj (memIdxNext k)).comp fst -
             (DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
             (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
             (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
             (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd)) +
         (innerSL ℝ (ΛI (memIdxNext k))).comp
            ((ContinuousLinearMap.proj (memIdxNext k)).comp snd -
             (DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
             (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
             (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
             (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))))
      (ΦR, ΦI) := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    let quadMap :=
      (((ContinuousLinearMap.proj (memIdxCurr k)).comp fst).prod
        ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd)).prod
      (((ContinuousLinearMap.proj (memIdxPrev k)).comp fst).prod
        ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))
    have hFR_comp : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          FR (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
            (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ)
        ((DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) +
         (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) +
         (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) +
         (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv_mem
        (HasFDerivAt.comp
          (g := fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ↦
            FR q.1.1 q.1.2 q.2.1 q.2.2 θ)
          (ΦR, ΦI) (hFR k) quadMap.hasFDerivAt)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [quadMap, add_assoc]
    have hFI_comp : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          FI (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
            (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ)
        ((DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) +
         (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) +
         (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) +
         (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv_mem
        (HasFDerivAt.comp
          (g := fun q : (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ↦
            FI q.1.1 q.1.2 q.2.1 q.2.2 θ)
          (ΦR, ΦI) (hFI k) quadMap.hasFDerivAt)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [quadMap, add_assoc]
    have hDiffR : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          p.1 (memIdxNext k) -
            FR (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
              (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ)
        ((ContinuousLinearMap.proj (memIdxNext k)).comp fst -
         (DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
         (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
         (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv_mem
        (((ContinuousLinearMap.proj (memIdxNext k)).comp fst).hasFDerivAt.sub hFR_comp)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [sub_sub]
    have hDiffI : HasFDerivAt
        (fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
            (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦
          p.2 (memIdxNext k) -
            FI (p.1 (memIdxCurr k)) (p.2 (memIdxCurr k))
              (p.1 (memIdxPrev k)) (p.2 (memIdxPrev k)) θ)
        ((ContinuousLinearMap.proj (memIdxNext k)).comp snd -
         (DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp fst) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp snd) -
         (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp fst) -
         (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp snd))
        (ΦR, ΦI) := by
      refine hasFDerivAt_congr_deriv_mem
        (((ContinuousLinearMap.proj (memIdxNext k)).comp snd).hasFDerivAt.sub hFI_comp)
        (ContinuousLinearMap.ext fun v ↦ ?_)
      simp [sub_sub]
    exact ((innerSL ℝ (ΛR (memIdxNext k))).hasFDerivAt.comp (ΦR, ΦI) hDiffR).add
      ((innerSL ℝ (ΛI (memIdxNext k))).hasFDerivAt.comp (ΦR, ΦI) hDiffI)
  exact hLoss.sub hCon

private lemma sum_fin_reindex {n m : ℕ} (h : n = m) (g : Fin m → ℝ) :
    ∑ i : Fin n, g ⟨i.1, by omega⟩ = ∑ j : Fin m, g j :=
  Finset.sum_bij (fun (i : Fin n) _ ↦ (⟨i.1, by omega⟩ : Fin m))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ hEq ↦ Fin.ext (Fin.mk.inj hEq))
    (fun j _ ↦ ⟨⟨j.1, by omega⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_fin_K_plus_1_of_zero01 {K : ℕ} (hK : 2 ≤ K) (f : Fin (K + 1) → ℝ)
    (hf0 : f ⟨0, by omega⟩ = 0) :
    ∑ m : Fin (K + 1), f m =
      (∑ k : Fin (K - 2), f ⟨k.1 + 1, by omega⟩) +
      f ⟨K - 1, by omega⟩ + f (Fin.last K) := by
  rw [Fin.sum_univ_castSucc f]
  have h2 : ∑ i : Fin K, f i.castSucc =
      (∑ k : Fin (K - 1), f ⟨k.1, by omega⟩) + f ⟨K - 1, by omega⟩ := by
    have hsum := Fin.sum_univ_castSucc (fun j : Fin ((K - 1) + 1) ↦ f ⟨j.1, by omega⟩)
    have hleft : (∑ i : Fin K, f i.castSucc) =
        ∑ j : Fin ((K - 1) + 1), f ⟨j.1, by omega⟩ :=
      sum_fin_reindex (n := K) (m := (K - 1) + 1) (by omega)
        (fun j : Fin ((K - 1) + 1) ↦ f ⟨j.1, by omega⟩)
    rw [hleft, hsum]
    rfl
  have h3 : ∑ k : Fin (K - 1), f ⟨k.1, by omega⟩ =
      f ⟨0, by omega⟩ + ∑ k : Fin (K - 2), f ⟨k.1 + 1, by omega⟩ := by
    have hsum := Fin.sum_univ_succ (fun j : Fin ((K - 2) + 1) ↦ f ⟨j.1, by omega⟩)
    have hleft := sum_fin_reindex (n := K - 1) (m := (K - 2) + 1) (by omega)
      (fun j : Fin ((K - 2) + 1) ↦ f ⟨j.1, by omega⟩)
    rw [hleft, hsum]
    rfl
  rw [h2, h3, hf0, zero_add]

private lemma sum_memIdxNext_eq {K : ℕ} (hK : 2 ≤ K) (f : Fin (K + 1) → ℝ)
    (hf1 : f ⟨1, by omega⟩ = 0) :
    ∑ k : Fin (K - 1), f (memIdxNext k) =
      (∑ k : Fin (K - 2), f ⟨k.1 + 1, by omega⟩) +
      f ⟨K - 1, by omega⟩ + f (Fin.last K) := by
  have hsplit : ∑ k : Fin (K - 1), f (memIdxNext k) =
      (∑ k : Fin (K - 2), f ⟨k.1 + 2, by omega⟩) + f (Fin.last K) := by
    have hsum := Fin.sum_univ_castSucc
      (fun j : Fin ((K - 2) + 1) ↦ f ⟨j.1 + 2, by omega⟩)
    have hleft : (∑ k : Fin (K - 1), f (memIdxNext k)) =
        ∑ j : Fin ((K - 2) + 1), f ⟨j.1 + 2, by omega⟩ :=
      sum_fin_reindex (n := K - 1) (m := (K - 2) + 1) (by omega)
        (fun j : Fin ((K - 2) + 1) ↦ f ⟨j.1 + 2, by omega⟩)
    have hlast : (⟨(Fin.last (K - 2) : Fin ((K - 2) + 1)).1 + 2, by omega⟩ : Fin (K + 1)) =
        Fin.last K := by ext; simp [Fin.last]; omega
    rw [hleft, hsum, hlast]
    rfl
  rw [hsplit]
  by_cases hK2 : K = 2
  · have h1eq : (⟨K - 1, by omega⟩ : Fin (K + 1)) = ⟨1, by omega⟩ := by ext; simp; omega
    have hEmpty1 : (∑ k : Fin (K - 2), f ⟨k.1 + 2, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.2
      omega
    have hEmpty2 : (∑ k : Fin (K - 2), f ⟨k.1 + 1, by omega⟩) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hk := k.2
      omega
    rw [hEmpty1, hEmpty2, h1eq, hf1]
    ring
  · have hK3 : 3 ≤ K := by omega
    have hsucc := Fin.sum_univ_succ
      (fun j : Fin ((K - 3) + 1) ↦ f ⟨j.1 + 1, by omega⟩)
    have hcast := Fin.sum_univ_castSucc
      (fun j : Fin ((K - 3) + 1) ↦ f ⟨j.1 + 2, by omega⟩)
    have hL := sum_fin_reindex (n := K - 2) (m := (K - 3) + 1) (by omega)
      (fun j : Fin ((K - 3) + 1) ↦ f ⟨j.1 + 2, by omega⟩)
    have hR := sum_fin_reindex (n := K - 2) (m := (K - 3) + 1) (by omega)
      (fun j : Fin ((K - 3) + 1) ↦ f ⟨j.1 + 1, by omega⟩)
    have h0' : (⟨(0 : Fin ((K - 3) + 1)).1 + 1, by omega⟩ : Fin (K + 1)) = ⟨1, by omega⟩ := rfl
    have hlast : (⟨(Fin.last (K - 3) : Fin ((K - 3) + 1)).1 + 2, by omega⟩ : Fin (K + 1)) =
        ⟨K - 1, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_last]
      omega
    have hSuccBody : (∑ j : Fin (K - 3), f ⟨j.succ.1 + 1, by omega⟩) =
        ∑ j : Fin (K - 3), f ⟨j.castSucc.1 + 2, by omega⟩ := rfl
    rw [h0', hf1, zero_add, hSuccBody] at hsucc
    rw [hlast] at hcast
    rw [hL, hR, hcast, hsucc]

private lemma sum_memIdxCurr_split {K : ℕ} (hK : 2 ≤ K) (g : Fin (K - 1) → ℝ) :
    ∑ k : Fin (K - 1), g k =
      (∑ k : Fin (K - 2), g ⟨k.1, by omega⟩) + g ⟨K - 2, by omega⟩ := by
  have hsum := Fin.sum_univ_castSucc (fun j : Fin ((K - 2) + 1) ↦ g ⟨j.1, by omega⟩)
  have hleft := sum_fin_reindex (n := K - 1) (m := (K - 2) + 1) (by omega)
    (fun j : Fin ((K - 2) + 1) ↦ g ⟨j.1, by omega⟩)
  have hlast : (⟨(Fin.last (K - 2) : Fin ((K - 2) + 1)).1, by omega⟩ : Fin (K - 1)) =
      ⟨K - 2, by omega⟩ := by ext; simp [Fin.last]
  rw [hleft, hsum, hlast]
  rfl

private lemma sum_memIdxPrev_split {K : ℕ} (hK : 2 ≤ K) (g : Fin (K - 1) → ℝ)
    (hg0 : g ⟨0, by omega⟩ = 0) :
    ∑ k : Fin (K - 1), g k = ∑ k : Fin (K - 2), g ⟨k.1 + 1, by omega⟩ := by
  have hsum := Fin.sum_univ_succ (fun j : Fin ((K - 2) + 1) ↦ g ⟨j.1, by omega⟩)
  have hleft := sum_fin_reindex (n := K - 1) (m := (K - 2) + 1) (by omega)
    (fun j : Fin ((K - 2) + 1) ↦ g ⟨j.1, by omega⟩)
  have h0' : (⟨(0 : Fin ((K - 2) + 1)).1, by omega⟩ : Fin (K - 1)) = ⟨0, by omega⟩ := rfl
  rw [hleft, hsum, h0', hg0, zero_add]
  rfl

/-- Two-step memory Lagrangian stationarity: if `(Λ^R, Λ^I)` solves `memoryAdjointRecursion`
for `1 ≤ m ≤ K` (`K ≥ 2`), then `memoryLagrangianStateFDeriv` vanishes on all variations
`(δΦ^R, δΦ^I)` with `δφ_0 = δφ_1 = 0`. -/
theorem memoryAdjoint_stationarity {K J : ℕ} (hK : 2 ≤ K)
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hAdj : ∀ m : Fin (K + 1), 1 ≤ m.1 →
      (ΛR m, ΛI m) =
        memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          ΦR ΦI nRef m)
    (δΦR δΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (h0R : δΦR ⟨0, by omega⟩ = 0) (h0I : δΦI ⟨0, by omega⟩ = 0)
    (h1R : δΦR ⟨1, by omega⟩ = 0) (h1I : δΦI ⟨1, by omega⟩ = 0) :
    memoryLagrangianStateFDeriv DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
      ΦR ΦI ΛR ΛI nRef (δΦR, δΦI) = 0 := by
  rw [memoryLagrangianStateFDeriv_apply]
  have h0R' : δΦR 0 = 0 := h0R
  have h0I' : δΦI 0 = 0 := h0I
  have hLossSplit := sum_fin_K_plus_1_of_zero01 hK
    (fun m ↦ ⟪pointwiseLossGradR ΦR ΦI nRef m, δΦR m⟫_ℝ +
             ⟪pointwiseLossGradI ΦR ΦI nRef m, δΦI m⟫_ℝ)
    (by simp [h0R', h0I'])
  have hAdjExpand :
      (∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k),
            δΦR (memIdxNext k) - DFR_φR k (δΦR (memIdxCurr k)) - DFR_φI k (δΦI (memIdxCurr k)) -
              DFR_φ'R k (δΦR (memIdxPrev k)) - DFR_φ'I k (δΦI (memIdxPrev k))⟫_ℝ +
         ⟪ΛI (memIdxNext k),
            δΦI (memIdxNext k) - DFI_φR k (δΦR (memIdxCurr k)) - DFI_φI k (δΦI (memIdxCurr k)) -
              DFI_φ'R k (δΦR (memIdxPrev k)) - DFI_φ'I k (δΦI (memIdxPrev k))⟫_ℝ)) =
      (∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k), δΦR (memIdxNext k)⟫_ℝ + ⟪ΛI (memIdxNext k), δΦI (memIdxNext k)⟫_ℝ)) -
      (∑ k : Fin (K - 1),
        (⟪ContinuousLinearMap.adjoint (DFR_φR k) (ΛR (memIdxNext k)) +
            ContinuousLinearMap.adjoint (DFI_φR k) (ΛI (memIdxNext k)),
          δΦR (memIdxCurr k)⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFR_φI k) (ΛR (memIdxNext k)) +
            ContinuousLinearMap.adjoint (DFI_φI k) (ΛI (memIdxNext k)),
          δΦI (memIdxCurr k)⟫_ℝ)) -
      (∑ k : Fin (K - 1),
        (⟪ContinuousLinearMap.adjoint (DFR_φ'R k) (ΛR (memIdxNext k)) +
            ContinuousLinearMap.adjoint (DFI_φ'R k) (ΛI (memIdxNext k)),
          δΦR (memIdxPrev k)⟫_ℝ +
         ⟪ContinuousLinearMap.adjoint (DFR_φ'I k) (ΛR (memIdxNext k)) +
            ContinuousLinearMap.adjoint (DFI_φ'I k) (ΛI (memIdxNext k)),
          δΦI (memIdxPrev k)⟫_ℝ)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sub_right, inner_add_left,
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φR k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φR k),
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φI k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φI k),
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φ'R k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φ'R k),
      ← ContinuousLinearMap.adjoint_inner_left (DFR_φ'I k),
      ← ContinuousLinearMap.adjoint_inner_left (DFI_φ'I k)]
    ring
  have hNextSplit := sum_memIdxNext_eq hK
    (fun m ↦ ⟪ΛR m, δΦR m⟫_ℝ + ⟪ΛI m, δΦI m⟫_ℝ) (by simp [h1R, h1I])
  have hCurrSplit := sum_memIdxCurr_split hK
    (fun k ↦
      ⟪ContinuousLinearMap.adjoint (DFR_φR k) (ΛR (memIdxNext k)) +
          ContinuousLinearMap.adjoint (DFI_φR k) (ΛI (memIdxNext k)),
        δΦR (memIdxCurr k)⟫_ℝ +
       ⟪ContinuousLinearMap.adjoint (DFR_φI k) (ΛR (memIdxNext k)) +
          ContinuousLinearMap.adjoint (DFI_φI k) (ΛI (memIdxNext k)),
        δΦI (memIdxCurr k)⟫_ℝ)
  have hPrevSplit := sum_memIdxPrev_split hK
    (fun k ↦
      ⟪ContinuousLinearMap.adjoint (DFR_φ'R k) (ΛR (memIdxNext k)) +
          ContinuousLinearMap.adjoint (DFI_φ'R k) (ΛI (memIdxNext k)),
        δΦR (memIdxPrev k)⟫_ℝ +
       ⟪ContinuousLinearMap.adjoint (DFR_φ'I k) (ΛR (memIdxNext k)) +
          ContinuousLinearMap.adjoint (DFI_φ'I k) (ΛI (memIdxNext k)),
        δΦI (memIdxPrev k)⟫_ℝ)
    (by
      have hp0 : memIdxPrev (⟨0, by omega⟩ : Fin (K - 1)) = ⟨0, by omega⟩ := rfl
      rw [hp0, h0R, h0I]
      simp)
  have hStepZero : ∀ k : Fin (K - 2),
      let m : Fin (K + 1) := ⟨k.1 + 1, by omega⟩
      let kCurr : Fin (K - 1) := ⟨k.1, by omega⟩
      let kNext : Fin (K - 1) := ⟨k.1 + 1, by omega⟩
      (⟪pointwiseLossGradR ΦR ΦI nRef m, δΦR m⟫_ℝ +
       ⟪pointwiseLossGradI ΦR ΦI nRef m, δΦI m⟫_ℝ) -
      (⟪ΛR m, δΦR m⟫_ℝ + ⟪ΛI m, δΦI m⟫_ℝ) +
      (⟪ContinuousLinearMap.adjoint (DFR_φR kCurr) (ΛR (memIdxNext kCurr)) +
          ContinuousLinearMap.adjoint (DFI_φR kCurr) (ΛI (memIdxNext kCurr)),
        δΦR (memIdxCurr kCurr)⟫_ℝ +
       ⟪ContinuousLinearMap.adjoint (DFR_φI kCurr) (ΛR (memIdxNext kCurr)) +
          ContinuousLinearMap.adjoint (DFI_φI kCurr) (ΛI (memIdxNext kCurr)),
        δΦI (memIdxCurr kCurr)⟫_ℝ) +
      (⟪ContinuousLinearMap.adjoint (DFR_φ'R kNext) (ΛR (memIdxNext kNext)) +
          ContinuousLinearMap.adjoint (DFI_φ'R kNext) (ΛI (memIdxNext kNext)),
        δΦR (memIdxPrev kNext)⟫_ℝ +
       ⟪ContinuousLinearMap.adjoint (DFR_φ'I kNext) (ΛR (memIdxNext kNext)) +
          ContinuousLinearMap.adjoint (DFI_φ'I kNext) (ΛI (memIdxNext kNext)),
        δΦI (memIdxPrev kNext)⟫_ℝ) = 0 := by
    intro k
    dsimp only
    let m : Fin (K + 1) := ⟨k.1 + 1, by omega⟩
    let mNext : Fin (K + 1) := ⟨k.1 + 2, by omega⟩
    let mNext2 : Fin (K + 1) := ⟨k.1 + 3, by omega⟩
    let kCurr : Fin (K - 1) := ⟨k.1, by omega⟩
    let kNext : Fin (K - 1) := ⟨k.1 + 1, by omega⟩
    have hmEq1 : memIdxCurr kCurr = m := rfl
    have hmEq2 : memIdxPrev kNext = m := rfl
    have hmEq3 : memIdxNext kCurr = mNext := rfl
    have hmEq4 : memIdxNext kNext = mNext2 := rfl
    have hM := hAdj m (by simp [m])
    have hMN1 := hAdj mNext (by simp [mNext])
    have hMN2 := hAdj mNext2 (by simp [mNext2])
    rw [memoryAdjointRecursion_step hK] at hM
    dsimp only at hM
    have hN1R : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef mNext).1 = ΛR mNext := (congrArg Prod.fst hMN1).symm
    have hN1I : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef mNext).2 = ΛI mNext := (congrArg Prod.snd hMN1).symm
    have hN2R : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef mNext2).1 = ΛR mNext2 := (congrArg Prod.fst hMN2).symm
    have hN2I : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef mNext2).2 = ΛI mNext2 := (congrArg Prod.snd hMN2).symm
    have hLR : ΛR m =
        pointwiseLossGradR ΦR ΦI nRef m +
          ContinuousLinearMap.adjoint (DFR_φR kCurr) (ΛR mNext) +
          ContinuousLinearMap.adjoint (DFI_φR kCurr) (ΛI mNext) +
          ContinuousLinearMap.adjoint (DFR_φ'R kNext) (ΛR mNext2) +
          ContinuousLinearMap.adjoint (DFI_φ'R kNext) (ΛI mNext2) := by
      have h1 := congrArg Prod.fst hM
      dsimp only at h1
      rw [hN1R, hN1I, hN2R, hN2I] at h1
      exact h1
    have hLI : ΛI m =
        pointwiseLossGradI ΦR ΦI nRef m +
          ContinuousLinearMap.adjoint (DFR_φI kCurr) (ΛR mNext) +
          ContinuousLinearMap.adjoint (DFI_φI kCurr) (ΛI mNext) +
          ContinuousLinearMap.adjoint (DFR_φ'I kNext) (ΛR mNext2) +
          ContinuousLinearMap.adjoint (DFI_φ'I kNext) (ΛI mNext2) := by
      have h2 := congrArg Prod.snd hM
      dsimp only at h2
      rw [hN1R, hN1I, hN2R, hN2I] at h2
      exact h2
    rw [hmEq1, hmEq2, hmEq3, hmEq4, hLR, hLI]
    simp only [inner_add_left]
    ring
  have hPenZero :
      (⟪pointwiseLossGradR ΦR ΦI nRef ⟨K - 1, by omega⟩, δΦR ⟨K - 1, by omega⟩⟫_ℝ +
       ⟪pointwiseLossGradI ΦR ΦI nRef ⟨K - 1, by omega⟩, δΦI ⟨K - 1, by omega⟩⟫_ℝ) -
      (⟪ΛR ⟨K - 1, by omega⟩, δΦR ⟨K - 1, by omega⟩⟫_ℝ +
       ⟪ΛI ⟨K - 1, by omega⟩, δΦI ⟨K - 1, by omega⟩⟫_ℝ) +
      (⟪ContinuousLinearMap.adjoint (DFR_φR ⟨K - 2, by omega⟩)
            (ΛR (memIdxNext ⟨K - 2, by omega⟩)) +
          ContinuousLinearMap.adjoint (DFI_φR ⟨K - 2, by omega⟩)
            (ΛI (memIdxNext ⟨K - 2, by omega⟩)),
        δΦR (memIdxCurr ⟨K - 2, by omega⟩)⟫_ℝ +
       ⟪ContinuousLinearMap.adjoint (DFR_φI ⟨K - 2, by omega⟩)
            (ΛR (memIdxNext ⟨K - 2, by omega⟩)) +
          ContinuousLinearMap.adjoint (DFI_φI ⟨K - 2, by omega⟩)
            (ΛI (memIdxNext ⟨K - 2, by omega⟩)),
        δΦI (memIdxCurr ⟨K - 2, by omega⟩)⟫_ℝ) = 0 := by
    let kLast : Fin (K - 1) := ⟨K - 2, by omega⟩
    let mLast : Fin (K + 1) := ⟨K - 1, by omega⟩
    have hcEq : memIdxCurr kLast = mLast := by ext; simp [kLast, mLast]; omega
    have hnEq : memIdxNext kLast = Fin.last K := by
      ext; simp [kLast, Fin.last]; omega
    have hML := hAdj mLast (by simp [mLast]; omega)
    have hMK := hAdj (Fin.last K) (by simp; omega)
    rw [memoryAdjointRecursion_penultimate hK] at hML
    dsimp only at hML
    have hKR : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef (Fin.last K)).1 = ΛR (Fin.last K) := (congrArg Prod.fst hMK).symm
    have hKI : (memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
        ΦR ΦI nRef (Fin.last K)).2 = ΛI (Fin.last K) := (congrArg Prod.snd hMK).symm
    have hLR : ΛR mLast =
        pointwiseLossGradR ΦR ΦI nRef mLast +
          ContinuousLinearMap.adjoint (DFR_φR kLast) (ΛR (Fin.last K)) +
          ContinuousLinearMap.adjoint (DFI_φR kLast) (ΛI (Fin.last K)) := by
      have h1 := congrArg Prod.fst hML
      dsimp only at h1
      rw [hKR, hKI] at h1
      exact h1
    have hLI : ΛI mLast =
        pointwiseLossGradI ΦR ΦI nRef mLast +
          ContinuousLinearMap.adjoint (DFR_φI kLast) (ΛR (Fin.last K)) +
          ContinuousLinearMap.adjoint (DFI_φI kLast) (ΛI (Fin.last K)) := by
      have h2 := congrArg Prod.snd hML
      dsimp only at h2
      rw [hKR, hKI] at h2
      exact h2
    rw [hcEq, hnEq, hLR, hLI]
    simp only [inner_add_left]
    ring
  have hLastZero :
      (⟪pointwiseLossGradR ΦR ΦI nRef (Fin.last K), δΦR (Fin.last K)⟫_ℝ +
       ⟪pointwiseLossGradI ΦR ΦI nRef (Fin.last K), δΦI (Fin.last K)⟫_ℝ) -
      (⟪ΛR (Fin.last K), δΦR (Fin.last K)⟫_ℝ +
       ⟪ΛI (Fin.last K), δΦI (Fin.last K)⟫_ℝ) = 0 := by
    have hMK := hAdj (Fin.last K) (by simp; omega)
    rw [memoryAdjointRecursion_terminal] at hMK
    have hKR : ΛR (Fin.last K) = pointwiseLossGradR ΦR ΦI nRef (Fin.last K) :=
      congrArg Prod.fst hMK
    have hKI : ΛI (Fin.last K) = pointwiseLossGradI ΦR ΦI nRef (Fin.last K) :=
      congrArg Prod.snd hMK
    simp [hKR, hKI]
  have hSumZero : ∑ k : Fin (K - 2),
      ((⟪pointwiseLossGradR ΦR ΦI nRef ⟨k.1 + 1, by omega⟩, δΦR ⟨k.1 + 1, by omega⟩⟫_ℝ +
        ⟪pointwiseLossGradI ΦR ΦI nRef ⟨k.1 + 1, by omega⟩, δΦI ⟨k.1 + 1, by omega⟩⟫_ℝ) -
       (⟪ΛR ⟨k.1 + 1, by omega⟩, δΦR ⟨k.1 + 1, by omega⟩⟫_ℝ +
        ⟪ΛI ⟨k.1 + 1, by omega⟩, δΦI ⟨k.1 + 1, by omega⟩⟫_ℝ) +
       (⟪ContinuousLinearMap.adjoint (DFR_φR ⟨k.1, by omega⟩)
             (ΛR (memIdxNext ⟨k.1, by omega⟩)) +
           ContinuousLinearMap.adjoint (DFI_φR ⟨k.1, by omega⟩)
             (ΛI (memIdxNext ⟨k.1, by omega⟩)),
         δΦR (memIdxCurr ⟨k.1, by omega⟩)⟫_ℝ +
        ⟪ContinuousLinearMap.adjoint (DFR_φI ⟨k.1, by omega⟩)
             (ΛR (memIdxNext ⟨k.1, by omega⟩)) +
           ContinuousLinearMap.adjoint (DFI_φI ⟨k.1, by omega⟩)
             (ΛI (memIdxNext ⟨k.1, by omega⟩)),
         δΦI (memIdxCurr ⟨k.1, by omega⟩)⟫_ℝ) +
       (⟪ContinuousLinearMap.adjoint (DFR_φ'R ⟨k.1 + 1, by omega⟩)
             (ΛR (memIdxNext ⟨k.1 + 1, by omega⟩)) +
           ContinuousLinearMap.adjoint (DFI_φ'R ⟨k.1 + 1, by omega⟩)
             (ΛI (memIdxNext ⟨k.1 + 1, by omega⟩)),
         δΦR (memIdxPrev ⟨k.1 + 1, by omega⟩)⟫_ℝ +
        ⟪ContinuousLinearMap.adjoint (DFR_φ'I ⟨k.1 + 1, by omega⟩)
             (ΛR (memIdxNext ⟨k.1 + 1, by omega⟩)) +
           ContinuousLinearMap.adjoint (DFI_φ'I ⟨k.1 + 1, by omega⟩)
             (ΛI (memIdxNext ⟨k.1 + 1, by omega⟩)),
         δΦI (memIdxPrev ⟨k.1 + 1, by omega⟩)⟫_ℝ)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ hStepZero k
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hSumZero
  linarith [hLossSplit, hAdjExpand, hNextSplit, hCurrSplit, hPrevSplit,
    hSumZero, hPenZero, hLastZero]

/-- Parameter-gradient formula (`eqn:nablatheta`, lines 208–210): along any differentiable
forward trajectory `(Φ^R(θ), Φ^I(θ))` with fixed initial states `φ_0, φ_1` and dynamics
`φ_{k+1}(θ) = F_{Δt}(φ_k(θ), φ_{k-1}(θ); θ)` for `1 ≤ k ≤ K - 1` (`K ≥ 2`), the directional
derivative of `θ ↦ discreteDensityLoss (Φ^R θ) (Φ^I θ) nRef` at `θ` in direction `δθ` is
`∑_{k=1}^{K-1} (⟪λ_{k+1}^R, D_θ F^R(φ_k, φ_{k-1}; θ)(δθ)⟫ +
⟪λ_{k+1}^I, D_θ F^I(φ_k, φ_{k-1}; θ)(δθ)⟫)`. -/
theorem hasFDerivAt_memoryReducedLoss {K J : ℕ} {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] (hK : 2 ≤ K)
    (FR FI : EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) →
      EuclideanSpace ℝ (Fin (J + 1)) → EuclideanSpace ℝ (Fin (J + 1)) → Θ →
      EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I :
      Fin (K - 1) → EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (DFR_θ DFI_θ :
      Fin (K - 1) → Θ →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Θ → Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (DΦR DΦI : Θ →L[ℝ] (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))))
    (φ0R φ0I φ1R φ1I : EuclideanSpace ℝ (Fin (J + 1)))
    (ΛR ΛI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (θ : Θ)
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ)
    (hInit0R : ∀ θ', ΦR θ' ⟨0, by omega⟩ = φ0R)
    (hInit0I : ∀ θ', ΦI θ' ⟨0, by omega⟩ = φ0I)
    (hInit1R : ∀ θ', ΦR θ' ⟨1, by omega⟩ = φ1R)
    (hInit1I : ∀ θ', ΦI θ' ⟨1, by omega⟩ = φ1I)
    (hDynR : ∀ θ' (k : Fin (K - 1)),
      ΦR θ' (memIdxNext k) =
        FR (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
          (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
    (hDynI : ∀ θ' (k : Fin (K - 1)),
      ΦI θ' (memIdxNext k) =
        FI (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
          (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
    (hΦR : HasFDerivAt ΦR DΦR θ)
    (hΦI : HasFDerivAt ΦI DΦI θ)
    (hFR : ∀ k : Fin (K - 1),
      HasFDerivAt
        (fun q : ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) × Θ ↦
          FR q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
        ((((DFR_φR k).comp
              (ContinuousLinearMap.fst ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
            (DFR_φI k).comp
              (ContinuousLinearMap.snd ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) +
           ((DFR_φ'R k).comp
              (ContinuousLinearMap.fst ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
            (DFR_φ'I k).comp
              (ContinuousLinearMap.snd ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) Θ) +
         (DFR_θ k).comp
          (ContinuousLinearMap.snd ℝ
            ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) Θ))
        (((ΦR θ (memIdxCurr k), ΦI θ (memIdxCurr k)),
          (ΦR θ (memIdxPrev k), ΦI θ (memIdxPrev k))), θ))
    (hFI : ∀ k : Fin (K - 1),
      HasFDerivAt
        (fun q : ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
            (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) × Θ ↦
          FI q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2)
        ((((DFI_φR k).comp
              (ContinuousLinearMap.fst ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
            (DFI_φI k).comp
              (ContinuousLinearMap.snd ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
            (ContinuousLinearMap.fst ℝ
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) +
           ((DFI_φ'R k).comp
              (ContinuousLinearMap.fst ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1)))) +
            (DFI_φ'I k).comp
              (ContinuousLinearMap.snd ℝ
                (EuclideanSpace ℝ (Fin (J + 1))) (EuclideanSpace ℝ (Fin (J + 1))))).comp
            (ContinuousLinearMap.snd ℝ
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))))).comp
          (ContinuousLinearMap.fst ℝ
            ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) Θ) +
         (DFI_θ k).comp
          (ContinuousLinearMap.snd ℝ
            ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
              (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) Θ))
        (((ΦR θ (memIdxCurr k), ΦI θ (memIdxCurr k)),
          (ΦR θ (memIdxPrev k), ΦI θ (memIdxPrev k))), θ))
    (hAdj : ∀ m : Fin (K + 1), 1 ≤ m.1 →
      (ΛR m, ΛI m) =
        memoryAdjointRecursion DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
          (ΦR θ) (ΦI θ) nRef m) :
    HasFDerivAt
      (fun θ' : Θ ↦ discreteDensityLoss (ΦR θ') (ΦI θ') nRef)
      (∑ k : Fin (K - 1),
        ((innerSL ℝ (ΛR (memIdxNext k))).comp (DFR_θ k) +
         (innerSL ℝ (ΛI (memIdxNext k))).comp (DFI_θ k)))
      θ := by
  have hLagEq :
      (fun θ' : Θ ↦ discreteDensityLoss (ΦR θ') (ΦI θ') nRef) =
      (fun θ' : Θ ↦ memoryLagrangian FR FI (ΦR θ') (ΦI θ') ΛR ΛI θ' nRef) := by
    ext θ'
    rw [memoryLagrangian_def]
    simp [hDynR θ', hDynI θ']
  rw [hLagEq]
  have hΦR_at : ∀ m : Fin (K + 1),
      HasFDerivAt (fun θ' : Θ ↦ ΦR θ' m) ((ContinuousLinearMap.proj m).comp DΦR) θ := by
    intro m
    let projM : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (J + 1)) := ContinuousLinearMap.proj m
    exact projM.hasFDerivAt.comp θ hΦR
  have hΦI_at : ∀ m : Fin (K + 1),
      HasFDerivAt (fun θ' : Θ ↦ ΦI θ' m) ((ContinuousLinearMap.proj m).comp DΦI) θ := by
    intro m
    let projM : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) →L[ℝ]
        EuclideanSpace ℝ (Fin (J + 1)) := ContinuousLinearMap.proj m
    exact projM.hasFDerivAt.comp θ hΦI
  have hDΦR0 : ∀ δθ : Θ, DΦR δθ ⟨0, by omega⟩ = 0 := by
    intro δθ
    have hc := hΦR_at ⟨0, by omega⟩
    have hc' : HasFDerivAt (fun _ : Θ ↦ φ0R) 0 θ := hasFDerivAt_const (𝕜 := ℝ) φ0R θ
    have hEqFun : (fun θ' : Θ ↦ ΦR θ' ⟨0, by omega⟩) = (fun _ ↦ φ0R) := funext hInit0R
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δθ
  have hDΦI0 : ∀ δθ : Θ, DΦI δθ ⟨0, by omega⟩ = 0 := by
    intro δθ
    have hc := hΦI_at ⟨0, by omega⟩
    have hc' : HasFDerivAt (fun _ : Θ ↦ φ0I) 0 θ := hasFDerivAt_const (𝕜 := ℝ) φ0I θ
    have hEqFun : (fun θ' : Θ ↦ ΦI θ' ⟨0, by omega⟩) = (fun _ ↦ φ0I) := funext hInit0I
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δθ
  have hDΦR1 : ∀ δθ : Θ, DΦR δθ ⟨1, by omega⟩ = 0 := by
    intro δθ
    have hc := hΦR_at ⟨1, by omega⟩
    have hc' : HasFDerivAt (fun _ : Θ ↦ φ1R) 0 θ := hasFDerivAt_const (𝕜 := ℝ) φ1R θ
    have hEqFun : (fun θ' : Θ ↦ ΦR θ' ⟨1, by omega⟩) = (fun _ ↦ φ1R) := funext hInit1R
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δθ
  have hDΦI1 : ∀ δθ : Θ, DΦI δθ ⟨1, by omega⟩ = 0 := by
    intro δθ
    have hc := hΦI_at ⟨1, by omega⟩
    have hc' : HasFDerivAt (fun _ : Θ ↦ φ1I) 0 θ := hasFDerivAt_const (𝕜 := ℝ) φ1I θ
    have hEqFun : (fun θ' : Θ ↦ ΦI θ' ⟨1, by omega⟩) = (fun _ ↦ φ1I) := funext hInit1I
    rw [hEqFun] at hc
    exact DFunLike.congr_fun (hc.unique hc') δθ
  have hLossθ : HasFDerivAt
      (fun θ' : Θ ↦ discreteDensityLoss (ΦR θ') (ΦI θ') nRef)
      (∑ m : Fin (K + 1),
        ((innerSL ℝ (pointwiseLossGradR (ΦR θ) (ΦI θ) nRef m)).comp
            ((ContinuousLinearMap.proj m).comp DΦR) +
         (innerSL ℝ (pointwiseLossGradI (ΦR θ) (ΦI θ) nRef m)).comp
            ((ContinuousLinearMap.proj m).comp DΦI)))
      θ := by
    have hcomp := HasFDerivAt.comp
      (g := fun p : (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ×
        (Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1))) ↦ discreteDensityLoss p.1 p.2 nRef)
      θ (hasFDerivAt_discreteDensityLoss (ΦR θ) (ΦI θ) nRef) (hΦR.prodMk hΦI)
    refine hasFDerivAt_congr_deriv_mem hcomp (ContinuousLinearMap.ext fun δθ ↦ ?_)
    simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_euclidean_eq_sum_mem, inner_euclidean_eq_sum_mem, ← Finset.sum_add_distrib]
    rfl
  have hConθ : HasFDerivAt
      (fun θ' : Θ ↦
        ∑ k : Fin (K - 1),
          (⟪ΛR (memIdxNext k),
              ΦR θ' (memIdxNext k) -
                FR (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
                  (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ'⟫_ℝ +
           ⟪ΛI (memIdxNext k),
              ΦI θ' (memIdxNext k) -
                FI (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
                  (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ'⟫_ℝ))
      (∑ k : Fin (K - 1),
        ((innerSL ℝ (ΛR (memIdxNext k))).comp
            ((ContinuousLinearMap.proj (memIdxNext k)).comp DΦR -
             (DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) -
             (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) -
             (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) -
             (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) -
             DFR_θ k) +
         (innerSL ℝ (ΛI (memIdxNext k))).comp
            ((ContinuousLinearMap.proj (memIdxNext k)).comp DΦI -
             (DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) -
             (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) -
             (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) -
             (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) -
             DFI_θ k)))
      θ := by
    refine HasFDerivAt.fun_sum fun k _ ↦ ?_
    let stateArg : Θ →
        ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
          (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) × Θ :=
      fun θ' ↦ (((ΦR θ' (memIdxCurr k), ΦI θ' (memIdxCurr k)),
        (ΦR θ' (memIdxPrev k), ΦI θ' (memIdxPrev k))), θ')
    have hId : HasFDerivAt (fun θ' : Θ ↦ θ') (ContinuousLinearMap.id ℝ Θ) θ :=
      hasFDerivAt_id (𝕜 := ℝ) θ
    have hArg : HasFDerivAt stateArg
        (((((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR).prod
            ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI)).prod
          (((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR).prod
            ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI))).prod
          (ContinuousLinearMap.id ℝ Θ))
        θ :=
      (((hΦR_at (memIdxCurr k)).prodMk (hΦI_at (memIdxCurr k))).prodMk
        ((hΦR_at (memIdxPrev k)).prodMk (hΦI_at (memIdxPrev k)))).prodMk hId
    let FR_eval : ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
        (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) × Θ →
        EuclideanSpace ℝ (Fin (J + 1)) :=
      fun q ↦ FR q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2
    let FI_eval : ((EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1))) ×
        (EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)))) × Θ →
        EuclideanSpace ℝ (Fin (J + 1)) :=
      fun q ↦ FI q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2
    have hFR_k : HasFDerivAt FR_eval _ (stateArg θ) := hFR k
    have hFI_k : HasFDerivAt FI_eval _ (stateArg θ) := hFI k
    have hFR_θ : HasFDerivAt
        (fun θ' : Θ ↦
          FR (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
            (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
        ((DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) +
         (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) +
         (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) +
         (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) +
         DFR_θ k)
        θ := by
      refine hasFDerivAt_congr_deriv_mem (hFR_k.comp θ hArg)
        (ContinuousLinearMap.ext fun δθ ↦ ?_)
      simp [add_assoc]
    have hFI_θ : HasFDerivAt
        (fun θ' : Θ ↦
          FI (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
            (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
        ((DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) +
         (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) +
         (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) +
         (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) +
         DFI_θ k)
        θ := by
      refine hasFDerivAt_congr_deriv_mem (hFI_k.comp θ hArg)
        (ContinuousLinearMap.ext fun δθ ↦ ?_)
      simp [add_assoc]
    have hDiffR : HasFDerivAt
        (fun θ' : Θ ↦
          ΦR θ' (memIdxNext k) -
            FR (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
              (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
        ((ContinuousLinearMap.proj (memIdxNext k)).comp DΦR -
         (DFR_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) -
         (DFR_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) -
         (DFR_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) -
         (DFR_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) -
         DFR_θ k)
        θ := by
      refine hasFDerivAt_congr_deriv_mem
        ((hΦR_at (memIdxNext k)).sub hFR_θ)
        (ContinuousLinearMap.ext fun δθ ↦ ?_)
      simp [sub_sub]
    have hDiffI : HasFDerivAt
        (fun θ' : Θ ↦
          ΦI θ' (memIdxNext k) -
            FI (ΦR θ' (memIdxCurr k)) (ΦI θ' (memIdxCurr k))
              (ΦR θ' (memIdxPrev k)) (ΦI θ' (memIdxPrev k)) θ')
        ((ContinuousLinearMap.proj (memIdxNext k)).comp DΦI -
         (DFI_φR k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦR) -
         (DFI_φI k).comp ((ContinuousLinearMap.proj (memIdxCurr k)).comp DΦI) -
         (DFI_φ'R k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦR) -
         (DFI_φ'I k).comp ((ContinuousLinearMap.proj (memIdxPrev k)).comp DΦI) -
         DFI_θ k)
        θ := by
      refine hasFDerivAt_congr_deriv_mem
        ((hΦI_at (memIdxNext k)).sub hFI_θ)
        (ContinuousLinearMap.ext fun δθ ↦ ?_)
      simp [sub_sub]
    exact ((innerSL ℝ (ΛR (memIdxNext k))).hasFDerivAt.comp θ hDiffR).add
      ((innerSL ℝ (ΛI (memIdxNext k))).hasFDerivAt.comp θ hDiffI)
  refine hasFDerivAt_congr_deriv_mem (hLossθ.sub hConθ) (ContinuousLinearMap.ext fun δθ ↦ ?_)
  have hStat := memoryAdjoint_stationarity hK
    DFR_φR DFI_φR DFR_φI DFI_φI DFR_φ'R DFI_φ'R DFR_φ'I DFI_φ'I
    (ΦR θ) (ΦI θ) ΛR ΛI nRef hAdj (DΦR δθ) (DΦI δθ)
    (hDΦR0 δθ) (hDΦI0 δθ) (hDΦR1 δθ) (hDΦI1 δθ)
  rw [memoryLagrangianStateFDeriv_apply] at hStat
  simp only [sub_apply, sum_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  have hSplitSum :
      (∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k),
            DΦR δθ (memIdxNext k) - DFR_φR k (DΦR δθ (memIdxCurr k)) -
              DFR_φI k (DΦI δθ (memIdxCurr k)) - DFR_φ'R k (DΦR δθ (memIdxPrev k)) -
              DFR_φ'I k (DΦI δθ (memIdxPrev k)) - DFR_θ k δθ⟫_ℝ +
         ⟪ΛI (memIdxNext k),
            DΦI δθ (memIdxNext k) - DFI_φR k (DΦR δθ (memIdxCurr k)) -
              DFI_φI k (DΦI δθ (memIdxCurr k)) - DFI_φ'R k (DΦR δθ (memIdxPrev k)) -
              DFI_φ'I k (DΦI δθ (memIdxPrev k)) - DFI_θ k δθ⟫_ℝ)) =
      (∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k),
            DΦR δθ (memIdxNext k) - DFR_φR k (DΦR δθ (memIdxCurr k)) -
              DFR_φI k (DΦI δθ (memIdxCurr k)) - DFR_φ'R k (DΦR δθ (memIdxPrev k)) -
              DFR_φ'I k (DΦI δθ (memIdxPrev k))⟫_ℝ +
         ⟪ΛI (memIdxNext k),
            DΦI δθ (memIdxNext k) - DFI_φR k (DΦR δθ (memIdxCurr k)) -
              DFI_φI k (DΦI δθ (memIdxCurr k)) - DFI_φ'R k (DΦR δθ (memIdxPrev k)) -
              DFI_φ'I k (DΦI δθ (memIdxPrev k))⟫_ℝ)) -
      (∑ k : Fin (K - 1),
        (⟪ΛR (memIdxNext k), DFR_θ k δθ⟫_ℝ + ⟪ΛI (memIdxNext k), DFI_θ k δθ⟫_ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [inner_sub_right]
    ring
  linarith [hStat, hSplitSum]

/-- Printed formula (`adjtdks.tex`, Equation `\label{eqn:lambKm1}`, line 201) for `λ_{K-1}`, which
erroneously evaluates the Jacobians `∇_φ F^R` and `∇_φ F^I` at `(φ_K, φ_{K-1}; θ)` instead of
`(φ_{K-1}, φ_{K-2}; θ)`. -/
noncomputable def printedLambKm1 {K J : ℕ} (hK : 2 ≤ K)
    (DFR_φR_at_K DFI_φR_at_K DFR_φI_at_K DFI_φI_at_K :
      EuclideanSpace ℝ (Fin (J + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (J + 1)))
    (ΦR ΦI : Fin (K + 1) → EuclideanSpace ℝ (Fin (J + 1)))
    (nRef : Fin (K + 1) → Fin (J + 1) → ℝ) :
    EuclideanSpace ℝ (Fin (J + 1)) × EuclideanSpace ℝ (Fin (J + 1)) :=
  let lamK :=
    (pointwiseLossGradR ΦR ΦI nRef (Fin.last K),
     pointwiseLossGradI ΦR ΦI nRef (Fin.last K))
  (pointwiseLossGradR ΦR ΦI nRef ⟨K - 1, by omega⟩ +
     ContinuousLinearMap.adjoint DFR_φR_at_K lamK.1 +
     ContinuousLinearMap.adjoint DFI_φR_at_K lamK.2,
   pointwiseLossGradI ΦR ΦI nRef ⟨K - 1, by omega⟩ +
     ContinuousLinearMap.adjoint DFR_φI_at_K lamK.1 +
     ContinuousLinearMap.adjoint DFI_φI_at_K lamK.2)

/-- Single-grid-point vector `(c) ∈ EuclideanSpace ℝ (Fin 1)` used in the `J = 0` counterexample. -/
def scalarGridVec (c : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ c

@[simp]
theorem scalarGridVec_ofLp (c : ℝ) : (scalarGridVec c).ofLp 0 = c := by
  unfold scalarGridVec; rfl

/-- Scalar multiplication linear map `x ↦ a • x` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def scalarGridLin (a : ℝ) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  a • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))

private lemma adjoint_scalarGridLin (a c : ℝ) :
    ContinuousLinearMap.adjoint (scalarGridLin a) (scalarGridVec c) = scalarGridVec (a * c) := by
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euclidean_eq_sum_mem,
    inner_euclidean_eq_sum_mem, Fin.sum_univ_one, Fin.sum_univ_one]
  simp only [scalarGridVec_ofLp, scalarGridLin, smul_apply, ContinuousLinearMap.id_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

/-- Quadratic single-site memory propagator `F^R(φ, φ'; θ) = θ (φ^R_0)^2` on `J = 0`. -/
noncomputable def quadMemFR
    (φR _φI _φ'R _φ'I : EuclideanSpace ℝ (Fin 1)) (θ : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  scalarGridVec (θ * (φR.ofLp 0) ^ 2)

/-- Forward real-part trajectory `φ_0 = 0, φ_1 = 2, φ_2 = 4θ, φ_3 = 16θ^3` generated by
`quadMemFR`. -/
noncomputable def quadTrajR (θ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 1)
  | 0 => scalarGridVec 0
  | 1 => scalarGridVec 2
  | 2 => scalarGridVec (4 * θ)
  | 3 => scalarGridVec (16 * θ ^ 3)

/-- Forward imaginary-part zero trajectory on `K = 3, J = 0`. -/
def quadTrajI (_θ : ℝ) : Fin 4 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0

private lemma hasDerivAt_real_pow4 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 x := hasDerivAt_id x
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (x + x) x := by
    simpa [pow_two] using h1.fun_mul h1
  have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) ((x + x) * x ^ 2 + x ^ 2 * (x + x)) x := by
    convert h2.fun_mul h2 using 1
    ext t; ring
  convert h4 using 1
  ring

private lemma hasDerivAt_real_pow12 (x : ℝ) : HasDerivAt (fun t : ℝ ↦ t ^ 12) (12 * x ^ 11) x := by
  have h4 := hasDerivAt_real_pow4 x
  have h8 : HasDerivAt (fun t : ℝ ↦ t ^ 8) ((4 * x ^ 3) * x ^ 4 + x ^ 4 * (4 * x ^ 3)) x := by
    convert h4.fun_mul h4 using 1
    ext t; ring
  have h12 : HasDerivAt (fun t : ℝ ↦ t ^ 12)
      (((4 * x ^ 3) * x ^ 4 + x ^ 4 * (4 * x ^ 3)) * x ^ 4 + x ^ 8 * (4 * x ^ 3)) x := by
    convert h8.fun_mul h4 using 1
    ext t; ring
  convert h12 using 1
  ring

/-- Concrete counterexample to printed `eqn:lambKm1` (`adjtdks.tex`, line 201): on `K = 3, J = 0`
with smooth quadratic propagator `F^R(φ, φ'; θ) = θ (φ^R)^2`, `F^I = 0`, initial states
`φ_0 = 0, φ_1 = 2`, reference density `ñ = 0`, and parameter `θ = 1`:
1. The true stationary multiplier `λ_{K-1}^R = λ_2^R` (evaluating `D_φ F` at `(φ_2, φ_1; 1)`)
   equals `262656`, whereas the printed `eqn:lambKm1` formula (evaluating `D_φ F` at
   `(φ_3, φ_2; 1)`) yields `1049088 ≠ 262656`.
2. Substituting the true `λ_2^R` into `eqn:nablatheta` yields the exact directional derivative
   `1574912` of `θ ↦ discreteDensityLoss (Φ^R θ) (Φ^I θ) ñ` in direction `δθ = 1`, whereas
   substituting the printed `eqn:lambKm1` multiplier yields `4720640 ≠ 1574912`. -/
theorem erratum_lambKm1_counterexample :
    let nRef : Fin 4 → Fin 1 → ℝ := fun _ _ ↦ 0
    let DFR_φR : Fin 2 → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0))
    let DFR_φR_at_K : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      scalarGridLin (2 * 1 * ((quadTrajR 1 (Fin.last 3)).ofLp 0))
    let z : Fin 2 → EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let lamTrue :=
      memoryAdjointRecursion (K := 3) (J := 0) DFR_φR z z z z z z z (quadTrajR 1) (quadTrajI 1) nRef
    let lamPrinted :=
      printedLambKm1 (K := 3) (J := 0) (by omega) DFR_φR_at_K 0 0 0 (quadTrajR 1) (quadTrajI 1) nRef
    (∀ θ' (k : Fin 2),
      quadTrajR θ' (memIdxNext k) =
        quadMemFR (quadTrajR θ' (memIdxCurr k)) (quadTrajI θ' (memIdxCurr k))
          (quadTrajR θ' (memIdxPrev k)) (quadTrajI θ' (memIdxPrev k)) θ') ∧
    ((lamTrue ⟨2, by omega⟩).1.ofLp 0 = 262656) ∧
    (lamPrinted.1.ofLp 0 = 1049088) ∧
    ((lamTrue ⟨2, by omega⟩).1 ≠ lamPrinted.1) ∧
    (HasDerivAt (fun θ' : ℝ ↦ discreteDensityLoss (quadTrajR θ') (quadTrajI θ') nRef)
      1574912 1) ∧
    (⟪(lamTrue ⟨2, by omega⟩).1, scalarGridVec 4⟫_ℝ +
        ⟪(lamTrue ⟨3, by omega⟩).1, scalarGridVec 16⟫_ℝ = 1574912) ∧
    (⟪lamPrinted.1, scalarGridVec 4⟫_ℝ +
        ⟪(lamTrue ⟨3, by omega⟩).1, scalarGridVec 16⟫_ℝ = 4720640) := by
  dsimp only
  have hKVec : pointwiseLossGradR (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) (Fin.last 3) =
      scalarGridVec 32768 := by
    refine PiLp.ext fun j ↦ ?_
    fin_cases j
    simp [pointwiseLossGradR_apply, quadTrajR, quadTrajI, scalarGridVec, Fin.last]
    norm_num
  have hterm := memoryAdjointRecursion_terminal (K := 3) (J := 0)
    (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0)
  have hpen := memoryAdjointRecursion_penultimate (K := 3) (J := 0) (by omega)
    (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
    (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0)
  have hL2 : (memoryAdjointRecursion (K := 3) (J := 0)
      (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨2, by omega⟩).1.ofLp 0 = 262656 := by
    have h1 := congrArg Prod.fst hpen
    dsimp only at h1
    rw [hterm, hKVec] at h1
    have h1' : (memoryAdjointRecursion (K := 3) (J := 0)
        (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨2, by omega⟩).1.ofLp 0 =
        (pointwiseLossGradR (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨2, by omega⟩ +
          ContinuousLinearMap.adjoint
            (scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr ⟨1, by omega⟩)).ofLp 0)))
            (scalarGridVec 32768)).ofLp 0 := by
      simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h1
    rw [h1', PiLp.add_apply, adjoint_scalarGridLin, scalarGridVec_ofLp]
    simp [pointwiseLossGradR_apply, quadTrajR, quadTrajI, memIdxCurr, scalarGridVec]
    norm_num
  have hLPrint : (printedLambKm1 (K := 3) (J := 0) (by omega)
      (scalarGridLin (2 * 1 * ((quadTrajR 1 (Fin.last 3)).ofLp 0))) 0 0 0
      (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0)).1.ofLp 0 = 1049088 := by
    unfold printedLambKm1
    dsimp only
    rw [hKVec]
    simp only [PiLp.add_apply, map_zero, zero_apply, add_zero]
    rw [adjoint_scalarGridLin, scalarGridVec_ofLp]
    simp [pointwiseLossGradR_apply, quadTrajR, quadTrajI, Fin.last, scalarGridVec]
    norm_num
  have hL3 : (memoryAdjointRecursion (K := 3) (J := 0)
      (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
      (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨3, by omega⟩).1.ofLp 0 = 32768 := by
    have h3last : (⟨3, by omega⟩ : Fin 4) = Fin.last 3 := rfl
    rw [h3last, hterm, hKVec, scalarGridVec_ofLp]
  refine ⟨?_, hL2, hLPrint, ?_, ?_, ?_, ?_⟩
  · intro θ' k
    fin_cases k
    · refine PiLp.ext fun j ↦ ?_; fin_cases j
      simp [quadTrajR, quadMemFR, scalarGridVec, memIdxNext, memIdxCurr]
      ring
    · refine PiLp.ext fun j ↦ ?_; fin_cases j
      simp [quadTrajR, quadMemFR, scalarGridVec, memIdxNext, memIdxCurr]
      ring
  · intro hEq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hEq
    linarith
  · have hPoly :
        (fun θ' : ℝ ↦ discreteDensityLoss (quadTrajR θ') (quadTrajI θ') (fun _ _ ↦ 0)) =
        (fun θ' : ℝ ↦ 32 + 512 * θ' ^ 4 + 131072 * θ' ^ 12) := by
      ext θ'
      rw [discreteDensityLoss_def, Fin.sum_univ_four]
      simp [quadTrajR, quadTrajI, scalarGridVec]
      ring
    rw [hPoly]
    have hd1 : HasDerivAt (fun _ : ℝ ↦ (32 : ℝ)) 0 1 := hasDerivAt_const 1 (32 : ℝ)
    have hd2 : HasDerivAt (fun θ' : ℝ ↦ 512 * θ' ^ 4) (512 * (4 * (1 : ℝ) ^ 3)) 1 :=
      (hasDerivAt_real_pow4 1).const_mul 512
    have hd3 : HasDerivAt (fun θ' : ℝ ↦ 131072 * θ' ^ 12) (131072 * (12 * (1 : ℝ) ^ 11)) 1 :=
      (hasDerivAt_real_pow12 1).const_mul 131072
    convert (hd1.fun_add hd2).fun_add hd3 using 1
    norm_num
  · rw [inner_euclidean_eq_sum_mem, inner_euclidean_eq_sum_mem,
      Fin.sum_univ_one, Fin.sum_univ_one, scalarGridVec_ofLp, scalarGridVec_ofLp]
    have hL2' : (memoryAdjointRecursion (K := 3) (J := 0)
        (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨2, by omega⟩).1.ofLp 0 = 262656 := hL2
    have hL3' : (memoryAdjointRecursion (K := 3) (J := 0)
        (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨3, by omega⟩).1.ofLp 0 = 32768 := hL3
    rw [hL2', hL3']
    norm_num
  · rw [inner_euclidean_eq_sum_mem, inner_euclidean_eq_sum_mem,
      Fin.sum_univ_one, Fin.sum_univ_one, scalarGridVec_ofLp, scalarGridVec_ofLp]
    have hL3' : (memoryAdjointRecursion (K := 3) (J := 0)
        (fun k ↦ scalarGridLin (2 * 1 * ((quadTrajR 1 (memIdxCurr k)).ofLp 0)))
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (quadTrajR 1) (quadTrajI 1) (fun _ _ ↦ 0) ⟨3, by omega⟩).1.ofLp 0 = 32768 := hL3
    rw [hLPrint, hL3']
    norm_num

end Papers.arxiv_2112_07067
