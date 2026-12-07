module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Coralia Cartis, Lindon Roberts, "Scalable
   Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization", arXiv:2102.12016,
   https://arxiv.org/abs/2102.12016, DOI: https://doi.org/10.1007/s10107-022-01836-1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12016.ExpectedAndAlmostSure
public import Papers.arxiv_2102_12016.IntendedDomainWitness

/-!
# Section 3.2 RSDFO-GN Complexity Analysis

Formalization of Section 3.2 (`dfbgn.tex` lines 1071–1100) of Cartis and Roberts, *Scalable
Subspace Methods for Derivative-Free Nonlinear Least-Squares Optimization* (`arXiv:2102.12016v1`):
cumulative and hitting-time residual evaluation bounds (`O((p + 1) ε⁻²)`), the full `RSDFO-GN`
complexity corollary across all three geometric regimes (global Jacobian Lipschitz, local convex
domain, and `‖Q_k‖ ≤ Qmax ≤ 1` under `IsSmoothResidual` alone), covering finite-horizon and
asymptotic high-probability rates (``, ``),
expected complexity, and almost-sure convergence, plus concrete instantiation on the `1 ≤ p < n`
Kane–Nelson `$s$-hashing` JLT witness from `IntendedDomainWitness`.

## Main declarations

- **Evaluation complexity functionals & bridges (`dfbgn.tex` lines 1097–1099)**:
  `rsdfognCumulativeEvals`, `rsdfognCumulativeEvals_le`, `rsdfognHittingEvals`,
  `rsdfognHittingEvals_le_hittingIter_mul`, `rsdfognHittingEvals_toENNReal_le`,
  `rsdfognCumulativeEvals_hittingIter_le`, `rsdfognCumulativeEvals_hittingIter_toENNReal_le`.
- **Section 3.2 `RSDFO-GN` complexity (``, ``)**:
  `rsdfognFiniteHorizonBound`, `rsdfognFiniteHorizonBound_def`, `rsdfognSqrtKBound`,
  `rsdfognSqrtKBound_def`, `rsdfognEpsSqBound`, `rsdfognEpsSqBound_def`,
  `rsdfognAlmostSureConvergence`, `rsdfognAlmostSureConvergence_def`,
  `rsdfogn_complexity_of_sound`, `cor_rsdfogn_complexity`, `cor_rsdfogn_complexity_local`,
  `cor_rsdfogn_complexity_of_norm_le_one`.
- **End-to-end stochastic witness**: `intended_domain_rsdfogn_complexity_holds`.

## Source correspondence

`dfbgn.tex` (Section 3.2, lines 1071–1100):
`` (lines 1075–1077), the unlabelled RSDFO-GN Complexity Corollary
(`` and ``, lines 1081–1095), and the objective
evaluation bound paragraph (lines 1097–1099).

## Formalization notes

1. When `1 < Qmax`, `x + Q(B(0, Δ))` may exit `B(x, Δmax)`, yielding the global `fderiv ℝ r`
   Lipschitz regime (`cor_rsdfogn_complexity`), local convex-domain regime
   (`cor_rsdfogn_complexity_local`), and `‖Q_k‖ ≤ Qmax ≤ 1` under `IsSmoothResidual` alone
   (`cor_rsdfogn_complexity_of_norm_le_one`), matching `GaussNewtonFullLinearity` and
   `CertifiedComplexity`.
2. `IsRSDFOGNTrajectory` embeds unconditionally into `IsCertifiedRSDFOTrajectory` (`cert :=
   IsPoisedInBall`) rather than literal `IsRSDFOTrajectory` (`RSDFOGNTrajectories`), and
   high-probability / expected bounds inherit the repaired Chernoff margin
   `δ_S < 1 / (1 + 2 C₄)` and uniform `flow ≤ f(x₀)` handling from `HighProbComplexity` and
   `ExpectedAndAlmostSure`.
-/

namespace Papers.arxiv_2102_12016

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology Matrix.Norms.L2Operator

/-! ### Residual Evaluation Bounds up to Hitting Iteration -/

section EvaluationBounds
public section

section EvalDefs
variable {n m p : ℕ} {Ω : Type*} (P : RSDFOParams)
  (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Λ : ℝ)

/-- Cumulative residual evaluations over the first `K` iterations of RSDFO-GN
(`dfbgn.tex` lines 1097–1099). -/
@[expose]
noncomputable def rsdfognCumulativeEvals (trajGN : ℕ → RSDFOGNState n p) (K : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, rsdfognStepEvals P r Λ (trajGN k)

theorem rsdfognCumulativeEvals_def (trajGN : ℕ → RSDFOGNState n p) (K : ℕ) :
    rsdfognCumulativeEvals P r Λ trajGN K =
      ∑ k ∈ Finset.range K, rsdfognStepEvals P r Λ (trajGN k) := rfl

@[simp, grind =] theorem rsdfognCumulativeEvals_zero (trajGN : ℕ → RSDFOGNState n p) :
    rsdfognCumulativeEvals P r Λ trajGN 0 = 0 := by simp [rsdfognCumulativeEvals_def]

@[simp, grind =] theorem rsdfognCumulativeEvals_succ (trajGN : ℕ → RSDFOGNState n p) (K : ℕ) :
    rsdfognCumulativeEvals P r Λ trajGN (K + 1) =
      rsdfognCumulativeEvals P r Λ trajGN K + rsdfognStepEvals P r Λ (trajGN K) := by
  simp [rsdfognCumulativeEvals_def, Finset.sum_range_succ]

/-- Cumulative residual evaluations over `K` iterations of RSDFO-GN are at most `K * (p + 1)`. -/
theorem rsdfognCumulativeEvals_le (trajGN : ℕ → RSDFOGNState n p) (K : ℕ) :
    rsdfognCumulativeEvals P r Λ trajGN K ≤ K * (p + 1) :=
  rsdfognTrajectoryEvals_le P r Λ trajGN K

/-- Total residual evaluations performed by RSDFO-GN until reaching `‖∇ f(x_k)‖ ≤ ε`, valued in
`ℕ∞` (`⊤` when `hittingIter = ⊤`; `dfbgn.tex` lines 1097–1099). -/
@[expose]
noncomputable def rsdfognHittingEvals (trajGN : Ω → ℕ → RSDFOGNState n p) (ε : ℝ) (ω : Ω) : ℕ∞ :=
  let hit := hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω
  @ite ℕ∞ (hit = ⊤) (Classical.propDecidable _) ⊤
    (rsdfognCumulativeEvals P r Λ (trajGN ω) hit.toNat : ℕ∞)

theorem rsdfognHittingEvals_def (trajGN : Ω → ℕ → RSDFOGNState n p) (ε : ℝ) (ω : Ω) :
    rsdfognHittingEvals P r Λ trajGN ε ω =
      let hit := hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω
      @ite ℕ∞ (hit = ⊤) (Classical.propDecidable _) ⊤
        (rsdfognCumulativeEvals P r Λ (trajGN ω) hit.toNat : ℕ∞) := rfl

@[simp, grind =] theorem rsdfognHittingEvals_eq_top_iff (trajGN : Ω → ℕ → RSDFOGNState n p)
    (ε : ℝ) (ω : Ω) :
    rsdfognHittingEvals P r Λ trajGN ε ω = ⊤ ↔
      hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω = ⊤ := by
  rw [rsdfognHittingEvals_def]
  cases h : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
  | top => simp
  | coe K => simp [ENat.natCast_ne_top]

/-- Pointwise evaluation bound: `rsdfognHittingEvals ≤ hittingIter * (p + 1)` in `ℕ∞`. -/
theorem rsdfognHittingEvals_le_hittingIter_mul (trajGN : Ω → ℕ → RSDFOGNState n p)
    (ε : ℝ) (ω : Ω) :
    rsdfognHittingEvals P r Λ trajGN ε ω ≤
      hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω *
        ((p + 1 : ℕ) : ℕ∞) := by
  rw [rsdfognHittingEvals_def]
  cases h : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
  | top => simp
  | coe K =>
    simp only [ENat.natCast_ne_top, ↓reduceIte, ENat.toNat_natCast, ← Nat.cast_mul, Nat.cast_le]
    exact rsdfognCumulativeEvals_le P r Λ (trajGN ω) K

/-- Conversion of `hittingIter * (p + 1)` from `ℕ∞` to `ℝ≥0∞`. -/
theorem hittingIter_mul_toENNReal_eq (trajGN : Ω → ℕ → RSDFOGNState n p) (ε : ℝ) (ω : Ω) :
    (hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω *
        ((p + 1 : ℕ) : ℕ∞)).toENNReal =
      (hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal *
        ((p + 1 : ℕ) : ℝ≥0∞) := by
  cases hX : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
  | top =>
    have h1 : (⊤ : ℕ∞) * ((p + 1 : ℕ) : ℕ∞) = ⊤ :=
      WithTop.top_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p))
    have h2 : (⊤ : ℝ≥0∞) * ((p + 1 : ℕ) : ℝ≥0∞) = ⊤ :=
      ENNReal.top_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p))
    rw [h1, ENat.toENNReal_top, h2]
  | coe K => rw [← Nat.cast_mul, ENat.toENNReal_coe, ENat.toENNReal_coe, Nat.cast_mul]

/-- Conversion of `(hittingIter * (p + 1)).toENNReal.toReal` to `ℝ`. -/
theorem hittingIter_mul_toENNReal_toReal_eq (trajGN : Ω → ℕ → RSDFOGNState n p) (ε : ℝ) (ω : Ω) :
    (hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω *
        ((p + 1 : ℕ) : ℕ∞)).toENNReal.toReal =
      ((p + 1 : ℕ) : ℝ) * (hittingIter (lsObjective r)
        (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal.toReal := by
  rw [hittingIter_mul_toENNReal_eq, ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm]

/-- Pointwise evaluation bound in `ℝ≥0∞`: `(rsdfognHittingEvals ...).toENNReal ≤
(hittingIter ...).toENNReal * (p + 1)`. -/
theorem rsdfognHittingEvals_toENNReal_le (trajGN : Ω → ℕ → RSDFOGNState n p) (ε : ℝ) (ω : Ω) :
    (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ≤
      (hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal *
        ((p + 1 : ℕ) : ℝ≥0∞) :=
  (ENat.toENNReal_le.mpr (rsdfognHittingEvals_le_hittingIter_mul P r Λ trajGN ε ω)).trans_eq
    (hittingIter_mul_toENNReal_eq r trajGN ε ω)

/-- Whenever `hittingIter ≤ K`, `rsdfognHittingEvals ≤ K * (p + 1)` in `ℕ∞`. -/
theorem rsdfognHittingEvals_le_of_hittingIter_le {trajGN : Ω → ℕ → RSDFOGNState n p} {ε : ℝ}
    {ω : Ω} {K : ℕ} (hK : hittingIter (lsObjective r)
      (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≤ (K : ℕ∞)) :
    rsdfognHittingEvals P r Λ trajGN ε ω ≤ ((K * (p + 1) : ℕ) : ℕ∞) := by
  refine (rsdfognHittingEvals_le_hittingIter_mul P r Λ trajGN ε ω).trans ?_
  rw [Nat.cast_mul]; gcongr

/-- Explicit cumulative evaluation bound up to `hittingIter` whenever `hittingIter ≤ K`. -/
theorem rsdfognCumulativeEvals_hittingIter_le {trajGN : Ω → ℕ → RSDFOGNState n p} {ε : ℝ} {ω : Ω}
    {K : ℕ} (hK : hittingIter (lsObjective r)
      (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≤ (K : ℕ∞)) :
    rsdfognCumulativeEvals P r Λ (trajGN ω) (hittingIter (lsObjective r)
        (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toNat ≤ K * (p + 1) := by
  cases hX : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
  | top => rw [hX, top_le_iff] at hK; exact absurd hK (ENat.natCast_ne_top K)
  | coe m =>
    rw [hX, Nat.cast_le] at hK
    simpa only [ENat.toNat_natCast] using
      (rsdfognCumulativeEvals_le P r Λ (trajGN ω) m).trans (Nat.mul_le_mul_right (p + 1) hK)

/-- `ℝ≥0∞` bound on cumulative evaluations up to a finite `hittingIter ≠ ⊤`. -/
theorem rsdfognCumulativeEvals_hittingIter_toENNReal_le (trajGN : Ω → ℕ → RSDFOGNState n p)
    (ε : ℝ) (ω : Ω)
    (hfin : hittingIter (lsObjective r)
      (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≠ ⊤) :
    (rsdfognCumulativeEvals P r Λ (trajGN ω) (hittingIter (lsObjective r)
        (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toNat : ℝ≥0∞) ≤
      (hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal *
        ((p + 1 : ℕ) : ℝ≥0∞) := by
  cases hX : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
  | top => exact absurd hX hfin
  | coe K =>
    simp only [ENat.toNat_natCast, ENat.toENNReal_coe, ← Nat.cast_mul, Nat.cast_le]
    exact rsdfognCumulativeEvals_le P r Λ (trajGN ω) K

end EvalDefs
end
end EvaluationBounds

/-! ### Section 3.2 `RSDFO-GN` Complexity Theorems (`eq_high_prob3_ls`, `eq_high_prob4_ls`) -/

section RSDFOGNComplexity

private lemma gnInterpModel_to_qFullyLinear {n m p : ℕ} {P : RSDFOParams}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {st : RSDFOGNState n p}
    {κef κeg : ℝ} (hΔ : 0 ≤ st.Δ) (hef : κef ≤ P.κef) (heg : κeg ≤ P.κeg)
    (hfl : IsQFullyLinear (lsObjective r) st.Q st.x st.Δ κef κeg
      (gnInterpModel r st.Q st.x st.sHatNodes)) :
    IsQFullyLinear (lsObjective r) (st.toRSDFOState r).Q (st.toRSDFOState r).x
      (st.toRSDFOState r).Δ P.κef P.κeg (st.toRSDFOState r).mHat := by
  rw [RSDFOGNState.toRSDFOState_Q, RSDFOGNState.toRSDFOState_x, RSDFOGNState.toRSDFOState_Δ,
    RSDFOGNState.toRSDFOState_mHat, RSDFOGNState.model_def, RSDFOGNState.jacobian_def,
    ← gnInterpModel_def]
  exact fun s hs ↦ ⟨(hfl s hs).1.trans (mul_le_mul_of_nonneg_right hef (sq_nonneg _)),
    (hfl s hs).2.trans (mul_le_mul_of_nonneg_right heg hΔ)⟩

private lemma hittingIter_eval_bounds {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pμ : Measure Ω} [IsProbabilityMeasure Pμ] {P : RSDFOParams}
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {Λ : ℝ}
    {trajGN : Ω → ℕ → RSDFOGNState n p} (hf_cont : Continuous (gradient (lsObjective r)))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    {ε Ctilde ctilde Ctilde₁ ctilde₁ : ℝ} (hε : 0 < ε) (hCt : 0 < Ctilde)
    (hCt₁ : 0 < Ctilde₁) (hct₁ : 0 < ctilde₁)
    (hpb : 1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real
      {ω | hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≤
        (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)})
    (hlint : ∫⁻ ω, (hittingIter (lsObjective r)
        (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal ∂Pμ ≤
      ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))
    (hae : ∀ᵐ ω ∂Pμ,
      hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≠ ⊤) :
    (1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
        hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≤
          (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞) ∧
        ∑ j ∈ Finset.range (hittingIter (lsObjective r)
            (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toNat,
          rsdfognStepEvals P r Λ (trajGN ω j) ≤ ⌊Ctilde / ε ^ 2⌋₊ * (p + 1)} ∧
      1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
        (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ≤
          ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde / ε ^ 2))}) ∧
    (∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ ≤
      ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))) ∧
    (∀ᵐ ω ∂Pμ, rsdfognHittingEvals P r Λ trajGN ε ω ≠ ⊤) ∧
    Integrable (fun ω ↦ (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal) Pμ ∧
    (∫ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal ∂Pμ ≤
      ((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) := by
  have h1 : 1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
      hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω ≤
        (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞) ∧
      ∑ j ∈ Finset.range (hittingIter (lsObjective r)
          (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toNat,
        rsdfognStepEvals P r Λ (trajGN ω j) ≤ ⌊Ctilde / ε ^ 2⌋₊ * (p + 1)} :=
    hpb.trans (measureReal_mono fun ω hω ↦
      ⟨hω, rsdfognCumulativeEvals_hittingIter_le P r Λ hω⟩)
  have h2 : 1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
      (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ≤
        ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde / ε ^ 2))} := by
    refine hpb.trans (measureReal_mono fun ω hω ↦ ?_)
    have hle := ENat.toENNReal_le.mpr (rsdfognHittingEvals_le_of_hittingIter_le P r Λ hω)
    rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Nat.cast_mul, mul_comm] at hle
    exact hle.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _)))
  have hhit_meas : Measurable (hittingIter (lsObjective r)
      (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε) := measurable_hittingIter hf_cont hx_meas ε
  have hmeas_enn : Measurable fun ω ↦ (hittingIter (lsObjective r)
      (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal :=
    measurable_from_top.comp hhit_meas
  have h3 : ∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ ≤
      ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) := by
    calc ∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ
        ≤ ∫⁻ ω, (hittingIter (lsObjective r)
            (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal * ((p + 1 : ℕ) : ℝ≥0∞) ∂Pμ :=
          lintegral_mono fun ω ↦ rsdfognHittingEvals_toENNReal_le P r Λ trajGN ε ω
      _ = (∫⁻ ω, (hittingIter (lsObjective r)
            (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω).toENNReal ∂Pμ) *
            ((p + 1 : ℕ) : ℝ≥0∞) := lintegral_mul_const _ hmeas_enn
      _ ≤ ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁) * ((p + 1 : ℕ) : ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  have hcum_meas : ∀ K : ℕ, Measurable fun ω ↦
      (rsdfognCumulativeEvals P r Λ (trajGN ω) K : ℕ∞) := fun K ↦
    measurable_from_top.comp (Finset.measurable_sum _ fun j _ ↦ hev_meas j)
  have hev_meas_enat : Measurable (rsdfognHittingEvals P r Λ trajGN ε) := by
    intro S hS
    have hpre : rsdfognHittingEvals P r Λ trajGN ε ⁻¹' S =
        ({ω | hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω = ⊤} ∩
            ((fun _ : Ω ↦ (⊤ : ℕ∞)) ⁻¹' S)) ∪
          ⋃ K : ℕ, ({ω | hittingIter (lsObjective r)
              (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω = (K : ℕ∞)} ∩
            ((fun ω ↦ (rsdfognCumulativeEvals P r Λ (trajGN ω) K : ℕ∞)) ⁻¹' S)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_ofPred_eq, rsdfognHittingEvals_def]
      cases hx : hittingIter (lsObjective r) (fun ω' k ↦ (trajGN ω' k).toRSDFOState r) ε ω with
      | top => simp [(ENat.natCast_ne_top _).symm]
      | coe K => simp [ENat.natCast_ne_top]
    rw [hpre]
    refine MeasurableSet.union
      ((hhit_meas (measurableSet_singleton ⊤)).inter (measurable_const hS))
      (MeasurableSet.iUnion fun K ↦
        (hhit_meas (measurableSet_singleton (K : ℕ∞))).inter ((hcum_meas K) hS))
  have hev_meas_enn : Measurable fun ω ↦ (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal :=
    measurable_from_top.comp hev_meas_enat
  have hev_ne_top : ∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3
  have hev_ae_lt : ∀ᵐ ω ∂Pμ, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal < ⊤ :=
    ae_lt_top hev_meas_enn hev_ne_top
  refine ⟨⟨h1, h2⟩, h3, hae.mono fun ω hω ↦
      (rsdfognHittingEvals_eq_top_iff P r Λ trajGN ε ω).not.mpr hω,
    integrable_toReal_of_lintegral_ne_top hev_meas_enn.aemeasurable hev_ne_top, ?_⟩
  rw [integral_toReal hev_meas_enn.aemeasurable hev_ae_lt]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h3).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

public section

section ComplexityPredicates

/-- Finite-horizon high-probability iteration and `(p + 1)` residual-evaluation bounds for
`RSDFO-GN` (``, `dfbgn.tex` lines 1097–1099). -/
@[expose]
def rsdfognFiniteHorizonBound {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (Λ δ_S : ℝ) (trajGN : Ω → ℕ → RSDFOGNState n p) : Prop :=
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  let hit := hittingIter f traj
  let gap := rsdfoSketchGap P δ_S
  (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ), 4 * (psiConst P (f x₀) 0 ε + 1) / gap ≤ (k : ℝ) →
      Pμ.real {ω | ∀ j ≤ k, ε ≤ ‖gradient f (trajGN ω j).x‖} ≤
        Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ∧
      1 - Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
        Pμ.real {ω | minGradNorm f traj k ω ≤ ε}) ∧
    (∀ (ε : ℝ), 0 < ε → let k_ε := ⌈4 * (psiConst P (f x₀) 0 ε + 1) / gap⌉₊
      1 - Real.exp (-(psiConst P (f x₀) 0 ε + 1) * gap / (4 * (1 - δ_S))) ≤
        Pμ.real {ω | hit ε ω ≤ (k_ε : ℕ∞)} ∧
      1 - Real.exp (-(psiConst P (f x₀) 0 ε + 1) * gap / (4 * (1 - δ_S))) ≤ Pμ.real {ω |
        hit ε ω ≤ (k_ε : ℕ∞) ∧
          ∑ j ∈ Finset.range (hit ε ω).toNat, rsdfognStepEvals P r Λ (trajGN ω j) ≤
            k_ε * (p + 1)})

theorem rsdfognFiniteHorizonBound_def {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pμ : Measure Ω) (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (Λ δ_S : ℝ) (trajGN : Ω → ℕ → RSDFOGNState n p) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN =
      (let f := lsObjective r
      let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
      let hit := hittingIter f traj
      let gap := rsdfoSketchGap P δ_S
      (∀ (ε : ℝ), 0 < ε → ∀ (k : ℕ), 4 * (psiConst P (f x₀) 0 ε + 1) / gap ≤ (k : ℝ) →
          Pμ.real {ω | ∀ j ≤ k, ε ≤ ‖gradient f (trajGN ω j).x‖} ≤
            Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ∧
          1 - Real.exp (-(k : ℝ) * gap ^ 2 / (16 * (1 - δ_S))) ≤
            Pμ.real {ω | minGradNorm f traj k ω ≤ ε}) ∧
        (∀ (ε : ℝ), 0 < ε → let k_ε := ⌈4 * (psiConst P (f x₀) 0 ε + 1) / gap⌉₊
          1 - Real.exp (-(psiConst P (f x₀) 0 ε + 1) * gap / (4 * (1 - δ_S))) ≤
            Pμ.real {ω | hit ε ω ≤ (k_ε : ℕ∞)} ∧
          1 - Real.exp (-(psiConst P (f x₀) 0 ε + 1) * gap / (4 * (1 - δ_S))) ≤ Pμ.real {ω |
            hit ε ω ≤ (k_ε : ℕ∞) ∧
              ∑ j ∈ Finset.range (hit ε ω).toNat, rsdfognStepEvals P r Λ (trajGN ω j) ≤
                k_ε * (p + 1)})) := rfl

/-- Asymptotic `O(k⁻¹/²)` high-probability (``) and expected
running-minimum gradient-norm bounds for `RSDFO-GN`. -/
@[expose]
def rsdfognSqrtKBound {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (trajGN : Ω → ℕ → RSDFOGNState n p) : Prop :=
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  ∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
    (∀ k ≥ k₀, 1 - Real.exp (-c * (k : ℝ)) ≤
      Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
    (∀ k ≥ k₀, Integrable (minGradNorm f traj k) Pμ ∧ ∫ ω, minGradNorm f traj k ω ∂Pμ ≤
      C / √(k : ℝ) + ‖gradient f x₀‖ * Real.exp (-c * (k : ℝ)))

theorem rsdfognSqrtKBound_def {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x₀ : EuclideanSpace ℝ (Fin n))
    (trajGN : Ω → ℕ → RSDFOGNState n p) :
    rsdfognSqrtKBound Pμ r x₀ trajGN =
      (let f := lsObjective r
      let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
      ∃ (k₀ : ℕ) (C c : ℝ), 0 < C ∧ 0 < c ∧
        (∀ k ≥ k₀, 1 - Real.exp (-c * (k : ℝ)) ≤
          Pμ.real {ω | minGradNorm f traj k ω ≤ C / √(k : ℝ)}) ∧
        (∀ k ≥ k₀, Integrable (minGradNorm f traj k) Pμ ∧ ∫ ω, minGradNorm f traj k ω ∂Pμ ≤
          C / √(k : ℝ) + ‖gradient f x₀‖ * Real.exp (-c * (k : ℝ)))) := rfl

/-- Asymptotic `O(ε⁻²)` hitting-iteration (``), `(p + 1)` residual
evaluation (`dfbgn.tex` lines 1097–1099), and expected complexity bounds for `RSDFO-GN`. -/
@[expose]
def rsdfognEpsSqBound {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Λ : ℝ)
    (trajGN : Ω → ℕ → RSDFOGNState n p) : Prop :=
  let hit := hittingIter (lsObjective r) (fun ω k ↦ (trajGN ω k).toRSDFOState r)
  ∃ (ε₀ Ctilde ctilde Ctilde₁ ctilde₁ : ℝ),
    0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧ ∀ ε, 0 < ε → ε < ε₀ →
      (1 - Real.exp (-ctilde / ε ^ 2) ≤
        Pμ.real {ω | (hit ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
      1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω | hit ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) ∧
      (1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
        hit ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞) ∧ ∑ j ∈ Finset.range (hit ε ω).toNat,
          rsdfognStepEvals P r Λ (trajGN ω j) ≤ ⌊Ctilde / ε ^ 2⌋₊ * (p + 1)} ∧
      1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
        (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ≤
          ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde / ε ^ 2))}) ∧
      (∫⁻ ω, (hit ε ω).toENNReal ∂Pμ ≤ ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
      (∀ᵐ ω ∂Pμ, hit ε ω ≠ ⊤) ∧ Integrable (fun ω ↦ (hit ε ω).toENNReal.toReal) Pμ ∧
      (∫ ω, (hit ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁) ∧
      (∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ ≤
        ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))) ∧
      (∀ᵐ ω ∂Pμ, rsdfognHittingEvals P r Λ trajGN ε ω ≠ ⊤) ∧
      Integrable (fun ω ↦ (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal) Pμ ∧
      (∫ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal ∂Pμ ≤
        ((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))

theorem rsdfognEpsSqBound_def {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (P : RSDFOParams) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (Λ : ℝ)
    (trajGN : Ω → ℕ → RSDFOGNState n p) :
    rsdfognEpsSqBound Pμ P r Λ trajGN =
      (let hit := hittingIter (lsObjective r) (fun ω k ↦ (trajGN ω k).toRSDFOState r)
      ∃ (ε₀ Ctilde ctilde Ctilde₁ ctilde₁ : ℝ),
        0 < ε₀ ∧ 0 < Ctilde ∧ 0 < ctilde ∧ 0 < Ctilde₁ ∧ 0 < ctilde₁ ∧ ∀ ε, 0 < ε → ε < ε₀ →
          (1 - Real.exp (-ctilde / ε ^ 2) ≤
            Pμ.real {ω | (hit ε ω).toENNReal ≤ ENNReal.ofReal (Ctilde / ε ^ 2)} ∧
          1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω | hit ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞)}) ∧
          (1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
            hit ε ω ≤ (⌊Ctilde / ε ^ 2⌋₊ : ℕ∞) ∧ ∑ j ∈ Finset.range (hit ε ω).toNat,
              rsdfognStepEvals P r Λ (trajGN ω j) ≤ ⌊Ctilde / ε ^ 2⌋₊ * (p + 1)} ∧
          1 - Real.exp (-ctilde / ε ^ 2) ≤ Pμ.real {ω |
            (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ≤
              ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde / ε ^ 2))}) ∧
          (∫⁻ ω, (hit ε ω).toENNReal ∂Pμ ≤ ENNReal.ofReal (Ctilde₁ / ε ^ 2 + 1 / ctilde₁)) ∧
          (∀ᵐ ω ∂Pμ, hit ε ω ≠ ⊤) ∧ Integrable (fun ω ↦ (hit ε ω).toENNReal.toReal) Pμ ∧
          (∫ ω, (hit ε ω).toENNReal.toReal ∂Pμ ≤ Ctilde₁ / ε ^ 2 + 1 / ctilde₁) ∧
          (∫⁻ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal ∂Pμ ≤
            ENNReal.ofReal (((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))) ∧
          (∀ᵐ ω ∂Pμ, rsdfognHittingEvals P r Λ trajGN ε ω ≠ ⊤) ∧
          Integrable (fun ω ↦ (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal) Pμ ∧
          (∫ ω, (rsdfognHittingEvals P r Λ trajGN ε ω).toENNReal.toReal ∂Pμ ≤
            ((p + 1 : ℕ) : ℝ) * (Ctilde₁ / ε ^ 2 + 1 / ctilde₁))) := rfl

/-- Almost-sure infimum and nonzero-trajectory `liminf` stationarity convergence for `RSDFO-GN`
(``, `dfbgn.tex` lines 898–911). -/
@[expose]
def rsdfognAlmostSureConvergence {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] (Pμ : Measure Ω)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (trajGN : Ω → ℕ → RSDFOGNState n p) : Prop :=
  let f := lsObjective r
  (∀ᵐ ω ∂Pμ, (⨅ k : ℕ, ‖gradient f (trajGN ω k).x‖) = 0) ∧
    (∀ᵐ ω ∂Pμ, (∀ k : ℕ, 0 < ‖gradient f (trajGN ω k).x‖) →
      IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (trajGN ω k).x‖) ∧
      IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (trajGN ω k).x‖) ∧
      Filter.liminf (fun k ↦ ‖gradient f (trajGN ω k).x‖) Filter.atTop = 0)

theorem rsdfognAlmostSureConvergence_def {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Pμ : Measure Ω) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (trajGN : Ω → ℕ → RSDFOGNState n p) :
    rsdfognAlmostSureConvergence Pμ r trajGN =
      (let f := lsObjective r
      (∀ᵐ ω ∂Pμ, (⨅ k : ℕ, ‖gradient f (trajGN ω k).x‖) = 0) ∧
        (∀ᵐ ω ∂Pμ, (∀ k : ℕ, 0 < ‖gradient f (trajGN ω k).x‖) →
          IsBoundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (trajGN ω k).x‖) ∧
          IsCoboundedUnder (· ≥ ·) Filter.atTop (fun k ↦ ‖gradient f (trajGN ω k).x‖) ∧
          Filter.liminf (fun k ↦ ‖gradient f (trajGN ω k).x‖) Filter.atTop = 0)) := rfl

end ComplexityPredicates
end

public section

private lemma rsdfogn_drift_of_sketch {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Pμ : Measure Ω} {P : RSDFOParams} {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {Λ : ℝ} {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω)) {δ_S : ℝ}
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    ∀ k : ℕ, ∀ c : Fin k → Bool × Bool,
      let traj := fun ω j ↦ (trajGN ω j).toRSDFOState r
      let atom := resamplePrefixAtom (fun i ω ↦ (traj ω i).checkModel)
        (fun i ω ↦ IsWellAligned P.αQ (lsObjective r) (traj ω i).Q (traj ω i).x) k c
      (1 - δ_S) * Pμ.real atom ≤
        Pμ.real (atom ∩ {ω | IsWellAligned P.αQ (lsObjective r) (traj ω k).Q (traj ω k).x}) :=
  sketch_to_drift_certified (fun st : RSDFOGNState n p ↦ st.toRSDFOState r)
    (fun st ↦ IsPoisedInBall st.Q st.sHatNodes st.Δ Λ)
    (fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory) hsketch

section MainComplexity
variable {n m p : ℕ} {Ω : Type*} [MeasurableSpace Ω] {Pμ : Measure Ω} [IsProbabilityMeasure Pμ]
  {P : RSDFOParams} (hP : P.IsAdmissible)
  {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {x₀ : EuclideanSpace ℝ (Fin n)}
include hP

private lemma rsdfogn_finiteHorizon_of_sound {Λ Lgrad : ℝ}
    (hf : IsSmoothObjective (lsObjective r) x₀ P.Δmax 0 Lgrad)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hsound : ∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ →
      IsQFullyLinear (lsObjective r) (trajGN ω k).Q (trajGN ω k).x (trajGN ω k).Δ P.κef P.κeg
        ((trajGN ω k).model r))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN := by
  rw [rsdfognFiniteHorizonBound_def]
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  let cert := fun ω k ↦ IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ
  have hprob := thm_high_prob_complexity_certified (P := P) (Pμ := Pμ) (f := f) (x₀ := x₀)
    (flow := 0) (Lgrad := Lgrad) (cert := cert) (traj := traj) hP hf hβ hγ hδS₀ hδS₁
    (fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory) hsound hx_meas hQ_meas hcm_meas
    (rsdfogn_drift_of_sketch htraj hsketch)
  refine ⟨fun ε hε k hk ↦ ?_, fun ε hε ↦ ?_⟩
  · have h := hprob.1 ε hε k hk; dsimp only [f, traj] at h
    simpa only [RSDFOGNState.toRSDFOState_x] using h
  · refine ⟨hprob.2 ε hε, (hprob.2 ε hε).trans (measureReal_mono fun ω hω ↦ ⟨hω, ?_⟩)⟩
    exact rsdfognCumulativeEvals_hittingIter_le P r Λ hω

private lemma rsdfogn_sqrtK_of_sound {Λ Lgrad : ℝ}
    (hf : IsSmoothObjective (lsObjective r) x₀ P.Δmax 0 Lgrad)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hsound : ∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ →
      IsQFullyLinear (lsObjective r) (trajGN ω k).Q (trajGN ω k).x (trajGN ω k).Δ P.κef P.κeg
        ((trajGN ω k).model r))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognSqrtKBound Pμ r x₀ trajGN := by
  rw [rsdfognSqrtKBound_def]
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  let cert := fun ω k ↦ IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ
  exact (thm_expected_complexity_certified (P := P) (Pμ := Pμ) (f := f) (x₀ := x₀)
    (flow := 0) (Lgrad := Lgrad) (cert := cert) (traj := traj) hP hf hβ hγ hδS₀ hδS₁
    (fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory) hsound hx_meas hQ_meas hcm_meas
    (rsdfogn_drift_of_sketch htraj hsketch)).1

private lemma rsdfogn_epsSq_of_sound {Λ Lgrad : ℝ}
    (hf : IsSmoothObjective (lsObjective r) x₀ P.Δmax 0 Lgrad)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hsound : ∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ →
      IsQFullyLinear (lsObjective r) (trajGN ω k).Q (trajGN ω k).x (trajGN ω k).Δ P.κef P.κeg
        ((trajGN ω k).model r))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognEpsSqBound Pμ P r Λ trajGN := by
  rw [rsdfognEpsSqBound_def]
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  let cert := fun ω k ↦ IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ
  obtain ⟨ε₀, Ctilde, ctilde, Ctilde₁, ctilde₁, hε₀, hCt, hct, hCt₁, hct₁, hmain⟩ :=
    thm_expected_complexity_coupled_certified (P := P) (Pμ := Pμ) (f := f) (x₀ := x₀)
      (flow := 0) (Lgrad := Lgrad) (cert := cert) (traj := traj) hP hf hβ hγ hδS₀ hδS₁
      (fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory) hsound hx_meas hQ_meas hcm_meas
      (rsdfogn_drift_of_sketch htraj hsketch)
  refine ⟨ε₀, Ctilde, ctilde, Ctilde₁, ctilde₁, hε₀, hCt, hct, hCt₁, hct₁, fun ε hε hε_lt ↦ ?_⟩
  obtain ⟨hpb, hlint, hae, hint, hmean⟩ := hmain ε hε hε_lt
  obtain ⟨hev_hp, hev_lint, hev_ae, hev_int, hev_mean⟩ :=
    hittingIter_eval_bounds (P := P) (Λ := Λ) hf.continuous_gradient hx_meas hev_meas hε hCt
      hCt₁ hct₁ hpb.2 hlint hae
  exact ⟨hpb, hev_hp, hlint, hae, hint, hmean, hev_lint, hev_ae, hev_int, hev_mean⟩

private lemma rsdfogn_almostSure_of_sound {Λ Lgrad : ℝ}
    (hf : IsSmoothObjective (lsObjective r) x₀ P.Δmax 0 Lgrad)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hsound : ∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ →
      IsQFullyLinear (lsObjective r) (trajGN ω k).Q (trajGN ω k).x (trajGN ω k).Δ P.κef P.κeg
        ((trajGN ω k).model r))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognAlmostSureConvergence Pμ r trajGN := by
  rw [rsdfognAlmostSureConvergence_def]
  let f := lsObjective r
  let traj := fun ω k ↦ (trajGN ω k).toRSDFOState r
  let cert := fun ω k ↦ IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ
  have has1 : ∀ᵐ ω ∂Pμ, (⨅ k : ℕ, ‖gradient f (trajGN ω k).x‖) = 0 :=
    thm_almost_sure_certified (P := P) (Pμ := Pμ) (f := f) (x₀ := x₀) (flow := 0)
      (Lgrad := Lgrad) (cert := cert) (traj := traj) hP hf hβ hγ hδS₀ hδS₁
      (fun ω ↦ (htraj ω).to_isCertifiedRSDFOTrajectory) hsound hx_meas hQ_meas hcm_meas
      (rsdfogn_drift_of_sketch htraj hsketch)
  exact ⟨has1, has1.mono fun _ hinf hpos ↦ liminf_eq_zero_of_pos_of_iInf_eq_zero hpos hinf⟩

/-- **Master Section 3.2 complexity theorem for `RSDFO-GN`** under an arbitrary `Q_k`-full
linearity soundness bridge `IsPoisedInBall → IsQFullyLinear`: yields finite-horizon
high-probability bounds, asymptotic `O(k⁻¹/²)` (``) and `O(ε⁻²)`
(``) bounds, `(p + 1)` residual evaluation bounds (`dfbgn.tex` lines
1097–1099), expected gradient/hitting/evaluation complexity, and almost-sure convergence. -/
theorem rsdfogn_complexity_of_sound {Λ Lgrad : ℝ} (hf : IsSmoothObjective (lsObjective r) x₀ P.Δmax
    0 Lgrad) (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hsound : ∀ ω k, IsPoisedInBall (trajGN ω k).Q (trajGN ω k).sHatNodes (trajGN ω k).Δ Λ →
      IsQFullyLinear (lsObjective r) (trajGN ω k).Q (trajGN ω k).x (trajGN ω k).Δ P.κef P.κeg
        ((trajGN ω k).model r))
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN ∧ rsdfognSqrtKBound Pμ r x₀ trajGN ∧
      rsdfognEpsSqBound Pμ P r Λ trajGN ∧ rsdfognAlmostSureConvergence Pμ r trajGN :=
  ⟨rsdfogn_finiteHorizon_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas
      hsketch,
    rsdfogn_sqrtK_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hsketch,
    rsdfogn_epsSq_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas hev_meas
      hsketch,
    rsdfogn_almostSure_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj hsound hx_meas hQ_meas hcm_meas
      hsketch⟩

/-- **Section 3.2 `RSDFO-GN` complexity corollary (``,
``, `dfbgn.tex` lines 1081–1099)** under global Lipschitz `fderiv ℝ r` and
uniform bounds on `extendedLevelSet`: establishes finite-horizon high-probability bounds,
asymptotic `O(k⁻¹/²)` and `O(ε⁻²)` bounds, `(p + 1)` residual evaluation complexity bounds,
expected gradient/hitting/evaluation complexity, and almost-sure convergence. -/
theorem cor_rsdfogn_complexity {Λ LJ Qmax rMax JMax : ℝ} (hs : IsSmoothResidual r x₀ P.Δmax LJ)
    (hJ_lip : LipschitzWith (Real.toNNReal LJ) (fderiv ℝ r)) (hQmax : 0 < Qmax)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEf p Λ LJ Qmax rMax P.Δmax ≤ P.κef)
    (hκeg : gnKappaEg p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω)) (hQ : ∀ ω k, ‖(trajGN ω k).Q‖ ≤ Qmax)
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN ∧ rsdfognSqrtKBound Pμ r x₀ trajGN ∧
      rsdfognEpsSqBound Pμ P r Λ trajGN ∧ rsdfognAlmostSureConvergence Pμ r trajGN := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  refine rsdfogn_complexity_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj (fun ω k hpoised ↦ ?_)
    hx_meas hQ_meas hcm_meas hev_meas hsketch
  have hsub := closedBall_subset_extendedLevelSet ((htraj ω).f_le_init hP k) (le_refl P.Δmax)
  exact gnInterpModel_to_qFullyLinear ((htraj ω).delta_pos hP k).le hκef hκeg
    (lem_ls_interp_fully_linear ((htraj ω).delta_pos hP k) ((htraj ω).delta_le_deltaMax hP k)
      (hQ ω k) hQmax ((norm_nonneg _).trans (hJ_bdd x₀ (self_mem_extendedLevelSet _ _
        hP.Δmax_pos.le))) hs.2.2.2.1 hs.2.2.1 hJ_lip (fun z hz ↦ hr_bdd z (hsub hz))
      (fun z hz ↦ hJ_bdd z (hsub hz)) hpoised).1

/-- **Local convex-domain variant of Section 3.2 `RSDFO-GN` complexity**: replaces global
`fderiv ℝ r` Lipschitzness by local `LJ`-Lipschitzness and uniform bounds on a convex set
`Ωdom ⊇ B(x_k, max 1 Qmax * Δ_k)` (`lem_ls_interp_fully_linear_local`). -/
theorem cor_rsdfogn_complexity_local {Λ LJ₀ LJ Qmax rMax JMax : ℝ}
    {Ωdom : Set (EuclideanSpace ℝ (Fin n))} (hΩ : Convex ℝ Ωdom)
    (hs : IsSmoothResidual r x₀ P.Δmax LJ₀) (hQmax : 0 ≤ Qmax) (hLJ : 0 ≤ LJ)
    (hJ_lip : LipschitzOnWith (Real.toNNReal LJ) (fderiv ℝ r) Ωdom)
    (hr_bdd : ∀ z ∈ Ωdom, ‖r z‖ ≤ rMax) (hJ_bdd : ∀ z ∈ Ωdom, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEfLocal p Λ LJ Qmax rMax ≤ P.κef)
    (hκeg : gnKappaEgLocal p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω))
    (hball : ∀ ω k, Metric.closedBall (trajGN ω k).x (max 1 Qmax * (trajGN ω k).Δ) ⊆ Ωdom)
    (hQ : ∀ ω k, ‖(trajGN ω k).Q‖ ≤ Qmax)
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN ∧ rsdfognSqrtKBound Pμ r x₀ trajGN ∧
      rsdfognEpsSqBound Pμ P r Λ trajGN ∧ rsdfognAlmostSureConvergence Pμ r trajGN := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  refine rsdfogn_complexity_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj (fun ω k hpoised ↦ ?_)
    hx_meas hQ_meas hcm_meas hev_meas hsketch
  have hx0 : (trajGN ω 0).x ∈ Ωdom := hball ω 0 (Metric.mem_closedBall_self
    (mul_nonneg (zero_le_one.trans (le_max_left 1 Qmax)) ((htraj ω).delta_pos hP 0).le))
  exact gnInterpModel_to_qFullyLinear ((htraj ω).delta_pos hP k).le hκef hκeg
    (lem_ls_interp_fully_linear_local hΩ (hball ω k) ((htraj ω).delta_pos hP k)
      ((htraj ω).delta_le_deltaMax hP k) (hQ ω k) hQmax ((norm_nonneg _).trans (hr_bdd _ hx0))
      ((norm_nonneg _).trans (hJ_bdd _ hx0)) hLJ (fun z _ ↦ hs.2.2.1.differentiable one_ne_zero z)
      hJ_lip hr_bdd hJ_bdd hpoised).1

/-- **Contractive-sketching (`‖Q_k‖ ≤ Qmax ≤ 1`) Section 3.2 `RSDFO-GN` complexity corollary**:
under `IsSmoothResidual` alone (without global `fderiv` Lipschitzness), `B(x_k, Δ_k)` lies
inside `extendedLevelSet`, yielding the full complexity, evaluation, expectation, and
almost-sure conclusions. -/
theorem cor_rsdfogn_complexity_of_norm_le_one {Λ LJ Qmax rMax JMax : ℝ}
    (hs : IsSmoothResidual r x₀ P.Δmax LJ) (hQmax₀ : 0 ≤ Qmax) (hQmax₁ : Qmax ≤ 1)
    (hr_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖r z‖ ≤ rMax)
    (hJ_bdd : ∀ z ∈ extendedLevelSet (lsObjective r) x₀ P.Δmax, ‖fderiv ℝ r z‖ ≤ JMax)
    (hκef : gnKappaEfLocal p Λ LJ Qmax rMax ≤ P.κef)
    (hκeg : gnKappaEgLocal p Λ LJ Qmax rMax JMax P.Δmax ≤ P.κeg)
    (hβ : P.βF ≤ c2Const P) (hγ : (P.γmin ^ 2)⁻¹ < P.γinc) {δ_S : ℝ} (hδS₀ : 0 ≤ δ_S)
    (hδS₁ : δ_S < 1 / (1 + 2 * C4Const P)) {trajGN : Ω → ℕ → RSDFOGNState n p}
    (htraj : ∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω)) (hQ : ∀ ω k, ‖(trajGN ω k).Q‖ ≤ Qmax)
    (hx_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).x)
    (hQ_meas : ∀ j, Measurable fun ω ↦ (trajGN ω j).Q)
    (hcm_meas : ∀ j, MeasurableSet {ω | (trajGN ω j).checkModel = false})
    (hev_meas : ∀ j, Measurable fun ω ↦ rsdfognStepEvals P r Λ (trajGN ω j))
    (hsketch : ∀ k : ℕ, ∀ (S : Set (Fin k → RSDFOGNState n p)),
      let H := (fun ω (i : Fin k) ↦ trajGN ω i) ⁻¹' S
      H ⊆ {ω | (trajGN ω k).checkModel = false} → (1 - δ_S) * Pμ.real H ≤ Pμ.real
        (H ∩ {ω | IsWellAligned P.αQ (lsObjective r) (trajGN ω k).Q (trajGN ω k).x})) :
    rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN ∧ rsdfognSqrtKBound Pμ r x₀ trajGN ∧
      rsdfognEpsSqBound Pμ P r Λ trajGN ∧ rsdfognAlmostSureConvergence Pμ r trajGN := by
  obtain ⟨_, _, hf⟩ := hs.to_isSmoothObjective
  have hx0 := self_mem_extendedLevelSet (lsObjective r) x₀ hP.Δmax_pos.le
  refine rsdfogn_complexity_of_sound hP hf hβ hγ hδS₀ hδS₁ htraj (fun ω k hpoised ↦ ?_)
    hx_meas hQ_meas hcm_meas hev_meas hsketch
  have hsub := closedBall_subset_extendedLevelSet ((htraj ω).f_le_init hP k)
    ((htraj ω).delta_le_deltaMax hP k)
  exact gnInterpModel_to_qFullyLinear ((htraj ω).delta_pos hP k).le hκef hκeg
    (lem_ls_interp_fully_linear_local (convex_closedBall _ _)
      (by rw [max_eq_left hQmax₁, one_mul]) ((htraj ω).delta_pos hP k)
      ((htraj ω).delta_le_deltaMax hP k) (hQ ω k) hQmax₀ ((norm_nonneg _).trans (hr_bdd _ hx0))
      ((norm_nonneg _).trans (hJ_bdd _ hx0)) hs.2.2.2.1
      (fun z _ ↦ hs.2.2.1.differentiable one_ne_zero z) (hs.2.2.2.2.mono hsub)
      (fun z hz ↦ hr_bdd z (hsub hz)) (fun z hz ↦ hJ_bdd z (hsub hz)) hpoised).1

end MainComplexity
end
end RSDFOGNComplexity

/-! ### End-to-End Instantiation on `exists_joint_intended_domain_stochastic_witness` -/

section IntendedDomainInstantiation
public section

/-- **End-to-end instantiation of Section 3.2 `RSDFO-GN` complexity on the `1 ≤ p < n`
Kane–Nelson `$s$-hashing` JLT stochastic trajectory (`IntendedDomainWitness`)**: establishes all
concrete `eq_high_prob3_ls`, `eq_high_prob4_ls`, `(p + 1)` evaluation complexity, expected
complexity, and almost-sure convergence conclusions with zero unverified assumptions. -/
theorem intended_domain_rsdfogn_complexity_holds :
    ∃ (s p n : ℕ),
      let Code := Fin n → Fin (hashingSubsets p s).card × (Fin p → Bool)
      let Pμ : Measure (ℕ → Code) :=
        Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun _ : Fin n ↦ uniformOn Set.univ
      ∃ (P : RSDFOParams) (δ_S Λ : ℝ) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
        (x₀ : EuclideanSpace ℝ (Fin n)) (trajGN : (ℕ → Code) → ℕ → RSDFOGNState n p),
        1 ≤ s ∧ s ≤ p ∧ 1 ≤ p ∧ p < n ∧ 1 < Λ ∧ IsProbabilityMeasure Pμ ∧
        0 < lsObjective r x₀ ∧ gradient (lsObjective r) x₀ ≠ 0 ∧
        (∀ ω, IsRSDFOGNTrajectory P r Λ x₀ (trajGN ω)) ∧
        rsdfognFiniteHorizonBound Pμ P r x₀ Λ δ_S trajGN ∧
        rsdfognSqrtKBound Pμ r x₀ trajGN ∧
        rsdfognEpsSqBound Pμ P r Λ trajGN ∧
        rsdfognAlmostSureConvergence Pμ r trajGN := by
  obtain ⟨s, p, n, P, δ_S, Λ, r, x₀, trajGN, hs1, hsp, hp1, hpn, hΛ, hPμ, hP, hβ, hγ,
    hδ₀, hδ₁, hf₀, hg₀, hs_res, hJ_lip, hbdd, hκef, hκeg, _, htrajGN, _, hQ, _,
    hx_meas, hQ_meas, hcm_meas, hev_meas, hsketch, _⟩ :=
    exists_joint_intended_domain_stochastic_witness
  have hQmax : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  let _ := hPμ
  exact ⟨s, p, n, P, δ_S, Λ, r, x₀, trajGN, hs1, hsp, hp1, hpn, hΛ, hPμ, hf₀, hg₀, htrajGN,
    cor_rsdfogn_complexity hP hs_res hJ_lip hQmax (fun z hz ↦ (hbdd z hz).1)
      (fun z hz ↦ (hbdd z hz).2) hκef hκeg hβ hγ hδ₀.le hδ₁ htrajGN hQ hx_meas hQ_meas
      hcm_meas hev_meas hsketch⟩

end
end IntendedDomainInstantiation

end Papers.arxiv_2102_12016
