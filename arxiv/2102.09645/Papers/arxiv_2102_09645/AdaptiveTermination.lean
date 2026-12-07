/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Dubois-Taine, Sharan Vaswani, Reza
   Babanezhad, Mark Schmidt, Simon Lacoste-Julien, "SVRG Meets AdaGrad: Painless Variance
   Reduction", arXiv:2102.09645 (v2), https://arxiv.org/abs/2102.09645. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09645.AdaSVRG
public import Papers.arxiv_2102_09645.PhaseTransition

import Mathlib.Analysis.Normed.Module.Convex

/-!
# Adaptive Termination of AdaSVRG and Joint Non-Vacuity Witness

Formalization of AdaSVRG with adaptive-sized inner loops (`thm:adasvrg-at`,
`thm:adasvrg-at-general`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), from Section 4 (`Adaptive-Termination.tex`) and Appendix H
(`Proofs-AdaSVRG.tex`) of *SVRG Meets AdaGrad: Painless Variance Reduction*
(`arXiv:2102.09645v2`), together with a non-trivial joint non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2102_09645.thm_adasvrg_at_b1_scalar`,
  `Papers.arxiv_2102_09645.thm_adasvrg_at_b1_matrix`: unconditional repaired `(3 / 4)^K` vs.
  `(3 / 4) * ε` plateau bounds for fixed inner-loop sizes `m ≥ ν / ε` (`ε > 0`).
* `Papers.arxiv_2102_09645.thm_adasvrg_at_b1_scalar_of_ge`,
  `Papers.arxiv_2102_09645.thm_adasvrg_at_b1_matrix_of_ge`: conditional `(3 / 4)^K` linear
  convergence bounds when expected suboptimality remains at least `ε` before `K`.
* `Papers.arxiv_2102_09645.thm_adasvrg_at_b2_scalar`,
  `Papers.arxiv_2102_09645.thm_adasvrg_at_b2_matrix`: adaptive state-dependent inner-loop
  length `m(w) = ⌈ν / (f(w) - f*)⌉₊` Markov expectation bounds via
  `adaSVRGAdaptiveExpectation`.
* `Papers.arxiv_2102_09645.exists_nontrivial_joint_witness`: concrete two-component convex
  smooth finite-sum witness on `Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` satisfying all
  joint hypotheses of the AdaSVRG, adaptive-termination, and phase-transition theorems.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2102_09645

/-! ### Shared Algebraic Root Identity and One-Step Contraction Helpers -/

private lemma adaptive_root_identity {a γ : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) :
    let s : ℝ := (2 * a + Real.sqrt (16 * a ^ 2 + 12 * a * γ)) / 3
    let ν : ℝ := s ^ 2
    0 < s ∧ 0 < ν ∧ Real.sqrt ν = s ∧ (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4 := by
  intro s ν
  have hdisc : 0 ≤ 16 * a ^ 2 + 12 * a * γ := by positivity
  have hs_pos : 0 < s := by
    dsimp only [s]
    have hsqrt : 0 ≤ Real.sqrt (16 * a ^ 2 + 12 * a * γ) := Real.sqrt_nonneg _
    linarith
  have hν_pos : 0 < ν := sq_pos_of_pos hs_pos
  have hsqrt_ν : Real.sqrt ν = s := Real.sqrt_sq hs_pos.le
  have h3s : (3 * s - 2 * a) ^ 2 = 16 * a ^ 2 + 12 * a * γ := by
    dsimp only [s]
    rw [show 3 * ((2 * a + Real.sqrt (16 * a ^ 2 + 12 * a * γ)) / 3) - 2 * a =
      Real.sqrt (16 * a ^ 2 + 12 * a * γ) by ring, Real.sq_sqrt hdisc]
  have h4 : 4 * (a ^ 2 + a * s + a * γ) = 3 * ν := by
    dsimp only [ν]
    linarith
  have hfrac : (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4 := by
    rw [hsqrt_ν, div_eq_div_iff hν_pos.ne' (by norm_num)]
    linarith
  exact ⟨hs_pos, hν_pos, hsqrt_ν, hfrac⟩

private lemma adaNuScalar_root_spec {ρ : ℝ} (hρ : 0 < ρ) :
    0 < adaNuScalar ρ ∧ (ρ ^ 2 + ρ * Real.sqrt (adaNuScalar ρ)) / adaNuScalar ρ = 3 / 4 := by
  have hid := adaptive_root_identity hρ le_rfl
  have h16 : Real.sqrt (16 * ρ ^ 2 + 12 * ρ * 0) = 4 * ρ := by
    rw [mul_zero, add_zero, show (16 : ℝ) * ρ ^ 2 = (4 * ρ) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  have hnu : ((2 * ρ + Real.sqrt (16 * ρ ^ 2 + 12 * ρ * 0)) / 3) ^ 2 = adaNuScalar ρ := by
    rw [h16, adaNuScalar_def]
    ring
  rcases hid with ⟨_, hν, _, hroot⟩
  rw [hnu] at hν hroot
  exact ⟨hν, by simpa [mul_zero, add_zero] using hroot⟩

private lemma adaNuMat_root_spec {ρ' : ℝ} (hρ' : 0 < ρ') (d : ℕ) (δ Lmax : ℝ) :
    let γ : ℝ := Real.sqrt ((d : ℝ) * δ / (4 * Lmax))
    0 ≤ γ ∧ 0 < adaNuMat ρ' d δ Lmax ∧
      (ρ' ^ 2 + ρ' * Real.sqrt (adaNuMat ρ' d δ Lmax) + ρ' * γ) /
        adaNuMat ρ' d δ Lmax = 3 / 4 := by
  intro γ
  have hγ : 0 ≤ γ := Real.sqrt_nonneg _
  have hid := adaptive_root_identity hρ' hγ
  have hnu : ((2 * ρ' + Real.sqrt (16 * ρ' ^ 2 + 12 * ρ' * γ)) / 3) ^ 2 =
      adaNuMat ρ' d δ Lmax := by
    rw [adaNuMat_def]
  rcases hid with ⟨_, hν, _, hroot⟩
  rw [hnu] at hν hroot
  exact ⟨hγ, hν, hroot⟩

private lemma step_le_three_fourths_of_le {a γ ν ε m : ℝ}
    (ha : 0 < a) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hroot : (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4)
    {ΔCurr ΔNext : ℝ}
    (hstep : ΔNext ≤ (a ^ 2 + a * γ) / m + a * Real.sqrt ΔCurr / Real.sqrt m)
    (hε : 0 < ε) (hm : ν / ε ≤ m) :
    ΔNext ≤ (3 / 4 : ℝ) * max ΔCurr ε := by
  set M : ℝ := max ΔCurr ε
  have hεM : ε ≤ M := le_max_right ΔCurr ε
  have hΔM : ΔCurr ≤ M := le_max_left ΔCurr ε
  have hM_pos : 0 < M := lt_of_lt_of_le hε hεM
  have hνM_pos : 0 < ν / M := div_pos hν hM_pos
  have hm_ge : ν / M ≤ m := (div_le_div_of_nonneg_left hν.le hε hεM).trans hm
  have hm_pos : 0 < m := lt_of_lt_of_le hνM_pos hm_ge
  have hν_le_mM : ν ≤ m * M := (div_le_iff₀ hM_pos).1 hm_ge
  have hterm1 : (a ^ 2 + a * γ) / m ≤ (a ^ 2 + a * γ) * M / ν := by
    rw [div_le_div_iff₀ hm_pos hν]
    have hnn : 0 ≤ a ^ 2 + a * γ := by positivity
    calc (a ^ 2 + a * γ) * ν
        ≤ (a ^ 2 + a * γ) * (m * M) := mul_le_mul_of_nonneg_left hν_le_mM hnn
      _ = (a ^ 2 + a * γ) * M * m := by ring
  have hsqrt_ν_pos : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hsqrt_M_pos : 0 < Real.sqrt M := Real.sqrt_pos.2 hM_pos
  have hsqrt_ge : Real.sqrt ν / Real.sqrt M ≤ Real.sqrt m := by
    rw [← Real.sqrt_div hν.le]
    exact Real.sqrt_le_sqrt hm_ge
  have hsqrt_num : Real.sqrt ΔCurr ≤ Real.sqrt M := Real.sqrt_le_sqrt hΔM
  have hterm2 : a * Real.sqrt ΔCurr / Real.sqrt m ≤ (a * Real.sqrt ν) * M / ν := by
    have h1 :
        a * Real.sqrt ΔCurr / Real.sqrt m ≤ a * Real.sqrt M / (Real.sqrt ν / Real.sqrt M) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsqrt_num ha.le)
        (div_pos hsqrt_ν_pos hsqrt_M_pos) hsqrt_ge
    refine h1.trans_eq ?_
    calc a * Real.sqrt M / (Real.sqrt ν / Real.sqrt M)
        = a * (Real.sqrt M * Real.sqrt M) / Real.sqrt ν := by
          field_simp [hsqrt_ν_pos.ne', hsqrt_M_pos.ne']
      _ = a * M / Real.sqrt ν := by rw [Real.mul_self_sqrt hM_pos.le]
      _ = (a * Real.sqrt ν) * M / (Real.sqrt ν * Real.sqrt ν) := by
          field_simp [hsqrt_ν_pos.ne']
      _ = (a * Real.sqrt ν) * M / ν := by rw [Real.mul_self_sqrt hν.le]
  have hsum : (a ^ 2 + a * γ) / m + a * Real.sqrt ΔCurr / Real.sqrt m ≤
      ((a ^ 2 + a * Real.sqrt ν + a * γ) / ν) * M := by
    have : ((a ^ 2 + a * Real.sqrt ν + a * γ) / ν) * M =
        (a ^ 2 + a * γ) * M / ν + (a * Real.sqrt ν) * M / ν := by ring
    linarith
  rw [hroot] at hsum
  exact hstep.trans hsum

/-! ### Case (b1): Fixed Inner-Loop Size `m ≥ ν / ε` -/

private lemma b1_seq_induction {K : ℕ} {a γ ν ε m : ℝ} {Δ : ℕ → ℝ}
    (ha : 0 < a) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hroot : (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4)
    (hε : 0 < ε) (hm : ν / ε ≤ m)
    (hstep : ∀ k < K, Δ (k + 1) ≤ (a ^ 2 + a * γ) / m + a * Real.sqrt (Δ k) / Real.sqrt m) :
    (∀ k ≤ K, Δ k ≤ max ((3 / 4 : ℝ) ^ k * Δ 0) (3 / 4 * ε)) ∧
      ((∀ k < K, ε ≤ Δ k) → ∀ k ≤ K, Δ k ≤ (3 / 4 : ℝ) ^ k * Δ 0) := by
  refine ⟨?_, ?_⟩
  · intro k hk
    induction k with
    | zero =>
      rw [pow_zero, one_mul]
      exact le_max_left _ _
    | succ k ih =>
      have hkK : k < K := hk
      have ih' := ih hkK.le
      have h1 := step_le_three_fourths_of_le ha hγ hν hroot (hstep k hkK) hε hm
      have h34_le : (3 / 4 : ℝ) * ε ≤ ε := by linarith
      have hmax : max (Δ k) ε ≤ max ((3 / 4 : ℝ) ^ k * Δ 0) ε :=
        max_le (ih'.trans (max_le_max_left _ h34_le)) (le_max_right _ _)
      refine h1.trans ((mul_le_mul_of_nonneg_left hmax (by norm_num)).trans_eq ?_)
      rw [mul_max_of_nonneg _ _ (by norm_num), ← mul_assoc, ← pow_succ']
  · intro hge k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hkK : k < K := hk
      have ih' := ih hkK.le
      have h1 := step_le_three_fourths_of_le ha hγ hν hroot (hstep k hkK) hε hm
      rw [max_eq_left (hge k hkK)] at h1
      refine h1.trans ((mul_le_mul_of_nonneg_left ih' (by norm_num)).trans_eq ?_)
      rw [← mul_assoc, ← pow_succ']

private lemma thm_adasvrg_at_b1_core {d n K m : ℕ} (hn : 0 < n) (v : AdaVariant)
    (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℕ → ℝ) (δ : ℝ) (wStar w₀ : EuclideanSpace ℝ (Fin d))
    {a γ ν ε : ℝ} (ha : 0 < a) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hroot : (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4)
    (hε : 0 < ε) (hm : ν / ε ≤ (m : ℝ))
    (hstep : 0 < m → ∀ k < K,
      let fObj := TauCeti.finiteSumObj f
      let μ := unifMeasure (Fin K → Fin m → Fin n)
      ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω (k + 1)) - fObj wStar) ∂μ ≤
        (a ^ 2 + a * γ) / m +
          a * Real.sqrt (∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k) - fObj wStar) ∂μ) /
            Real.sqrt m) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    (∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
        max ((3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) (3 / 4 * ε)) ∧
      ((∀ k < K, ε ≤ ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k) - fObj wStar) ∂μ) →
        ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
          (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) := by
  intro fObj μ
  have hm_pos : 0 < m := Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hν hε) hm)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  have : Nonempty (Fin K → Fin m → Fin n) := inferInstance
  have : IsProbabilityMeasure μ := isProbabilityMeasure_unifMeasure _
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k) - fObj wStar) ∂μ
  have hΔ0 : Δ 0 = fObj w₀ - fObj wStar := by
    simp only [Δ, adaSVRGOuterSeq_zero]
    rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hind := b1_seq_induction (K := K) (Δ := Δ) ha hγ hν hroot hε hm (hstep hm_pos)
  exact ⟨by simpa [Δ, hΔ0] using hind.1 K le_rfl,
    fun hge ↦ by simpa [Δ, hΔ0] using hind.2 hge K le_rfl⟩

private lemma thm_adasvrg_at_b1_scalar_both {d n K m : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuScalar (adaRhoRange D ηMin ηMax Lmax) / ε ≤ (m : ℝ)) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    (∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
        max ((3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) (3 / 4 * ε)) ∧
      ((∀ k < K, ε ≤ ∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω k) - fObj wStar) ∂μ) →
        ∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
          (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) := by
  have hρ_pos : 0 < adaRhoRange D ηMin ηMax Lmax := adaRhoRange_pos hηMin hη_le hL
  obtain ⟨hν_pos, hroot⟩ := adaNuScalar_root_spec hρ_pos
  refine thm_adasvrg_at_b1_core hn .scalar X f g η δ wStar w₀ hρ_pos le_rfl hν_pos
    (by simpa [mul_zero, add_zero] using hroot) hε hm fun hm_pos k hk ↦ ?_
  have hs := adaSVRGOuterSeq_step_expected_le_scalar hn hm_pos hXcl hXconv hdiam hL hconv
    hsmooth hmin hwStar δ hηMin hη_le hη hw₀ ⟨k, hk⟩
  simpa [mul_zero, add_zero] using hs

private lemma thm_adasvrg_at_b1_matrix_both {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuMat (adaRhoPrimeRange D ηMin ηMax d Lmax) d δ Lmax / ε ≤ (m : ℝ)) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    (∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
        max ((3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) (3 / 4 * ε)) ∧
      ((∀ k < K, ε ≤ ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω k) - fObj wStar) ∂μ) →
        ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
          (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) := by
  have hρ'_pos : 0 < adaRhoPrimeRange D ηMin ηMax d Lmax :=
    adaRhoPrimeRange_pos hd hηMin hη_le hL
  obtain ⟨hγ, hν_pos, hroot⟩ := adaNuMat_root_spec hρ'_pos d δ Lmax
  refine thm_adasvrg_at_b1_core hn v X f g η δ wStar w₀ hρ'_pos hγ hν_pos hroot hε hm
    fun hm_pos k hk ↦ ?_
  exact adaSVRGOuterSeq_step_expected_le_matrix hn hm_pos hv hXcl hXconv hdiam hL hconv
    hsmooth hmin hwStar hηMin hη_le hη hδ hw₀ ⟨k, hk⟩

/-- **Theorem `thm:adasvrg-at` / `thm:adasvrg-at-general` (scalar variant, case b1,
unconditional repaired bound)** (`Adaptive-Termination.tex:7-13`, `Proofs-AdaSVRG.tex:440-498`):
for bounded step sizes `η k ∈ [ηMin, ηMax]` and fixed inner-loop size `m ≥ 4 ρ^2 / ε` (`ε > 0`),
`E[f(w_K) - f*] ≤ max ((3 / 4)^K * (f(w₀) - f*), (3 / 4) * ε)`. -/
theorem thm_adasvrg_at_b1_scalar {d n K m : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuScalar (adaRhoRange D ηMin ηMax Lmax) / ε ≤ (m : ℝ)) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
      max ((3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) (3 / 4 * ε) :=
  (thm_adasvrg_at_b1_scalar_both hn hXcl hXconv hdiam hL hconv hsmooth hmin hwStar δ hηMin
    hη_le hη hw₀ hε hm).1

/-- **Theorem `thm:adasvrg-at-general` (diagonal and full-matrix variants, case b1,
unconditional repaired bound)** (`Proofs-AdaSVRG.tex:440-503`): for `0 < d`, `v ≠ .scalar`,
`0 < δ`, bounded step sizes `η k ∈ [ηMin, ηMax]`, and fixed inner-loop size `m ≥ ν / ε`
(`ε > 0`), `E[f(w_K) - f*] ≤ max ((3 / 4)^K * (f(w₀) - f*), (3 / 4) * ε)`. -/
theorem thm_adasvrg_at_b1_matrix {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuMat (adaRhoPrimeRange D ηMin ηMax d Lmax) d δ Lmax / ε ≤ (m : ℝ)) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
      max ((3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar)) (3 / 4 * ε) :=
  (thm_adasvrg_at_b1_matrix_both hd hn hv hXcl hXconv hdiam hL hconv hsmooth hmin hwStar hηMin
    hη_le hη hδ hw₀ hε hm).1

/-- **Theorem `thm:adasvrg-at` / `thm:adasvrg-at-general` (scalar variant, case b1,
conditional exact linear rate)** (`Adaptive-Termination.tex:7-13`,
`Proofs-AdaSVRG.tex:486-498`): when `ε ≤ E[f(w_k) - f*]` for all `k < K`,
`E[f(w_K) - f*] ≤ (3 / 4)^K * (f(w₀) - f*)`. -/
theorem thm_adasvrg_at_b1_scalar_of_ge {d n K m : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuScalar (adaRhoRange D ηMin ηMax Lmax) / ε ≤ (m : ℝ))
    (hge : ∀ k < K, ε ≤ ∫ ω : Fin K → Fin m → Fin n,
      (TauCeti.finiteSumObj f (adaSVRGOuterSeq .scalar X g η δ w₀ ω k) -
        TauCeti.finiteSumObj f wStar) ∂(unifMeasure (Fin K → Fin m → Fin n))) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq .scalar X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
      (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar) :=
  (thm_adasvrg_at_b1_scalar_both hn hXcl hXconv hdiam hL hconv hsmooth hmin hwStar δ hηMin
    hη_le hη hw₀ hε hm).2 hge

/-- **Theorem `thm:adasvrg-at-general` (diagonal and full-matrix variants, case b1,
conditional exact linear rate)** (`Proofs-AdaSVRG.tex:486-503`): when `ε ≤ E[f(w_k) - f*]`
for all `k < K` and `0 < d`, `E[f(w_K) - f*] ≤ (3 / 4)^K * (f(w₀) - f*)`. -/
theorem thm_adasvrg_at_b1_matrix_of_ge {d n K m : ℕ} (hd : 0 < d) (hn : 0 < n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X)
    {ε : ℝ} (hε : 0 < ε)
    (hm : adaNuMat (adaRhoPrimeRange D ηMin ηMax d Lmax) d δ Lmax / ε ≤ (m : ℝ))
    (hge : ∀ k < K, ε ≤ ∫ ω : Fin K → Fin m → Fin n,
      (TauCeti.finiteSumObj f (adaSVRGOuterSeq v X g η δ w₀ ω k) -
        TauCeti.finiteSumObj f wStar) ∂(unifMeasure (Fin K → Fin m → Fin n))) :
    let fObj := TauCeti.finiteSumObj f
    let μ := unifMeasure (Fin K → Fin m → Fin n)
    ∫ ω, (fObj (adaSVRGOuterSeq v X g η δ w₀ ω K) - fObj wStar) ∂μ ≤
      (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar) :=
  (thm_adasvrg_at_b1_matrix_both hd hn hv hXcl hXconv hdiam hL hconv hsmooth hmin hwStar hηMin
    hη_le hη hδ hw₀ hε hm).2 hge

/-! ### Case (b2): State-Dependent Inner-Loop Size `m(w) = ⌈ν / (f(w) - f*)⌉₊` -/

private lemma adaSVRGOuter_step_range_scalar {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η₀ ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη : η₀ ∈ Icc ηMin ηMax)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let fObj := TauCeti.finiteSumObj f
    ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter .scalar X g η₀ δ w ω) - fObj wStar)
        ∂(unifMeasure (Fin m → Fin n)) ≤
      (ρ ^ 2 + ρ * 0) / m + ρ * Real.sqrt (fObj w - fObj wStar) / Real.sqrt m := by
  intro ρ fObj
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hηMin hη.1
  have hbase := lemma_adasvrg_outerloop_scalar hn hm hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hη₀ δ hw
  have hle : adaRho D η₀ Lmax ≤ ρ := adaRho_le_adaRhoRange hηMin hη
  have hnn : 0 ≤ adaRho D η₀ Lmax := adaRho_nonneg hη₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : adaRho D η₀ Lmax ^ 2 / m ≤ (ρ ^ 2 + ρ * 0) / m := by
    rw [mul_zero, add_zero]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) hm_pos.le
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (fObj w - fObj wStar)))
    (Real.sqrt_nonneg (m : ℝ))
  linarith

private lemma adaSVRGOuter_step_range_matrix {d n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η₀ ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη : η₀ ∈ Icc ηMin ηMax) (hδ : 0 < δ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ X) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let fObj := TauCeti.finiteSumObj f
    ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter v X g η₀ δ w ω) - fObj wStar)
        ∂(unifMeasure (Fin m → Fin n)) ≤
      (ρ' ^ 2 + ρ' * Real.sqrt ((d : ℝ) * δ / (4 * Lmax))) / m +
        ρ' * Real.sqrt (fObj w - fObj wStar) / Real.sqrt m := by
  intro ρ' fObj
  have hη₀ : 0 < η₀ := lt_of_lt_of_le hηMin hη.1
  have hbase := lemma_adasvrg_outerloop_matrix hn hm hv hXcl hXconv hdiam hL hconv hsmooth hmin
    hwStar hη₀ hδ hw
  have hle : adaRhoPrime D η₀ d Lmax ≤ ρ' := adaRhoPrime_le_adaRhoPrimeRange hηMin hη d Lmax
  have hnn : 0 ≤ adaRhoPrime D η₀ d Lmax := adaRhoPrime_nonneg hη₀ d Lmax
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 := div_le_div_of_nonneg_right (add_le_add (pow_le_pow_left₀ hnn hle 2)
    (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg ((d : ℝ) * δ / (4 * Lmax))))) hm_pos.le
  have h2 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (fObj w - fObj wStar)))
    (Real.sqrt_nonneg (m : ℝ))
  linarith

private lemma adaptive_outer_step_le_three_fourths {d n : ℕ} (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (η₀ δ : ℝ) {a γ ν : ℝ}
    (ha : 0 < a) (hγ : 0 ≤ γ) (hν : 0 < ν)
    (hroot : (a ^ 2 + a * Real.sqrt ν + a * γ) / ν = 3 / 4)
    {w : EuclideanSpace ℝ (Fin d)}
    (houter : ∀ m : ℕ, 0 < m →
      ∫ ω : Fin m → Fin n,
          (TauCeti.finiteSumObj f (adaSVRGOuter v X g η₀ δ w ω) - TauCeti.finiteSumObj f wStar)
            ∂(unifMeasure (Fin m → Fin n)) ≤
        (a ^ 2 + a * γ) / m +
          a * Real.sqrt (TauCeti.finiteSumObj f w - TauCeti.finiteSumObj f wStar) /
            Real.sqrt m) :
    let fObj := TauCeti.finiteSumObj f
    let m := adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν w
    ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter v X g η₀ δ w ω) - fObj wStar)
        ∂(unifMeasure (Fin m → Fin n)) ≤
      (3 / 4 : ℝ) * (fObj w - fObj wStar) := by
  intro fObj m
  by_cases hlt : fObj wStar < fObj w
  · set Δ : ℝ := fObj w - fObj wStar
    have hΔ_pos : 0 < Δ := sub_pos.2 hlt
    have hm_eq : m = Nat.ceil (ν / Δ) := by
      dsimp only [m, Δ]
      rw [adaSVRGAdaptiveInnerLen_def, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
    have hm_pos : 0 < m := by rw [hm_eq]; exact Nat.ceil_pos.2 (div_pos hν hΔ_pos)
    have hm_le : ν / Δ ≤ (m : ℝ) := by rw [hm_eq]; exact Nat.le_ceil _
    simpa only [max_self] using
      step_le_three_fourths_of_le ha hγ hν hroot (houter m hm_pos) hΔ_pos hm_le
  · have heq : fObj w = fObj wStar := le_antisymm (not_lt.1 hlt) (hmin (mem_univ w))
    have hm0 : m = 0 := by
      dsimp only [m]
      rw [adaSVRGAdaptiveInnerLen_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)]
    have hfun : (fun ω : Fin m → Fin n ↦ fObj (adaSVRGOuter v X g η₀ δ w ω) - fObj wStar) =
        fun _ ↦ (0 : ℝ) := by
      ext ω; rw [adaSVRGOuter_def, ite_eq_left_iff.mpr (fun h ↦ absurd hm0 h), heq, sub_self]
    rw [hfun, integral_zero, heq, sub_self, mul_zero]

private lemma adaptive_expectation_induction {d n : ℕ} (hn : 0 < n) (v : AdaVariant)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {wStar : EuclideanSpace ℝ (Fin d)}
    (η : ℕ → ℝ) {ηMin ηMax δ : ℝ} (hδ : v ≠ .scalar → 0 < δ) (ν : ℝ)
    (hstep_all : ∀ k₀ (w : EuclideanSpace ℝ (Fin d)), w ∈ X → η k₀ ∈ Icc ηMin ηMax →
      let fObj := TauCeti.finiteSumObj f
      let m := adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν w
      ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter v X g (η k₀) δ w ω) - fObj wStar)
          ∂(unifMeasure (Fin m → Fin n)) ≤
        (3 / 4 : ℝ) * (fObj w - fObj wStar)) :
    ∀ K k₀ (w : EuclideanSpace ℝ (Fin d)), w ∈ X →
      (∀ r < K, η (k₀ + r) ∈ Icc ηMin ηMax) →
      let fObj := TauCeti.finiteSumObj f
      adaSVRGAdaptiveExpectation v X g η δ
          (adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν) k₀
          (fun u ↦ fObj u - fObj wStar) K w ≤
        (3 / 4 : ℝ) ^ K * (fObj w - fObj wStar) := by
  intro K
  induction K with
  | zero => intro k₀ w _ _; simp
  | succ K ih =>
    intro k₀ w hw hη fObj
    let mOf := adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν
    rw [adaSVRGAdaptiveExpectation_succ]
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have : IsProbabilityMeasure (unifMeasure (Fin (mOf w) → Fin n)) :=
      isProbabilityMeasure_unifMeasure _
    have hη_tail : ∀ r < K, η (k₀ + 1 + r) ∈ Icc ηMin ηMax := fun r hr ↦ by
      simpa [add_assoc, add_comm 1 r] using hη (r + 1) (by omega)
    have hpt : ∀ ω : Fin (mOf w) → Fin n,
        adaSVRGAdaptiveExpectation v X g η δ mOf (k₀ + 1) (fun u ↦ fObj u - fObj wStar) K
            (adaSVRGOuter v X g (η k₀) δ w ω) ≤
          (3 / 4 : ℝ) ^ K * (fObj (adaSVRGOuter v X g (η k₀) δ w ω) - fObj wStar) :=
      fun ω ↦ ih (k₀ + 1) _ (adaSVRGOuter_mem v hXcl hXconv g (η k₀) δ hδ hw ω) hη_tail
    have hint :
        ∫ ω : Fin (mOf w) → Fin n,
            adaSVRGAdaptiveExpectation v X g η δ mOf (k₀ + 1) (fun u ↦ fObj u - fObj wStar) K
              (adaSVRGOuter v X g (η k₀) δ w ω) ∂(unifMeasure (Fin (mOf w) → Fin n)) ≤
          (3 / 4 : ℝ) ^ K *
            ∫ ω : Fin (mOf w) → Fin n,
              (fObj (adaSVRGOuter v X g (η k₀) δ w ω) - fObj wStar)
                ∂(unifMeasure (Fin (mOf w) → Fin n)) := by
      have hm := MeasureTheory.integral_mono (μ := unifMeasure (Fin (mOf w) → Fin n))
        Integrable.of_finite Integrable.of_finite hpt
      simpa only [integral_const_mul] using hm
    have hstep := hstep_all k₀ w hw (by simpa using hη 0 (Nat.zero_lt_succ K))
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ K)
    refine hint.trans (hmul.trans_eq ?_)
    dsimp only [fObj]; rw [pow_succ]; ring

/-- **Theorem `thm:adasvrg-at` / `thm:adasvrg-at-general` (scalar variant, case b2)**
(`Adaptive-Termination.tex:7-13`, `Proofs-AdaSVRG.tex:440-498`): for bounded step sizes
`η k ∈ [ηMin, ηMax]` and state-dependent inner-loop length `m(w) = ⌈4 ρ^2 / (f(w) - f*)⌉₊`
(`0` when `f(w) = f*`), `adaSVRGAdaptiveExpectation` decays as `(3 / 4)^K * (f(w₀) - f*)`. -/
theorem thm_adasvrg_at_b2_scalar {d n K : ℕ} (hn : 0 < n)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax : ℝ} (δ : ℝ)
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ := adaRhoRange D ηMin ηMax Lmax
    let ν := adaNuScalar ρ
    let fObj := TauCeti.finiteSumObj f
    adaSVRGAdaptiveExpectation .scalar X g η δ
        (adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν) 0
        (fun u ↦ fObj u - fObj wStar) K w₀ ≤
      (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar) := by
  intro ρ ν fObj
  have hρ_pos : 0 < ρ := adaRhoRange_pos hηMin hη_le hL
  obtain ⟨hν_pos, hroot⟩ := adaNuScalar_root_spec hρ_pos
  have hroot' : (ρ ^ 2 + ρ * Real.sqrt ν + ρ * 0) / ν = 3 / 4 := by
    simpa [mul_zero, add_zero] using hroot
  have hstep_all : ∀ k₀ (w : EuclideanSpace ℝ (Fin d)), w ∈ X → η k₀ ∈ Icc ηMin ηMax →
      let m := adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν w
      ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter .scalar X g (η k₀) δ w ω) - fObj wStar)
          ∂(unifMeasure (Fin m → Fin n)) ≤
        (3 / 4 : ℝ) * (fObj w - fObj wStar) := by
    intro k₀ w hw hηk₀
    exact adaptive_outer_step_le_three_fourths .scalar hmin (η k₀) δ hρ_pos le_rfl hν_pos hroot'
      fun m hm ↦ adaSVRGOuter_step_range_scalar hn hm hXcl hXconv hdiam hL hconv hsmooth hmin
        hwStar δ hηMin hηk₀ hw
  exact adaptive_expectation_induction hn .scalar hXcl hXconv η (fun h ↦ absurd rfl h) ν
    hstep_all K 0 w₀ hw₀ (by simpa using hη)

/-- **Theorem `thm:adasvrg-at-general` (diagonal and full-matrix variants, case b2)**
(`Proofs-AdaSVRG.tex:440-503`): for `0 < d`, `v ≠ .scalar`, `0 < δ`, bounded step sizes
`η k ∈ [ηMin, ηMax]`, and state-dependent inner-loop length `m(w) = ⌈ν / (f(w) - f*)⌉₊`
(`0` when `f(w) = f*`), `adaSVRGAdaptiveExpectation` decays as `(3 / 4)^K * (f(w₀) - f*)`. -/
theorem thm_adasvrg_at_b2_matrix {d n K : ℕ} (hd : 0 < d) (hn : 0 < n)
    {v : AdaVariant} (hv : v ≠ .scalar)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hXcl : IsClosed X) (hXconv : Convex ℝ X)
    {D : ℝ} (hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D)
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Lmax : ℝ} (hL : 0 < Lmax)
    (hconv : ∀ i : Fin n, ConvexOn ℝ univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad Lmax (f i) (g i))
    {wStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar)
    (hwStar : wStar ∈ X) {η : ℕ → ℝ} {ηMin ηMax δ : ℝ}
    (hηMin : 0 < ηMin) (hη_le : ηMin ≤ ηMax) (hη : ∀ k < K, η k ∈ Icc ηMin ηMax)
    (hδ : 0 < δ) {w₀ : EuclideanSpace ℝ (Fin d)} (hw₀ : w₀ ∈ X) :
    let ρ' := adaRhoPrimeRange D ηMin ηMax d Lmax
    let ν := adaNuMat ρ' d δ Lmax
    let fObj := TauCeti.finiteSumObj f
    adaSVRGAdaptiveExpectation v X g η δ
        (adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν) 0
        (fun u ↦ fObj u - fObj wStar) K w₀ ≤
      (3 / 4 : ℝ) ^ K * (fObj w₀ - fObj wStar) := by
  intro ρ' ν fObj
  have hρ'_pos : 0 < ρ' := adaRhoPrimeRange_pos hd hηMin hη_le hL
  obtain ⟨hγ, hν_pos, hroot⟩ := adaNuMat_root_spec hρ'_pos d δ Lmax
  have hstep_all : ∀ k₀ (w : EuclideanSpace ℝ (Fin d)), w ∈ X → η k₀ ∈ Icc ηMin ηMax →
      let m := adaSVRGAdaptiveInnerLen fObj (fObj wStar) ν w
      ∫ ω : Fin m → Fin n, (fObj (adaSVRGOuter v X g (η k₀) δ w ω) - fObj wStar)
          ∂(unifMeasure (Fin m → Fin n)) ≤
        (3 / 4 : ℝ) * (fObj w - fObj wStar) := by
    intro k₀ w hw hηk₀
    exact adaptive_outer_step_le_three_fourths v hmin (η k₀) δ hρ'_pos hγ hν_pos hroot
      fun m hm ↦ adaSVRGOuter_step_range_matrix hn hm hv hXcl hXconv hdiam hL hconv hsmooth hmin
        hwStar hηMin hηk₀ hδ hw
  exact adaptive_expectation_induction hn v hXcl hXconv η (fun _ ↦ hδ) ν
    hstep_all K 0 w₀ hw₀ (by simpa using hη)

/-! ### Non-Trivial Joint Non-Vacuity Witness -/

private lemma convexOn_half_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ univ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hlin : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
    calc (a • x + b • y) - c = (a • x + b • y) - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hdiff : 0 ≤ ‖(x - c) - (y - c)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real] at hdiff
  have hinner : 2 * ⟪x - c, y - c⟫ ≤ ‖x - c‖ ^ 2 + ‖y - c‖ ^ 2 := by linarith
  have hmul : 2 * a * b * ⟪x - c, y - c⟫ ≤ a * b * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) := by
    have : 2 * a * b * ⟪x - c, y - c⟫ = (a * b) * (2 * ⟪x - c, y - c⟫) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hinner (mul_nonneg ha hb)
  have hexp : ‖a • (x - c) + b • (y - c)‖ ^ 2 =
      a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫ + b ^ 2 * ‖y - c‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hbound : ‖(a • x + b • y) - c‖ ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
    rw [hlin, hexp]
    calc a ^ 2 * ‖x - c‖ ^ 2 + 2 * a * b * ⟪x - c, y - c⟫ + b ^ 2 * ‖y - c‖ ^ 2
        ≤ a ^ 2 * ‖x - c‖ ^ 2 + a * b * (‖x - c‖ ^ 2 + ‖y - c‖ ^ 2) +
            b ^ 2 * ‖y - c‖ ^ 2 := by linarith
      _ = a * (a + b) * ‖x - c‖ ^ 2 + b * (a + b) * ‖y - c‖ ^ 2 := by ring
      _ = a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by rw [hab]; ring
  simp only [smul_eq_mul]
  linarith

private lemma hasLipschitzGrad_half_norm_sub_sq {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) :
    TauCeti.HasLipschitzGrad 1
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - c‖ ^ 2 / 2)
      (fun x : EuclideanSpace ℝ (Fin d) ↦ x - c) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have h0 := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - c)
    have htrans :
        HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z - c) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const c
    simpa [Function.comp_def] using h0.comp x htrans
  · rw [sub_sub_sub_cancel_right, one_mul]

/-- **Joint non-vacuity witness**: constructs a concrete non-degenerate two-component convex
smooth finite-sum instance on `X = Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` (`D = 2`,
`f₀(x) = ((x 0 - 1 / 2)^2 + x 1^2) / 2`, `f₁(x) = ((x 0 + 1 / 2)^2 + x 1^2) / 2`, `f₀ ≠ f₁`,
`Lmax = 1`, `wStar = 0 ∈ X`, `w₀ = EuclideanSpace.single 0 (1 / 2) ∈ X`,
`fObj w₀ - fObj wStar = 1 / 8 > 0`, `η = 1`, `δ = 1`, `σ = 1 / 2`) simultaneously satisfying all
joint hypotheses of `lemma_adasvrg_outerloop_*`, `thm_adasvrg_main_*`, `thm_adasvrg_doubling_*`,
`thm_adasvrg_at_*`, `thm_phase_trns_*`, and `cor_phase_trns_*`. -/
theorem exists_nontrivial_joint_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2)))
      (f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (wStar w₀ : EuclideanSpace ℝ (Fin 2)) (D Lmax η δ σ : ℝ),
      f 0 ≠ f 1 ∧ 0 < D ∧ 0 < Lmax ∧ 0 < η ∧ 0 < δ ∧ 0 < σ ∧
      IsClosed X ∧ Convex ℝ X ∧ (∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ D) ∧
      (∀ i : Fin 2, ConvexOn ℝ univ (f i)) ∧
      ConvexOn ℝ univ (TauCeti.finiteSumObj f) ∧
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad Lmax (f i) (g i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) univ wStar ∧ wStar ∈ X ∧ w₀ ∈ X ∧
      TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w₀ ∧
      (∀ x ∈ X,
        (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ σ ^ 2) := by
  let X : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let c₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2)
  let c₁ : EuclideanSpace ℝ (Fin 2) := -c₀
  let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ := fun i x ↦
    if i = 0 then ((x 0 - 1 / 2) ^ 2 + x 1 ^ 2) / 2 else ((x 0 + 1 / 2) ^ 2 + x 1 ^ 2) / 2
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦
    if i = 0 then x - c₀ else x - c₁
  let wStar : EuclideanSpace ℝ (Fin 2) := 0
  let w₀ : EuclideanSpace ℝ (Fin 2) := c₀
  have hc₀_0 : c₀ 0 = 1 / 2 := by simp [c₀, EuclideanSpace.single]
  have hc₀_1 : c₀ 1 = 0 := by simp [c₀, EuclideanSpace.single]
  have hc₁_0 : c₁ 0 = -(1 / 2) := by simp [c₁, hc₀_0]
  have hc₁_1 : c₁ 1 = 0 := by simp [c₁, hc₀_1]
  have hf₀_eq : f 0 = fun x ↦ ‖x - c₀‖ ^ 2 / 2 := by
    ext x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [f, ↓reduceIte, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc₀_0, hc₀_1, sub_zero]
  have hf₁_eq : f 1 = fun x ↦ ‖x - c₁‖ ^ 2 / 2 := by
    ext x
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, h10, ↓reduceIte, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, hc₁_0, hc₁_1,
      sub_neg_eq_add, sub_zero]
  have hne : f 0 ≠ f 1 := by
    intro heq
    have hval := congrFun heq w₀
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, ↓reduceIte, h10, w₀, hc₀_0, hc₀_1] at hval
    norm_num at hval
  have hdiam : ∀ x ∈ X, ∀ y ∈ X, ‖x - y‖ ≤ (2 : ℝ) := by
    intro x hx y hy
    rw [mem_closedBall_zero_iff] at hx hy
    exact (norm_sub_le x y).trans (by linarith)
  have hconv : ∀ i : Fin 2, ConvexOn ℝ univ (f i) := by
    intro i
    fin_cases i
    · change ConvexOn ℝ univ (f 0); rw [hf₀_eq]; exact convexOn_half_norm_sub_sq c₀
    · change ConvexOn ℝ univ (f 1); rw [hf₁_eq]; exact convexOn_half_norm_sub_sq c₁
  have hF_conv : ConvexOn ℝ univ (TauCeti.finiteSumObj f) :=
    TauCeti.convexOn_finiteSumObj hconv
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := by
    intro i
    fin_cases i
    · have hg₀ : g 0 = fun x ↦ x - c₀ := rfl
      change TauCeti.HasLipschitzGrad 1 (f 0) (g 0)
      rw [hf₀_eq, hg₀]
      exact hasLipschitzGrad_half_norm_sub_sq c₀
    · have hg₁ : g 1 = fun x ↦ x - c₁ := by ext x; simp [g]
      change TauCeti.HasLipschitzGrad 1 (f 1) (g 1)
      rw [hf₁_eq, hg₁]
      exact hasLipschitzGrad_half_norm_sub_sq c₁
  have hF_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.finiteSumObj f x = (x 0 ^ 2 + x 1 ^ 2) / 2 + 1 / 8 := by
    intro x
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [f, ↓reduceIte, h10]
    ring
  have hmin : IsMinOn (TauCeti.finiteSumObj f) univ wStar := by
    intro x _
    change TauCeti.finiteSumObj f wStar ≤ TauCeti.finiteSumObj f x
    rw [hF_eq wStar, hF_eq x]
    simp only [wStar, PiLp.zero_apply]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hwStar : wStar ∈ X := Metric.mem_closedBall_self zero_le_one
  have hc₀_norm_sq : ‖c₀‖ ^ 2 = 1 / 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, hc₀_0, hc₀_1]
    norm_num
  have hw₀ : w₀ ∈ X := by
    rw [mem_closedBall_zero_iff]
    change ‖c₀‖ ≤ 1
    nlinarith [norm_nonneg c₀, hc₀_norm_sq]
  have hsub_lt : TauCeti.finiteSumObj f wStar < TauCeti.finiteSumObj f w₀ := by
    rw [hF_eq wStar, hF_eq w₀]
    simp only [wStar, PiLp.zero_apply, w₀, hc₀_0, hc₀_1]
    norm_num
  have hvar : ∀ x ∈ X,
      (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖g i x - TauCeti.finiteSumGrad g x‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
    intro x _
    have hgrad : TauCeti.finiteSumGrad g x = x := by
      rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [g, ↓reduceIte, h10, c₁]
      rw [show (x - c₀) + (x - -c₀) = (2 : ℝ) • x by rw [two_smul]; abel, smul_smul]
      norm_num
    rw [hgrad, Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [g, ↓reduceIte, h10, c₁]
    have hn0 : ‖x - c₀ - x‖ ^ 2 = 1 / 4 := by
      rw [show x - c₀ - x = -c₀ by abel, norm_neg, hc₀_norm_sq]
    have hn1 : ‖x - -c₀ - x‖ ^ 2 = 1 / 4 := by
      rw [show x - -c₀ - x = c₀ by abel, hc₀_norm_sq]
    rw [hn0, hn1]
    norm_num
  exact ⟨X, f, g, wStar, w₀, 2, 1, 1, 1, 1 / 2, hne, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, Metric.isClosed_closedBall, convex_closedBall 0 1, hdiam, hconv,
    hF_conv, hsmooth, hmin, hwStar, hw₀, hsub_lt, hvar⟩

end Papers.arxiv_2102_09645
