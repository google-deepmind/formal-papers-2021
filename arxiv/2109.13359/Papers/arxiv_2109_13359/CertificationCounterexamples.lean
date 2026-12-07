module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nathan Gaby, Fumin Zhang, and Xiaojing Ye,
"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation",
arXiv:2109.13359 (v2), https://arxiv.org/abs/2109.13359. Original paper copyright (c) 2021
Nathan Gaby, Fumin Zhang, and Xiaojing Ye, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2109_13359/README.md.
-/

public import Papers.arxiv_2109_13359.Approximation
public import Papers.arxiv_2109_13359.Risk

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counterexamples to Unrestricted-`Θ` Uniform Orbital-Derivative Lipschitzness and Certification

This module provides two unconditional disproofs under standard Lean axioms showing that the
sign-definite parameter restriction `signDefiniteParamSet c₀ δ ⊆ boundedParamSet c₀.paramCount`
is strictly necessary for the certification claims in Section III-C of Gaby, Zhang, and Ye,
*"Lyapunov-Net: A Deep Neural Network Architecture for Lyapunov Function Approximation"*
(`arXiv:2109.13359v2`):

1. **Failure of uniform orbital-derivative Lipschitzness on `Θ = [-1, 1]^m`**
   (`not_exists_uniform_lipschitz_orbitalDeriv_on_boundedParamSet`): for any `d ≥ 2`,
   `0 < δ < 1`, `0 < αbar < 1`, and `0 < ε` with `0 < 1 - ε * √d`, there exists a fixed RePU
   architecture `c₀ : ANNChain d 1` satisfying the orbital-derivative approximation conclusion for
   `f(x) = -x` and `V^*(x) = ‖x‖` via a witness `θstar ∈ positiveBranchParamSet c₀ δ`, yet no
   finite Lipschitz constant `M : ℝ` bounds the orbital derivative
   `x ↦ DV_θ(x) · (-x)` on `Ω_δ` uniformly over `θ ∈ boundedParamSet c₀.paramCount`.
2. **Failure of empirical-risk certification over unrestricted `Θ = [-1, 1]^m`**
   (`not_all_boundedParamSet_empiricalLyapunovRisk_minimizers_deltaAccurate`): for the same single
   fixed architecture `c₀ : ANNChain d 1` (independent of the sample size `N` and collocation
   points `pts`) and any `γbar ≤ 1 - ε * √d`, for *every* `N > 0` and *every* finite collocation
   set `pts : Fin N → Ω_δ`, there exists a bounded parameter vector
   `θhat ∈ boundedParamSet c₀.paramCount` attaining exact zero `L¹` and `L²` empirical Lyapunov
   risk (`empiricalLyapunovRiskL1 = 0` and `empiricalLyapunovRisk = 0`) whose Lyapunov-Net
   `annLyapunovNet c₀ repu2 αbar θhat` fails `IsDeltaAccurateLyapunovOn (unitSymmCube d) δ`.

The obstruction is the absolute-value kink `{x ∈ Ω_δ | φ_θ(x) = φ_θ(0)}` inside `V_θ(x) =
|φ_θ(x) - φ_θ(0)| + αbar * ‖x‖`: a fixed bounded-weight RePU architecture combined in parallel with
a `3`-layer bounded-weight bump family can place a narrow negative-branch pocket around a chosen
point `δ • u ∈ Ω_δ` avoiding any given finite collocation set `pts`, reversing the sign of
`Dφ_θ(x) · (-x)` and creating both a jump discontinuity in `DV_θ(x) · (-x)` and a positive orbital
derivative on `Ω_δ`.

## Source correspondence

From `lyapunov_net.tex`:
- Section III-C, line 471 (unrestricted-`Θ` uniform Lipschitz claim for `DV_θ · f`):
  `not_exists_uniform_lipschitz_orbitalDeriv_on_boundedParamSet`.
- Section III-C, Theorem 1 (lines 495–497, unrestricted-`Θ` global empirical-risk minimizer
  claim): `not_all_boundedParamSet_empiricalLyapunovRisk_minimizers_deltaAccurate`.

## Formalization Notes

See `Papers/arxiv_2109_13359/README.md` (`## Formalization Notes`) for the formalization note
documenting the kink obstruction on unrestricted `Θ = [-1, 1]^m` and the sharp repair on
`signDefiniteParamSet c₀ δ`.
-/

public section

namespace Papers.arxiv_2109_13359

open NeuralNetwork

noncomputable section

/-! ### 1. Chain Utilities and Euler Homogeneity -/

section Helpers

private lemma sameArch_trans {m n : ℕ} {c₁ c₂ c₃ : ANNChain m n}
    (h₁₂ : SameArch c₁ c₂) (h₂₃ : SameArch c₂ c₃) : SameArch c₁ c₃ := by
  induction h₁₂ with
  | single L₁ L₂ =>
    cases h₂₃ with
    | single _ L₃ => exact .single L₁ L₃
  | cons head₁ head₂ _ ih =>
    cases h₂₃ with
    | cons _ head₃ ht₂₃ => exact .cons head₁ head₃ (ih ht₂₃)

private lemma annChainToParams_ofParams_mem_boundedParamSet :
    {m n : ℕ} → (c : ANNChain m n) → {θ : Fin c.paramCount → ℝ} →
      θ ∈ boundedParamSet c.paramCount →
      annChainToParams (annChainOfParams c θ) ∈
        boundedParamSet (annChainOfParams c θ).paramCount
  | m', n', ANNChain.single _, θ, hθ => by
    rw [mem_boundedParamSet_iff] at hθ
    rw [annChainOfParams, annChainToParams_single]
    let θ' : Fin (n' * (m' + 1)) → ℝ := θ
    refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun i ↦ ?_)
    · change (affineLayerOfParams θ').weight i j ∈ Set.Icc (-1) 1
      rw [weight_affineLayerOfParams]; exact hθ _
    · change (affineLayerOfParams θ').bias i ∈ Set.Icc (-1) 1
      rw [bias_affineLayerOfParams]; exact hθ _
  | m', _, ANNChain.cons (k := k') _ tail, θ, hθ => by
    rw [mem_boundedParamSet_iff] at hθ
    change annChainToParams (ANNChain.cons
      (affineLayerOfParams fun p ↦ θ (Fin.castAdd tail.paramCount p))
      (annChainOfParams tail fun q ↦ θ (Fin.natAdd (k' * (m' + 1)) q))) ∈ boundedParamSet _
    refine annChainToParams_cons_mem_boundedParamSet ?_ ?_
    · refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun i ↦ ?_)
      · rw [weight_affineLayerOfParams]; exact hθ _
      · rw [bias_affineLayerOfParams]; exact hθ _
    · exact annChainToParams_ofParams_mem_boundedParamSet tail
        (mem_boundedParamSet_iff.mpr fun q ↦ hθ _)

private lemma orbitalDeriv_neg_id_of_posHomogeneous {d : ℕ} (k : ℕ)
    {F : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x)
    (hhom : ∀ t : ℝ, 0 < t → F (t • x) = t ^ k * F x) :
    orbitalDeriv F (fun y ↦ -y) x = -(k : ℝ) * F x := by
  have hpath : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (t • x)) (fderiv ℝ F x x) 1 := by
    have hF1 : HasFDerivAt F (fderiv ℝ F x) ((1 : ℝ) • x) := by
      simpa using hF.hasFDerivAt
    exact hF1.comp_hasDerivAt 1 hpath
  have hev : (fun t : ℝ ↦ F (t • x)) =ᶠ[nhds (1 : ℝ)] fun t : ℝ ↦ t ^ k * F x := by
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    exact hhom t ht
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ k * F x) ((k : ℝ) * F x) 1 := by
    simpa using (hasDerivAt_pow k (1 : ℝ)).mul_const (F x)
  have hderiv_eq : fderiv ℝ F x x = (k : ℝ) * F x :=
    (hcomp.congr_of_eventuallyEq hev.symm).unique hpow
  rw [orbitalDeriv_def, map_neg, hderiv_eq]
  ring

private lemma orbitalDeriv_norm_neg_id {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    orbitalDeriv (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (fun y ↦ -y) x = -‖x‖ := by
  have h := orbitalDeriv_neg_id_of_posHomogeneous 1 (differentiableAt_id.norm ℝ hx)
    fun t ht ↦ by dsimp; rw [norm_smul, Real.norm_of_nonneg ht.le, pow_one]
  simpa using h

end Helpers

/-! ### 2. Fixed-Architecture Bounded-Weight RePU Bump Family -/

section BumpFamily

private def idx0 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨0, by omega⟩

private def idx1 {d : ℕ} (hd : 2 ≤ d) : Fin d := ⟨1, by omega⟩

private lemma idx0_ne_idx1 {d : ℕ} (hd : 2 ≤ d) : idx0 hd ≠ idx1 hd := by
  intro h
  have := congrArg Fin.val h
  simp [idx0, idx1] at this

private def dirVec {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  c • EuclideanSpace.single (idx0 hd) (1 : ℝ) + s • EuclideanSpace.single (idx1 hd) (1 : ℝ)

private lemma dirVec_apply {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) (j : Fin d) :
    dirVec hd c s j = if j = idx0 hd then c else if j = idx1 hd then s else 0 := by
  simp only [dirVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_apply]
  by_cases h0 : j = idx0 hd
  · subst h0
    simp [idx0_ne_idx1 hd]
  · by_cases h1 : j = idx1 hd
    · subst h1
      simp [(idx0_ne_idx1 hd).symm]
    · simp [h0, h1]

private lemma dirVec_idx0 {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) : dirVec hd c s (idx0 hd) = c := by
  simp [dirVec_apply]

private lemma dirVec_idx1 {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) : dirVec hd c s (idx1 hd) = s := by
  simp [dirVec_apply, (idx0_ne_idx1 hd).symm]

private lemma norm_sq_dirVec {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖dirVec hd c s‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair (idx0_ne_idx1 hd), dirVec_idx0, dirVec_idx1, hcs]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [dirVec_apply, hj.1, hj.2]

private lemma norm_dirVec {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ‖dirVec hd c s‖ = 1 := by
  have hsq := norm_sq_dirVec hd hcs
  have hnn : 0 ≤ ‖dirVec hd c s‖ := norm_nonneg _
  nlinarith

private lemma abs_le_one_of_sq_add_sq_eq_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    |c| ≤ 1 ∧ |s| ≤ 1 := by
  constructor
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg s], by nlinarith [sq_nonneg s]⟩
  · exact abs_le.mpr ⟨by nlinarith [sq_nonneg c], by nlinarith [sq_nonneg c]⟩

private lemma smul_dirVec_mem_puncturedDomain {d : ℕ} (hd : 2 ≤ d) {δ r c s : ℝ}
    (hδ : 0 < δ) (hδr : δ ≤ r) (hr1 : r ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    r • dirVec hd c s ∈ puncturedDomain (unitSymmCube d) δ := by
  have hr_pos : 0 < r := hδ.trans_le hδr
  have ⟨hc, hs⟩ := abs_le_one_of_sq_add_sq_eq_one hcs
  rw [mem_puncturedDomain_iff, mem_unitSymmCube_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · apply abs_le.mp
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr_pos, dirVec_apply]
    split_ifs
    · nlinarith
    · nlinarith
    · simp
  · rw [norm_smul, Real.norm_of_nonneg hr_pos.le, norm_dirVec hd hcs, mul_one]
    exact hδr

private def bumpQuad {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / (d : ℝ)) * ‖x‖ ^ 2 - (1 / (2 * (d : ℝ))) * (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2

private lemma bumpQuad_zero {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) : bumpQuad hd c s 0 = 0 := by
  simp [bumpQuad]

private lemma bumpQuad_smul {d : ℕ} (hd : 2 ≤ d) (c s t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    bumpQuad hd c s (t • x) = t ^ 2 * bumpQuad hd c s x := by
  simp only [bumpQuad, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma bumpQuad_smul_dirVec {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (r : ℝ) : bumpQuad hd c s (r • dirVec hd c s) = r ^ 2 / (2 * (d : ℝ)) := by
  rw [bumpQuad_smul]
  simp only [bumpQuad, norm_sq_dirVec hd hcs, dirVec_idx0, dirVec_idx1]
  have h1 : c * c + s * s = 1 := by linarith
  rw [h1]
  ring

private lemma proj_sq_le_norm_sq {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 ≤ ‖x‖ ^ 2 := by
  have hpair : (x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
    calc (x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2
        = ∑ j ∈ ({idx0 hd, idx1 hd} : Finset (Fin d)), (x j) ^ 2 := by
          rw [Finset.sum_pair (idx0_ne_idx1 hd)]
      _ ≤ ∑ j : Fin d, (x j) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg (x j)
  have hlag : (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 +
      (s * x (idx0 hd) - c * x (idx1 hd)) ^ 2 =
      (c ^ 2 + s ^ 2) * ((x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2) := by ring
  rw [hcs, one_mul] at hlag
  nlinarith [sq_nonneg (s * x (idx0 hd) - c * x (idx1 hd))]

private lemma bumpQuad_ge_half_norm_sq {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 / (2 * (d : ℝ)) ≤ bumpQuad hd c s x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hle := proj_sq_le_norm_sq hd hcs x
  have hinv : (0 : ℝ) ≤ 1 / (2 * (d : ℝ)) := by positivity
  have hmul : (1 / (2 * (d : ℝ))) * (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 ≤
      (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_left hle hinv
  unfold bumpQuad
  have hsplit : (1 / (d : ℝ)) * ‖x‖ ^ 2 - (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2 =
      ‖x‖ ^ 2 / (2 * (d : ℝ)) := by field_simp; ring
  linarith

private lemma bumpQuad_nonneg {d : ℕ} (hd : 2 ≤ d) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ bumpQuad hd c s x :=
  le_trans (by positivity) (bumpQuad_ge_half_norm_sq hd hcs x)

private lemma bumpQuad_gt_of_ne_pm_smul_dirVec {d : ℕ} (hd : 2 ≤ d) {δ c s : ℝ}
    (hδ : 0 < δ) (hcs : c ^ 2 + s ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx_norm : δ ≤ ‖x‖)
    (hne_pos : x ≠ δ • dirVec hd c s) (hne_neg : x ≠ -(δ • dirVec hd c s)) :
    δ ^ 2 / (2 * (d : ℝ)) < bumpQuad hd c s x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases lt_or_eq_of_le hx_norm with hlt | heq
  · have hsq : δ ^ 2 < ‖x‖ ^ 2 := by nlinarith
    exact (div_lt_div_of_pos_right hsq (by positivity)).trans_le (bumpQuad_ge_half_norm_sq hd hcs x)
  · by_contra hle
    push Not at hle
    have hge := bumpQuad_ge_half_norm_sq hd hcs x
    rw [← heq] at hge
    have hbq_eq : bumpQuad hd c s x = δ ^ 2 / (2 * (d : ℝ)) := le_antisymm hle hge
    have hproj_eq : (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 = ‖x‖ ^ 2 := by
      unfold bumpQuad at hbq_eq
      rw [heq] at hbq_eq
      have hsub : (1 / (2 * (d : ℝ))) * (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 =
          (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2 := by
        have h1 : (1 / (d : ℝ)) * ‖x‖ ^ 2 - ‖x‖ ^ 2 / (2 * (d : ℝ)) =
            (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2 := by field_simp; ring
        linarith
      exact mul_left_cancel₀ (by positivity : (1 / (2 * (d : ℝ))) ≠ 0) hsub
    have hpair_le : (x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
      calc (x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2
          = ∑ j ∈ ({idx0 hd, idx1 hd} : Finset (Fin d)), (x j) ^ 2 := by
            rw [Finset.sum_pair (idx0_ne_idx1 hd)]
        _ ≤ ∑ j : Fin d, (x j) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ sq_nonneg (x j)
    have hlag : (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 +
        (s * x (idx0 hd) - c * x (idx1 hd)) ^ 2 =
        (c ^ 2 + s ^ 2) * ((x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2) := by ring
    rw [hcs, one_mul, hproj_eq] at hlag
    have horth : s * x (idx0 hd) - c * x (idx1 hd) = 0 := by
      nlinarith [sq_nonneg (s * x (idx0 hd) - c * x (idx1 hd))]
    have hpair_eq : (x (idx0 hd)) ^ 2 + (x (idx1 hd)) ^ 2 = ‖x‖ ^ 2 := by
      nlinarith [sq_nonneg (s * x (idx0 hd) - c * x (idx1 hd))]
    have hrest_zero : ∀ j : Fin d, j ≠ idx0 hd → j ≠ idx1 hd → x j = 0 := by
      intro j hj0 hj1
      have hsum_rest :
          ∑ k ∈ Finset.univ \ ({idx0 hd, idx1 hd} : Finset (Fin d)), (x k) ^ 2 = 0 := by
        have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
        have htot := Finset.sum_sdiff (f := fun k : Fin d ↦ (x k) ^ 2) hsub
        rw [Finset.sum_pair (idx0_ne_idx1 hd), ← EuclideanSpace.real_norm_sq_eq] at htot
        linarith
      have hjmem : j ∈ Finset.univ \ ({idx0 hd, idx1 hd} : Finset (Fin d)) := by
        simp [hj0, hj1]
      have hjsq : (x j) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (x k)).mp hsum_rest j hjmem
      exact sq_eq_zero_iff.mp hjsq
    set lam : ℝ := c * x (idx0 hd) + s * x (idx1 hd)
    have hx_eq : x = lam • dirVec hd c s := by
      ext j
      rw [PiLp.smul_apply, smul_eq_mul, dirVec_apply]
      by_cases hj0 : j = idx0 hd
      · subst hj0
        simp only [↓reduceIte]
        have : lam * c =
            (c ^ 2 + s ^ 2) * x (idx0 hd) - s * (s * x (idx0 hd) - c * x (idx1 hd)) := by
          dsimp [lam]; ring
        rw [hcs, horth] at this
        linarith
      · by_cases hj1 : j = idx1 hd
        · subst hj1
          simp only [hj0, ↓reduceIte]
          have : lam * s =
              (c ^ 2 + s ^ 2) * x (idx1 hd) + c * (s * x (idx0 hd) - c * x (idx1 hd)) := by
            dsimp [lam]; ring
          rw [hcs, horth] at this
          linarith
        · simp only [hj0, hj1, ↓reduceIte, mul_zero]
          exact hrest_zero j hj0 hj1
    have hlam_sq : lam ^ 2 = δ ^ 2 := by rw [hproj_eq, ← heq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hlam_sq with hlam | hlam
    · rw [hlam] at hx_eq
      exact hne_pos hx_eq
    · rw [hlam, neg_smul] at hx_eq
      exact hne_neg hx_eq

private lemma differentiable_bumpQuad_sq {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) (M : ℝ) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ M * (bumpQuad hd c s x) ^ 2) := by
  have hnorm_sq : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) :=
    (contDiff_norm_sq (n := 1) ℝ).differentiable one_ne_zero
  have hcoord : ∀ i : Fin d, Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) := fun i ↦ by
    simpa [EuclideanSpace.proj] using
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).differentiable
  have hlin : Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin d) ↦
      c * x (idx0 hd) + s * x (idx1 hd)) :=
    ((hcoord (idx0 hd)).const_mul c).add ((hcoord (idx1 hd)).const_mul s)
  have hbq : Differentiable ℝ (bumpQuad hd c s) :=
    (hnorm_sq.const_mul _).sub ((hlin.pow 2).const_mul _)
  exact (hbq.pow 2).const_mul M

private def bumpRad (d : ℕ) (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  δ ^ 2 / (4 * (d : ℝ)) - (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2

private lemma bumpRad_zero (d : ℕ) (δ : ℝ) : bumpRad d δ 0 = δ ^ 2 / (4 * (d : ℝ)) := by
  simp [bumpRad]

private lemma bumpRad_neg_of_sq_gt {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : δ ^ 2 / 2 < ‖x‖ ^ 2) :
    bumpRad d δ x < 0 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  unfold bumpRad
  have heq : δ ^ 2 / (4 * (d : ℝ)) - (1 / (2 * (d : ℝ))) * ‖x‖ ^ 2 =
      (δ ^ 2 / 2 - ‖x‖ ^ 2) / (2 * (d : ℝ)) := by field_simp; ring
  rw [heq]
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

private def bumpLayer1 {d : ℕ} (hd : 2 ≤ d) (c s : ℝ) : AffineLayer d ((d + d) + 2) where
  weight i j :=
    Fin.addCases
      (Fin.addCases
        (fun k ↦ if j = k then (1 : ℝ) else 0)
        (fun k ↦ if j = k then (-1 : ℝ) else 0))
      (fun r ↦
        if r.val = 0 then
          (if j = idx0 hd then c else if j = idx1 hd then s else 0)
        else
          (if j = idx0 hd then -c else if j = idx1 hd then -s else 0))
      i
  bias _ := 0

private def bumpLayer2 (d M_C : ℕ) (δ : ℝ) :
    AffineLayer ((d + d) + 2) ((2 * M_C) + (10 * M_C)) where
  weight i j :=
    Fin.addCases
      (fun _ ↦ Fin.addCases (fun _ ↦ (1 : ℝ) / (d : ℝ))
        (fun _ ↦ -((1 : ℝ) / (2 * (d : ℝ)))) j)
      (fun _ ↦ Fin.addCases (fun _ ↦ -((1 : ℝ) / (2 * (d : ℝ))))
        (fun _ ↦ (0 : ℝ)) j)
      i
  bias i :=
    Fin.addCases (fun _ ↦ (0 : ℝ)) (fun _ ↦ δ ^ 2 / (4 * (d : ℝ))) i

private def bumpLayer3 (M_C : ℕ) (A : ℝ) :
    AffineLayer ((2 * M_C) + (10 * M_C)) 1 where
  weight _ j := Fin.addCases (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ A / 2) j
  bias _ := 0

private def bumpChain {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ) (c s A : ℝ) : ANNChain d 1 :=
  ANNChain.cons (bumpLayer1 hd c s)
    (ANNChain.cons (bumpLayer2 d M_C δ)
      (ANNChain.single (bumpLayer3 M_C A)))

private lemma sameArch_bumpChain {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ)
    (c₁ s₁ A₁ c₂ s₂ A₂ : ℝ) :
    SameArch (bumpChain hd δ M_C c₁ s₁ A₁) (bumpChain hd δ M_C c₂ s₂ A₂) :=
  SameArch.cons _ _ (SameArch.cons _ _ (SameArch.single _ _))

private lemma hasHalfBoundedLastLayer_bumpChain {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ)
    (c s : ℝ) {A : ℝ} (hA : A ∈ Set.Icc (0 : ℝ) 1) :
    HasHalfBoundedLastLayer (bumpChain hd δ M_C c s A) := by
  rw [bumpChain, hasHalfBoundedLastLayer_cons, hasHalfBoundedLastLayer_cons,
    hasHalfBoundedLastLayer_single]
  refine ⟨fun _ j ↦ ?_, fun _ ↦ rfl⟩
  dsimp [bumpLayer3]
  refine Fin.addCases
    (motive := fun q ↦ |Fin.addCases (fun _ : Fin (2 * M_C) ↦ (1 / 2 : ℝ))
      (fun _ : Fin (10 * M_C) ↦ A / 2) q| ≤ (1 / 2 : ℝ))
    (fun _ ↦ by rw [Fin.addCases_left]; norm_num)
    (fun _ ↦ by
      rw [Fin.addCases_right, abs_of_nonneg (by linarith [hA.1])]
      linarith [hA.2])
    j

private lemma annChainToParams_bumpChain_mem_boundedParamSet {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1) (M_C : ℕ)
    {c s A : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (hA : A ∈ Set.Icc (0 : ℝ) 1) :
    annChainToParams (bumpChain hd δ M_C c s A) ∈
      boundedParamSet (bumpChain hd δ M_C c s A).paramCount := by
  have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have ⟨hc, hs⟩ := abs_le_one_of_sq_add_sq_eq_one hcs
  have hc_mem : c ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hc
  have hs_mem : s ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hs
  have hnc_mem : -c ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hc_mem.2], by linarith [hc_mem.1]⟩
  have hns_mem : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hs_mem.2], by linarith [hs_mem.1]⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hn1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [bumpChain]
  refine annChainToParams_cons_mem_boundedParamSet ?_
    (annChainToParams_cons_mem_boundedParamSet ?_ ?_)
  · refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun _ ↦ h0)
    dsimp [bumpLayer1]
    refine Fin.addCases
      (motive := fun q ↦ Fin.addCases
        (Fin.addCases (fun k ↦ if j = k then (1 : ℝ) else 0)
          (fun k ↦ if j = k then (-1 : ℝ) else 0))
        (fun r ↦ if r.val = 0 then (if j = idx0 hd then c else if j = idx1 hd then s else 0)
          else (if j = idx0 hd then -c else if j = idx1 hd then -s else 0)) q ∈ Set.Icc (-1 : ℝ) 1)
      (fun m ↦ by
        rw [Fin.addCases_left]
        refine Fin.addCases
          (motive := fun p ↦ Fin.addCases (fun k ↦ if j = k then (1 : ℝ) else 0)
            (fun k ↦ if j = k then (-1 : ℝ) else 0) p ∈ Set.Icc (-1 : ℝ) 1)
          (fun k ↦ by rw [Fin.addCases_left]; split_ifs <;> assumption)
          (fun k ↦ by rw [Fin.addCases_right]; split_ifs <;> assumption) m)
      (fun r ↦ by
        rw [Fin.addCases_right]
        split_ifs <;> assumption) i
  · have hinvd : (1 : ℝ) / (d : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hpos : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
      refine ⟨by linarith, ?_⟩
      rw [div_le_one (by linarith)]; linarith
    have hninv2d : -((1 : ℝ) / (2 * (d : ℝ))) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hpos : 0 ≤ (1 : ℝ) / (2 * (d : ℝ)) := by positivity
      have hle1 : (1 : ℝ) / (2 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      exact ⟨by linarith, by linarith⟩
    have hbias : δ ^ 2 / (4 * (d : ℝ)) ∈ Set.Icc (-1 : ℝ) 1 := by
      have hpos : 0 ≤ δ ^ 2 / (4 * (d : ℝ)) := by positivity
      have hle1 : δ ^ 2 / (4 * (d : ℝ)) ≤ 1 := by
        rw [div_le_one (by linarith)]; nlinarith
      exact ⟨by linarith, hle1⟩
    refine affineLayerToParams_mem_boundedParamSet (fun i j ↦ ?_) (fun i ↦ ?_)
    · dsimp [bumpLayer2]
      refine Fin.addCases
        (motive := fun q ↦ Fin.addCases
          (fun _ : Fin (2 * M_C) ↦ Fin.addCases (fun _ : Fin (d + d) ↦ (1 : ℝ) / (d : ℝ))
            (fun _ : Fin 2 ↦ -((1 : ℝ) / (2 * (d : ℝ)))) j)
          (fun _ : Fin (10 * M_C) ↦ Fin.addCases
            (fun _ : Fin (d + d) ↦ -((1 : ℝ) / (2 * (d : ℝ)))) (fun _ : Fin 2 ↦ (0 : ℝ)) j) q ∈
          Set.Icc (-1 : ℝ) 1)
        (fun _ ↦ by
          rw [Fin.addCases_left]
          refine Fin.addCases
            (motive := fun p ↦ Fin.addCases (fun _ : Fin (d + d) ↦ (1 : ℝ) / (d : ℝ))
              (fun _ : Fin 2 ↦ -((1 : ℝ) / (2 * (d : ℝ)))) p ∈ Set.Icc (-1 : ℝ) 1)
            (fun _ ↦ by rw [Fin.addCases_left]; exact hinvd)
            (fun _ ↦ by rw [Fin.addCases_right]; exact hninv2d) j)
        (fun _ ↦ by
          rw [Fin.addCases_right]
          refine Fin.addCases
            (motive := fun p ↦ Fin.addCases
              (fun _ : Fin (d + d) ↦ -((1 : ℝ) / (2 * (d : ℝ)))) (fun _ : Fin 2 ↦ (0 : ℝ)) p ∈
              Set.Icc (-1 : ℝ) 1)
            (fun _ ↦ by rw [Fin.addCases_left]; exact hninv2d)
            (fun _ ↦ by rw [Fin.addCases_right]; exact h0) j) i
    · dsimp [bumpLayer2]
      refine Fin.addCases
        (motive := fun q ↦ Fin.addCases (fun _ : Fin (2 * M_C) ↦ (0 : ℝ))
          (fun _ : Fin (10 * M_C) ↦ δ ^ 2 / (4 * (d : ℝ))) q ∈ Set.Icc (-1 : ℝ) 1)
        (fun _ ↦ by rw [Fin.addCases_left]; exact h0)
        (fun _ ↦ by rw [Fin.addCases_right]; exact hbias) i
  · rw [annChainToParams_single]
    refine affineLayerToParams_mem_boundedParamSet (fun _ j ↦ ?_) (fun _ ↦ h0)
    dsimp [bumpLayer3]
    refine Fin.addCases
      (motive := fun q ↦ Fin.addCases (fun _ : Fin (2 * M_C) ↦ (1 / 2 : ℝ))
        (fun _ : Fin (10 * M_C) ↦ A / 2) q ∈ Set.Icc (-1 : ℝ) 1)
      (fun _ ↦ by rw [Fin.addCases_left]; constructor <;> norm_num)
      (fun _ ↦ by rw [Fin.addCases_right]; constructor <;> linarith [hA.1, hA.2]) j

private lemma eval_bumpLayer1_left_left {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (bumpLayer1 hd c s).eval x.ofLp (Fin.castAdd 2 (Fin.castAdd d k)) = x k := by
  rw [AffineLayer.eval_apply]
  dsimp [bumpLayer1, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_left, add_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private lemma eval_bumpLayer1_left_right {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    (bumpLayer1 hd c s).eval x.ofLp (Fin.castAdd 2 (Fin.natAdd d k)) = -(x k) := by
  rw [AffineLayer.eval_apply]
  dsimp [bumpLayer1, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_left, Fin.addCases_right, add_zero, ite_mul, neg_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma eval_bumpLayer1_right_zero {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (bumpLayer1 hd c s).eval x.ofLp (Fin.natAdd (d + d) 0) =
      c * x (idx0 hd) + s * x (idx1 hd) := by
  rw [AffineLayer.eval_apply]
  dsimp [bumpLayer1, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_right, Fin.val_zero, ↓reduceIte, add_zero]
  have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · simp [Finset.sum_pair (idx0_ne_idx1 hd), (idx0_ne_idx1 hd).symm]
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]

private lemma eval_bumpLayer1_right_one {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (bumpLayer1 hd c s).eval x.ofLp (Fin.natAdd (d + d) 1) =
      -(c * x (idx0 hd) + s * x (idx1 hd)) := by
  rw [AffineLayer.eval_apply]
  dsimp [bumpLayer1, Matrix.mulVec, dotProduct]
  simp only [Fin.addCases_right, Fin.val_one, one_ne_zero, ↓reduceIte, add_zero]
  have hsub : ({idx0 hd, idx1 hd} : Finset (Fin d)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_pair (idx0_ne_idx1 hd), ↓reduceIte, (idx0_ne_idx1 hd).symm]
    change -c * x (idx0 hd) + -s * x (idx1 hd) = -(c * x (idx0 hd) + s * x (idx1 hd))
    ring
  · intro j _ hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [hj.1, hj.2]

private lemma sum_repu2_bumpLayer1_left {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ m : Fin (d + d),
      repu2 ((bumpLayer1 hd c s).eval x.ofLp (Fin.castAdd 2 m)) = ‖x‖ ^ 2 := by
  rw [Fin.sum_univ_add, ← Finset.sum_add_distrib, EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_bumpLayer1_left_left, eval_bumpLayer1_left_right, repu2_add_repu2_neg]

private lemma sum_repu2_bumpLayer1_right {d : ℕ} (hd : 2 ≤ d) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ r : Fin 2,
      repu2 ((bumpLayer1 hd c s).eval x.ofLp (Fin.natAdd (d + d) r)) =
        (c * x (idx0 hd) + s * x (idx1 hd)) ^ 2 := by
  rw [Fin.sum_univ_two, eval_bumpLayer1_right_zero, eval_bumpLayer1_right_one, repu2_add_repu2_neg]

private lemma eval_bumpLayer2_left {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (2 * M_C)) :
    (bumpLayer2 d M_C δ).eval (multidimAct repu2 ((bumpLayer1 hd c s).eval x.ofLp))
      (Fin.castAdd (10 * M_C) k) = bumpQuad hd c s x := by
  rw [AffineLayer.eval_apply]
  change (∑ i : Fin ((d + d) + 2),
    (bumpLayer2 d M_C δ).weight (Fin.castAdd (10 * M_C) k) i *
      repu2 ((bumpLayer1 hd c s).eval x.ofLp i)) +
    (bumpLayer2 d M_C δ).bias (Fin.castAdd (10 * M_C) k) = bumpQuad hd c s x
  simp only [bumpLayer2, Fin.addCases_left, add_zero]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum]
  rw [sum_repu2_bumpLayer1_left, sum_repu2_bumpLayer1_right]
  unfold bumpQuad
  ring

private lemma eval_bumpLayer2_right {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ) (c s : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin (10 * M_C)) :
    (bumpLayer2 d M_C δ).eval (multidimAct repu2 ((bumpLayer1 hd c s).eval x.ofLp))
      (Fin.natAdd (2 * M_C) k) = bumpRad d δ x := by
  rw [AffineLayer.eval_apply]
  change (∑ i : Fin ((d + d) + 2),
    (bumpLayer2 d M_C δ).weight (Fin.natAdd (2 * M_C) k) i *
      repu2 ((bumpLayer1 hd c s).eval x.ofLp i)) +
    (bumpLayer2 d M_C δ).bias (Fin.natAdd (2 * M_C) k) = bumpRad d δ x
  simp only [bumpLayer2, Fin.addCases_right]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right, zero_mul, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]
  rw [sum_repu2_bumpLayer1_left]
  unfold bumpRad
  ring

private lemma realize_bumpChain {d : ℕ} (hd : 2 ≤ d) (δ : ℝ) (M_C : ℕ)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (A : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (bumpChain hd δ M_C c s A).realize repu2 x.ofLp 0 =
      (M_C : ℝ) * (bumpQuad hd c s x) ^ 2 +
        5 * (M_C : ℝ) * A * repu2 (bumpRad d δ x) := by
  change (bumpLayer3 M_C A).eval
    (multidimAct repu2 ((bumpLayer2 d M_C δ).eval
      (multidimAct repu2 ((bumpLayer1 hd c s).eval x.ofLp)))) 0 = _
  rw [AffineLayer.eval_apply]
  change (∑ j : Fin (2 * M_C + 10 * M_C),
    (bumpLayer3 M_C A).weight 0 j *
      repu2 ((bumpLayer2 d M_C δ).eval
        (multidimAct repu2 ((bumpLayer1 hd c s).eval x.ofLp)) j)) + 0 = _
  rw [add_zero, Fin.sum_univ_add]
  simp only [bumpLayer3, Fin.addCases_left, Fin.addCases_right,
    eval_bumpLayer2_left, eval_bumpLayer2_right, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  rw [repu2_of_nonneg (bumpQuad_nonneg hd hcs x)]
  ring

end BumpFamily

/-! ### 3. Combined Fixed Architecture and Bump Orbital-Derivative Calculus -/

section CombinedArchitecture

private lemma exists_combined_arch_with_bump_family {d : ℕ} (hd : 2 ≤ d)
    {δ αbar ε : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < 1)
    (hε_pos : 0 < ε) (hε_small : 0 < 1 - ε * Real.sqrt d) :
    let M_C : ℕ := ⌈2 * (d : ℝ) ^ 2 / δ ^ 3⌉₊ + 1
    ∃ c₀ : ANNChain d 1,
      (∃ θstar ∈ positiveBranchParamSet c₀ δ,
        IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (fun x ↦ -x)
          (annLyapunovNet c₀ repu2 αbar θstar) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θstar - fun x ↦ ‖x‖) ≤ ENNReal.ofReal ε ∧
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) (fun x ↦ -x) x ≤
            -(1 - ε * Real.sqrt d) * ‖x‖) ∧
      ∀ {c s A : ℝ}, c ^ 2 + s ^ 2 = 1 → A ∈ Set.Icc (0 : ℝ) 1 →
        ∃ θhat ∈ boundedParamSet c₀.paramCount,
          ∀ x : EuclideanSpace ℝ (Fin d),
            annScalarRealize c₀ repu2 θhat x =
              (M_C : ℝ) * (bumpQuad hd c s x) ^ 2 +
                5 * (M_C : ℝ) * A * repu2 (bumpRad d δ x) := by
  intro M_C
  have hnorm_mem : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) ∈ lyapunovTargetSpace d 1 := by
    simpa [one_mul] using norm_mul_mem_lyapunovTargetSpace d 1
  obtain ⟨c_approx, θ_approx, hθ_pos, hhalf_a, hpd_a, _, hfd_a, _, hw1_a, _⟩ :=
    exists_halfBounded_repu_lyapunovNet_w1Infty_approx_on_puncturedDomain
      hδ_pos hαbar_pos hαbar_lt hnorm_mem hε_pos
  let c_a : ANNChain d 1 := annChainOfParams c_approx θ_approx
  let c_b0 : ANNChain d 1 := annChainOfParams (bumpChain hd δ M_C 1 0 0) 0
  let c₀ : ANNChain d 1 := parallelAddBounded c_a c_b0
  let θstar : Fin c₀.paramCount → ℝ := annChainToParams c₀
  have hθ_bdd_a : θ_approx ∈ boundedParamSet c_approx.paramCount :=
    (mem_positiveBranchParamSet_iff.mp hθ_pos).1
  have hca_bdd : annChainToParams c_a ∈ boundedParamSet c_a.paramCount :=
    annChainToParams_ofParams_mem_boundedParamSet c_approx hθ_bdd_a
  have hcb0_bdd : annChainToParams c_b0 ∈ boundedParamSet c_b0.paramCount :=
    annChainToParams_ofParams_mem_boundedParamSet (bumpChain hd δ M_C 1 0 0)
      (zero_mem_boundedParamSet _)
  have hhalf_b0 : HasHalfBoundedLastLayer c_b0 :=
    hasHalfBoundedLastLayer_ofParams_zero (bumpChain hd δ M_C 1 0 0)
  have hθstar_bdd : θstar ∈ boundedParamSet c₀.paramCount :=
    annChainToParams_parallelAddBounded_mem_boundedParamSet hca_bdd hcb0_bdd hhalf_a hhalf_b0
  have hφstar_eq : ∀ x : EuclideanSpace ℝ (Fin d),
      annScalarRealize c₀ repu2 θstar x = annScalarRealize c_approx repu2 θ_approx x := by
    intro x
    rw [annScalarRealize_apply, ofParams_annChainToParams]
    dsimp [c₀, c_a, c_b0]
    rw [realize_parallelAddBounded, realize_ofParams_zero_repu2]
    simp [annScalarRealize_apply]
  have hVstar_eq : annLyapunovNet c₀ repu2 αbar θstar =
      annLyapunovNet c_approx repu2 αbar θ_approx := by
    ext x
    rw [annLyapunovNet_def, annLyapunovNet_def, lyapunovNet_def, lyapunovNet_def,
      hφstar_eq x, hφstar_eq 0]
  have hθstar_pos : θstar ∈ positiveBranchParamSet c₀ δ := by
    rw [mem_positiveBranchParamSet_iff]
    refine ⟨hθstar_bdd, fun x hx ↦ ?_⟩
    rw [hφstar_eq 0, hφstar_eq x]
    exact (mem_positiveBranchParamSet_iff.mp hθ_pos).2 x hx
  have horb_star : ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
      orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) (fun y ↦ -y) x ≤
        -(1 - ε * Real.sqrt d) * ‖x‖ := by
    intro x hx
    rw [hVstar_eq]
    have hx_ne : x ≠ 0 := ne_zero_of_mem_puncturedDomain hδ_pos hx
    have hnorm_orb := orbitalDeriv_norm_neg_id hx_ne
    have hdiff := (fderiv ℝ (annLyapunovNet c_approx repu2 αbar θ_approx) x -
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x).le_opNorm (-x)
    have hsub_val : (fderiv ℝ (annLyapunovNet c_approx repu2 αbar θ_approx) x -
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) x) (-x) =
        orbitalDeriv (annLyapunovNet c_approx repu2 αbar θ_approx) (fun y ↦ -y) x + ‖x‖ := by
      simp at hnorm_orb ⊢
      linarith
    rw [hsub_val, Real.norm_eq_abs, norm_neg] at hdiff
    have hle_eps : orbitalDeriv (annLyapunovNet c_approx repu2 αbar θ_approx) (fun y ↦ -y) x +
        ‖x‖ ≤ ε * ‖x‖ := by
      have h1 : orbitalDeriv (annLyapunovNet c_approx repu2 αbar θ_approx) (fun y ↦ -y) x + ‖x‖ ≤
          |orbitalDeriv (annLyapunovNet c_approx repu2 αbar θ_approx) (fun y ↦ -y) x + ‖x‖| :=
        le_abs_self _
      have h2 := mul_le_mul_of_nonneg_right (hfd_a x hx) (norm_nonneg x)
      linarith
    have hsqrt_ge : (1 : ℝ) ≤ Real.sqrt d := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
      simpa using Real.sqrt_le_sqrt hd1
    have heps_le : ε * ‖x‖ ≤ ε * Real.sqrt d * ‖x‖ := by
      have h1 : ε ≤ ε * Real.sqrt d := le_mul_of_one_le_right hε_pos.le hsqrt_ge
      exact mul_le_mul_of_nonneg_right h1 (norm_nonneg x)
    linarith
  have hdelta_star : IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (fun y ↦ -y)
      (annLyapunovNet c₀ repu2 αbar θstar) := by
    rw [isDeltaAccurateLyapunovOn_iff]
    refine ⟨hVstar_eq ▸ hpd_a, fun x hx ↦ ?_⟩
    have hx_pos : 0 < ‖x‖ := norm_pos_of_mem_puncturedDomain hδ_pos hx
    have hneg : -(1 - ε * Real.sqrt d) * ‖x‖ < 0 := by nlinarith
    exact (horb_star x hx).trans_lt hneg
  refine ⟨c₀, ⟨θstar, hθstar_pos, hdelta_star, hVstar_eq ▸ hw1_a, horb_star⟩, ?_⟩
  intro c s A hcs hA
  let c_bad : ANNChain d 1 :=
    parallelAddBounded (annChainOfParams c_a 0) (bumpChain hd δ M_C c s A)
  have hsame : SameArch c₀ c_bad := by
    refine SameArch.parallelAddBounded (SameArch.ofParams_right c_a 0) ?_
    exact sameArch_trans (SameArch.ofParams_right (bumpChain hd δ M_C 1 0 0) 0).symm
      (sameArch_bumpChain hd δ M_C 1 0 0 c s A)
  have hbad_bdd : annChainToParams c_bad ∈ boundedParamSet c_bad.paramCount :=
    annChainToParams_parallelAddBounded_mem_boundedParamSet
      (annChainToParams_ofParams_mem_boundedParamSet c_a (zero_mem_boundedParamSet _))
      (annChainToParams_bumpChain_mem_boundedParamSet hd hδ_pos hδ_lt M_C hcs hA)
      (hasHalfBoundedLastLayer_ofParams_zero c_a)
      (hasHalfBoundedLastLayer_bumpChain hd δ M_C c s hA)
  obtain ⟨θhat, hθhat_bdd, hθhat_eq⟩ := hsame.exists_bounded_ofParams hbad_bdd
  refine ⟨θhat, hθhat_bdd, fun x ↦ ?_⟩
  rw [annScalarRealize_apply, hθhat_eq]
  dsimp [c_bad]
  rw [realize_parallelAddBounded, realize_ofParams_zero_repu2, Pi.zero_apply, zero_add,
    realize_bumpChain hd δ M_C hcs A x]

private lemma orbitalDeriv_bumpScalar_on_punctured {d : ℕ} (hd : 2 ≤ d)
    {δ : ℝ} (hδ_pos : 0 < δ) (M_C : ℕ) {c s A : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ∀ y : EuclideanSpace ℝ (Fin d),
      φ y = (M_C : ℝ) * (bumpQuad hd c s y) ^ 2 +
        5 * (M_C : ℝ) * A * repu2 (bumpRad d δ y))
    {x : EuclideanSpace ℝ (Fin d)} (hx_norm : δ ≤ ‖x‖) :
    φ x = (M_C : ℝ) * (bumpQuad hd c s x) ^ 2 ∧
      DifferentiableAt ℝ φ x ∧
      orbitalDeriv φ (fun y ↦ -y) x = -4 * ((M_C : ℝ) * (bumpQuad hd c s x) ^ 2) := by
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ (M_C : ℝ) * (bumpQuad hd c s y) ^ 2
  have hU_open : IsOpen {y : EuclideanSpace ℝ (Fin d) | δ ^ 2 / 2 < ‖y‖ ^ 2} :=
    isOpen_lt continuous_const (continuous_norm.pow 2)
  have hx_mem : δ ^ 2 / 2 < ‖x‖ ^ 2 := by nlinarith
  have hev : φ =ᶠ[nhds x] Q := by
    filter_upwards [hU_open.mem_nhds hx_mem] with y hy
    rw [hφ y, repu2_of_nonpos (bumpRad_neg_of_sq_gt hd hy).le]
    simp [Q]
  have hQ_diff : DifferentiableAt ℝ Q x := differentiable_bumpQuad_sq hd c s (M_C : ℝ) x
  have hφ_diff : DifferentiableAt ℝ φ x := hQ_diff.congr_of_eventuallyEq hev
  have hQ_orb : orbitalDeriv Q (fun y ↦ -y) x = -4 * Q x := by
    have h := orbitalDeriv_neg_id_of_posHomogeneous 4 hQ_diff fun t _ ↦ by
      dsimp [Q]; rw [bumpQuad_smul]; ring
    simpa using h
  refine ⟨hev.eq_of_nhds, hφ_diff, ?_⟩
  rw [orbitalDeriv_def, hev.fderiv_eq, ← orbitalDeriv_def, hQ_orb]

private lemma four_mul_bumpQuad_sq_ge {d : ℕ} (hd : 2 ≤ d) {δ : ℝ} (hδ_pos : 0 < δ)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) {x : EuclideanSpace ℝ (Fin d)} (hx_norm : δ ≤ ‖x‖) :
    let M_C : ℕ := ⌈2 * (d : ℝ) ^ 2 / δ ^ 3⌉₊ + 1
    2 * ‖x‖ ≤ 4 * ((M_C : ℝ) * (bumpQuad hd c s x) ^ 2) := by
  intro M_C
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbq : ‖x‖ ^ 2 / (2 * (d : ℝ)) ≤ bumpQuad hd c s x := bumpQuad_ge_half_norm_sq hd hcs x
  have hsq : ‖x‖ ^ 4 / (4 * (d : ℝ) ^ 2) ≤ (bumpQuad hd c s x) ^ 2 := by
    have h1 : (‖x‖ ^ 2 / (2 * (d : ℝ))) ^ 2 ≤ (bumpQuad hd c s x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hbq 2
    have h2 : (‖x‖ ^ 2 / (2 * (d : ℝ))) ^ 2 = ‖x‖ ^ 4 / (4 * (d : ℝ) ^ 2) := by ring
    linarith
  have hMC_ge : 2 * (d : ℝ) ^ 2 / δ ^ 3 ≤ (M_C : ℝ) := by
    have hceil := Nat.le_ceil (2 * (d : ℝ) ^ 2 / δ ^ 3)
    dsimp [M_C]
    push_cast
    linarith
  have hMC_mul : 2 * (d : ℝ) ^ 2 ≤ (M_C : ℝ) * δ ^ 3 := (div_le_iff₀ (by positivity)).mp hMC_ge
  have hcube : δ ^ 3 ≤ ‖x‖ ^ 3 := pow_le_pow_left₀ hδ_pos.le hx_norm 3
  have hMC_norm : 2 * (d : ℝ) ^ 2 * ‖x‖ ≤ (M_C : ℝ) * ‖x‖ ^ 4 := by
    have h1 : (M_C : ℝ) * δ ^ 3 ≤ (M_C : ℝ) * ‖x‖ ^ 3 :=
      mul_le_mul_of_nonneg_left hcube (Nat.cast_nonneg M_C)
    have h2 : 2 * (d : ℝ) ^ 2 ≤ (M_C : ℝ) * ‖x‖ ^ 3 := hMC_mul.trans h1
    have h3 := mul_le_mul_of_nonneg_right h2 (norm_nonneg x)
    linarith [show (M_C : ℝ) * ‖x‖ ^ 3 * ‖x‖ = (M_C : ℝ) * ‖x‖ ^ 4 by ring]
  have h4 : (M_C : ℝ) * ‖x‖ ^ 4 / (d : ℝ) ^ 2 ≤ 4 * ((M_C : ℝ) * (bumpQuad hd c s x) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * (M_C : ℝ))
    have heq : 4 * (M_C : ℝ) * (‖x‖ ^ 4 / (4 * (d : ℝ) ^ 2)) =
        (M_C : ℝ) * ‖x‖ ^ 4 / (d : ℝ) ^ 2 := by field_simp
    linarith
  have hdiv : 2 * ‖x‖ ≤ (M_C : ℝ) * ‖x‖ ^ 4 / (d : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  exact hdiv.trans h4

end CombinedArchitecture

/-! ### 4. Main Counterexamples to Literal Unrestricted-`Θ` Claims -/

section MainCounterexamples

/-- **Disproof of uniform orbital-derivative Lipschitzness on unrestricted `Θ = [-1, 1]^m`**:
for any `d ≥ 2`, `0 < δ < 1`, `0 < αbar < 1`, and `0 < ε` with `0 < 1 - ε * √d`, there exists a
fixed RePU network architecture `c₀ : ANNChain d 1` satisfying the orbital-derivative approximation
properties on `f(x) = -x` and `V^*(x) = ‖x‖` via a positive-branch parameter vector
`θstar ∈ positiveBranchParamSet c₀ δ`, yet no finite constant `M : ℝ` makes
`x ↦ orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) (fun x ↦ -x) x` `M`-Lipschitz on
`puncturedDomain (unitSymmCube d) δ` uniformly over `θ ∈ boundedParamSet c₀.paramCount`. -/
theorem not_exists_uniform_lipschitz_orbitalDeriv_on_boundedParamSet {d : ℕ} (hd : 2 ≤ d)
    {δ αbar ε : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < 1)
    (hε_pos : 0 < ε) (hε_small : 0 < 1 - ε * Real.sqrt d) :
    ∃ c₀ : ANNChain d 1,
      (∃ θstar ∈ positiveBranchParamSet c₀ δ,
        IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (fun x ↦ -x)
          (annLyapunovNet c₀ repu2 αbar θstar) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θstar - fun x ↦ ‖x‖) ≤ ENNReal.ofReal ε ∧
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) (fun x ↦ -x) x ≤
            -(1 - ε * Real.sqrt d) * ‖x‖) ∧
      ¬ ∃ M : ℝ, ∀ θ ∈ boundedParamSet c₀.paramCount,
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
        ∀ y ∈ puncturedDomain (unitSymmCube d) δ,
          |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) (fun x ↦ -x) y -
            orbitalDeriv (annLyapunovNet c₀ repu2 αbar θ) (fun x ↦ -x) x| ≤ M * ‖y - x‖ := by
  let M_C : ℕ := ⌈2 * (d : ℝ) ^ 2 / δ ^ 3⌉₊ + 1
  have hMC_pos : (0 : ℝ) < (M_C : ℝ) := by dsimp [M_C]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₀, hstar, hfamily⟩ :=
    exists_combined_arch_with_bump_family hd hδ_pos hδ_lt hαbar_pos hαbar_lt hε_pos hε_small
  refine ⟨c₀, hstar, ?_⟩
  rintro ⟨M, hM⟩
  have hcs : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 := by norm_num
  let u : EuclideanSpace ℝ (Fin d) := dirVec hd 1 0
  let B0 : ℝ := 5 * (M_C : ℝ) * repu2 (bumpRad d δ 0)
  have hB0_eq : B0 = 5 * (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) := by
    dsimp [B0]
    rw [bumpRad_zero, repu2_of_nonneg (by positivity)]
    ring
  have hB0_pos : 0 < B0 := by rw [hB0_eq]; positivity
  let q_lo : ℝ := (M_C : ℝ) * δ ^ 4 / (4 * (d : ℝ) ^ 2)
  let q_hi : ℝ := (M_C : ℝ) / (4 * (d : ℝ) ^ 2)
  have hq_lo_pos : 0 < q_lo := by dsimp [q_lo]; positivity
  have hq_lo_lt_B0 : q_lo < B0 := by
    rw [hB0_eq]
    dsimp [q_lo]
    have hpos : (0 : ℝ) < (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) := by positivity
    linarith [show (M_C : ℝ) * δ ^ 4 / (4 * (d : ℝ) ^ 2) =
      4 * ((M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2)) by ring,
      show 5 * (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) =
      5 * ((M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2)) by ring]
  have hq_lo_lt_hi : q_lo < q_hi := by
    dsimp [q_lo, q_hi]
    have hδ4 : δ ^ 4 < 1 := by
      simpa using pow_lt_pow_left₀ hδ_lt hδ_pos.le (by norm_num : 4 ≠ 0)
    exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  let t : ℝ := (q_lo + min B0 q_hi) / 2
  have hq_lo_lt_t : q_lo < t := by
    have : q_lo < min B0 q_hi := lt_min hq_lo_lt_B0 hq_lo_lt_hi
    dsimp [t]; linarith
  have ht_pos : 0 < t := hq_lo_pos.trans hq_lo_lt_t
  have ht_lt_B0 : t < B0 := by
    have : min B0 q_hi ≤ B0 := min_le_left _ _
    dsimp [t]; linarith
  have ht_lt_hi : t < q_hi := by
    have : min B0 q_hi ≤ q_hi := min_le_right _ _
    dsimp [t]; linarith
  let A : ℝ := t / B0
  have hA_mem : A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hB0_pos).mpr ht_lt_B0.le⟩
  obtain ⟨θhat, hθhat_bdd, hφ⟩ := hfamily hcs hA_mem
  have hφ0 : annScalarRealize c₀ repu2 θhat 0 = t := by
    rw [hφ 0, bumpQuad_zero]
    have : 5 * (M_C : ℝ) * (t / B0) * repu2 (bumpRad d δ 0) = t * (B0 / B0) := by
      dsimp [B0]; ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [show 5 * (M_C : ℝ) * A * repu2 (bumpRad d δ 0) = t * (B0 / B0) from this,
      div_self hB0_pos.ne', mul_one]
  let rstar : ℝ := (4 * (d : ℝ) ^ 2 * t / (M_C : ℝ)) ^ ((1 : ℝ) / 4)
  have hrstar_nonneg : 0 ≤ rstar := Real.rpow_nonneg (by positivity) _
  have hrstar_pow4 : rstar ^ 4 = 4 * (d : ℝ) ^ 2 * t / (M_C : ℝ) := by
    dsimp [rstar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hδ_lt_rstar : δ < rstar := by
    have h4 : δ ^ 4 < rstar ^ 4 := by
      rw [hrstar_pow4]
      have hq : δ ^ 4 = 4 * (d : ℝ) ^ 2 * q_lo / (M_C : ℝ) := by dsimp [q_lo]; field_simp
      rw [hq]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hq_lo_lt_t (by positivity)) hMC_pos
    by_contra hle
    push Not at hle
    have : rstar ^ 4 ≤ δ ^ 4 := pow_le_pow_left₀ hrstar_nonneg hle 4
    linarith
  have hrstar_lt_one : rstar < 1 := by
    have h4 : rstar ^ 4 < (1 : ℝ) ^ 4 := by
      rw [hrstar_pow4, one_pow]
      have hq : (1 : ℝ) = 4 * (d : ℝ) ^ 2 * q_hi / (M_C : ℝ) := by dsimp [q_hi]; field_simp
      rw [hq]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht_lt_hi (by positivity)) hMC_pos
    by_contra hle
    push Not at hle
    have : (1 : ℝ) ^ 4 ≤ rstar ^ 4 := pow_le_pow_left₀ zero_le_one hle 4
    linarith
  let M' : ℝ := max M 0 + 1
  have hM'_pos : 0 < M' := by dsimp [M']; linarith [le_max_right M 0]
  have hM_le_M' : M ≤ M' := by dsimp [M']; linarith [le_max_left M 0]
  let η : ℝ := min ((rstar - δ) / 2) (min ((1 - rstar) / 2) (t / M'))
  have hη_pos : 0 < η :=
    lt_min (by linarith) (lt_min (by linarith) (div_pos ht_pos hM'_pos))
  have hη_lo : δ < rstar - η := by
    have : η ≤ (rstar - δ) / 2 := min_le_left _ _
    linarith
  have hη_hi : rstar + η < 1 := by
    have : η ≤ (1 - rstar) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hη_M : M' * η ≤ t := by
    have h1 : η ≤ t / M' := (min_le_right _ _).trans (min_le_right _ _)
    exact (le_div_iff₀' hM'_pos).mp h1
  let xm : EuclideanSpace ℝ (Fin d) := (rstar - η) • u
  let xp : EuclideanSpace ℝ (Fin d) := (rstar + η) • u
  have hxm_mem : xm ∈ puncturedDomain (unitSymmCube d) δ :=
    smul_dirVec_mem_puncturedDomain hd hδ_pos hη_lo.le (by linarith) hcs
  have hxp_mem : xp ∈ puncturedDomain (unitSymmCube d) δ :=
    smul_dirVec_mem_puncturedDomain hd hδ_pos (by linarith) hη_hi.le hcs
  have hxm_norm : ‖xm‖ = rstar - η := by
    dsimp [xm, u]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_dirVec hd hcs, mul_one]
  have hxp_norm : ‖xp‖ = rstar + η := by
    dsimp [xp, u]
    rw [norm_smul, Real.norm_of_nonneg (by linarith), norm_dirVec hd hcs, mul_one]
  have hQm : (M_C : ℝ) * (bumpQuad hd 1 0 xm) ^ 2 =
      (M_C : ℝ) * (rstar - η) ^ 4 / (4 * (d : ℝ) ^ 2) := by
    dsimp [xm, u]; rw [bumpQuad_smul_dirVec hd hcs]; ring
  have hQp : (M_C : ℝ) * (bumpQuad hd 1 0 xp) ^ 2 =
      (M_C : ℝ) * (rstar + η) ^ 4 / (4 * (d : ℝ) ^ 2) := by
    dsimp [xp, u]; rw [bumpQuad_smul_dirVec hd hcs]; ring
  have hQm_lt_t : (M_C : ℝ) * (bumpQuad hd 1 0 xm) ^ 2 < t := by
    rw [hQm]
    have h4 : (rstar - η) ^ 4 < rstar ^ 4 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have ht_eq : t = (M_C : ℝ) * rstar ^ 4 / (4 * (d : ℝ) ^ 2) := by
      rw [hrstar_pow4]; field_simp
    rw [ht_eq]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h4 hMC_pos) (by positivity)
  have ht_lt_Qp : t < (M_C : ℝ) * (bumpQuad hd 1 0 xp) ^ 2 := by
    rw [hQp]
    have h4 : rstar ^ 4 < (rstar + η) ^ 4 :=
      pow_lt_pow_left₀ (by linarith) hrstar_nonneg (by norm_num)
    have ht_eq : t = (M_C : ℝ) * rstar ^ 4 / (4 * (d : ℝ) ^ 2) := by
      rw [hrstar_pow4]; field_simp
    rw [ht_eq]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h4 hMC_pos) (by positivity)
  obtain ⟨hφm_val, hφm_diff, hφm_orb⟩ :=
    orbitalDeriv_bumpScalar_on_punctured hd hδ_pos M_C hφ (by rw [hxm_norm]; exact hη_lo.le)
  obtain ⟨hφp_val, hφp_diff, hφp_orb⟩ :=
    orbitalDeriv_bumpScalar_on_punctured hd hδ_pos M_C hφ (by rw [hxp_norm]; linarith)
  have hV_eq : annLyapunovNet c₀ repu2 αbar θhat =
      lyapunovNet (annScalarRealize c₀ repu2 θhat) αbar := by
    ext z; exact annLyapunovNet_def c₀ repu2 αbar θhat z
  have hxm_ne : xm ≠ 0 := ne_zero_of_mem_puncturedDomain hδ_pos hxm_mem
  have hxp_ne : xp ≠ 0 := ne_zero_of_mem_puncturedDomain hδ_pos hxp_mem
  have horb_m : orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xm =
      4 * ((M_C : ℝ) * (bumpQuad hd 1 0 xm) ^ 2) - αbar * (rstar - η) := by
    rw [hV_eq, orbitalDeriv_lyapunovNet_of_lt (fun y ↦ -y) hφm_diff hxm_ne (by linarith),
      hφm_orb, orbitalDeriv_norm_neg_id hxm_ne, hxm_norm]
    ring
  have horb_p : orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xp =
      -4 * ((M_C : ℝ) * (bumpQuad hd 1 0 xp) ^ 2) - αbar * (rstar + η) := by
    rw [hV_eq, orbitalDeriv_lyapunovNet_of_gt (fun y ↦ -y) hφp_diff hxp_ne (by linarith),
      hφp_orb, orbitalDeriv_norm_neg_id hxp_ne, hxp_norm]
    ring
  have hlip := hM θhat hθhat_bdd xm hxm_mem xp hxp_mem
  have hdist : ‖xp - xm‖ = 2 * η := by
    have hsub : xp - xm = (2 * η) • u := by
      dsimp [xp, xm]; rw [← sub_smul]; congr 1; ring
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), norm_dirVec hd hcs, mul_one]
  have hQm_nonneg : 0 ≤ (M_C : ℝ) * (bumpQuad hd 1 0 xm) ^ 2 := by positivity
  have hgap : 4 * t <
      orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xm -
        orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xp := by
    rw [horb_m, horb_p]
    have hαη : 0 < αbar * η := mul_pos hαbar_pos hη_pos
    linarith
  have habs_ge :
      orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xm -
        orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xp ≤
      |orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xp -
        orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) xm| := by
    rw [abs_sub_comm]
    exact le_abs_self _
  rw [hdist] at hlip
  have hMη : M * η ≤ M' * η := mul_le_mul_of_nonneg_right hM_le_M' hη_pos.le
  have hbound : M * (2 * η) ≤ 2 * t := by
    calc M * (2 * η) = 2 * (M * η) := by ring
      _ ≤ 2 * (M' * η) := by linarith
      _ ≤ 2 * t := by linarith
  linarith

/-- **Disproof of empirical-risk certification over unrestricted `Θ = [-1, 1]^m`**:
for any `d ≥ 2`, `0 < δ < 1`, `0 < αbar < 1`, `0 < ε` with `0 < 1 - ε * √d`, and
`γbar ≤ 1 - ε * √d`, there exists a single fixed RePU architecture `c₀ : ANNChain d 1`
(independent of the sample size `N` and collocation points `pts`) satisfying the orbital-derivative
approximation conclusion via `θstar ∈ positiveBranchParamSet c₀ δ`, such that for every `N > 0`
and every finite collocation set `pts : Fin N → puncturedDomain (unitSymmCube d) δ`, there exists
a bounded parameter vector `θhat ∈ boundedParamSet c₀.paramCount` attaining exact zero `L¹` and
`L²` empirical Lyapunov risk (hence globally minimizing both functionals over
`boundedParamSet c₀.paramCount`) while failing `IsDeltaAccurateLyapunovOn (unitSymmCube d) δ`. -/
theorem not_all_boundedParamSet_empiricalLyapunovRisk_minimizers_deltaAccurate {d : ℕ} (hd : 2 ≤ d)
    {δ αbar ε γbar : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1)
    (hαbar_pos : 0 < αbar) (hαbar_lt : αbar < 1)
    (hε_pos : 0 < ε) (hε_small : 0 < 1 - ε * Real.sqrt d)
    (hγbar_le : γbar ≤ 1 - ε * Real.sqrt d) :
    ∃ c₀ : ANNChain d 1,
      (∃ θstar ∈ positiveBranchParamSet c₀ δ,
        IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (fun x ↦ -x)
          (annLyapunovNet c₀ repu2 αbar θstar) ∧
        w1InftyENormOn (puncturedDomain (unitSymmCube d) δ)
          (annLyapunovNet c₀ repu2 αbar θstar - fun x ↦ ‖x‖) ≤ ENNReal.ofReal ε ∧
        ∀ x ∈ puncturedDomain (unitSymmCube d) δ,
          orbitalDeriv (annLyapunovNet c₀ repu2 αbar θstar) (fun x ↦ -x) x ≤
            -(1 - ε * Real.sqrt d) * ‖x‖) ∧
      ∀ (N : ℕ), 0 < N →
        ∀ pts : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ i : Fin N, pts i ∈ puncturedDomain (unitSymmCube d) δ) →
          ∃ θhat ∈ boundedParamSet c₀.paramCount,
            empiricalLyapunovRiskL1 pts (fun x ↦ -x) γbar
              (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            empiricalLyapunovRisk pts (fun x ↦ -x) γbar
              (annLyapunovNet c₀ repu2 αbar θhat) = 0 ∧
            (∀ θ ∈ boundedParamSet c₀.paramCount,
              empiricalLyapunovRiskL1 pts (fun x ↦ -x) γbar
                (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRiskL1 pts (fun x ↦ -x) γbar
                  (annLyapunovNet c₀ repu2 αbar θ)) ∧
            (∀ θ ∈ boundedParamSet c₀.paramCount,
              empiricalLyapunovRisk pts (fun x ↦ -x) γbar
                (annLyapunovNet c₀ repu2 αbar θhat) ≤
                empiricalLyapunovRisk pts (fun x ↦ -x) γbar
                  (annLyapunovNet c₀ repu2 αbar θ)) ∧
            ¬ IsDeltaAccurateLyapunovOn (unitSymmCube d) δ (fun x ↦ -x)
              (annLyapunovNet c₀ repu2 αbar θhat) := by
  let M_C : ℕ := ⌈2 * (d : ℝ) ^ 2 / δ ^ 3⌉₊ + 1
  have hMC_pos : (0 : ℝ) < (M_C : ℝ) := by dsimp [M_C]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨c₀, hstar, hfamily⟩ :=
    exists_combined_arch_with_bump_family hd hδ_pos hδ_lt hαbar_pos hαbar_lt hε_pos hε_small
  refine ⟨c₀, hstar, fun N hN pts hpts ↦ ?_⟩
  let bad : Set ℝ :=
    ((fun i : Fin N ↦ pts i (idx0 hd) / δ) '' Set.univ) ∪
      ((fun i : Fin N ↦ -(pts i (idx0 hd)) / δ) '' Set.univ)
  have hbad_fin : bad.Finite :=
    (Set.finite_univ.image _).union (Set.finite_univ.image _)
  have hgood_nonempty : (Set.Ioo (0 : ℝ) 1 \ bad).Nonempty :=
    ((Set.Ioo_infinite zero_lt_one).sdiff hbad_fin).nonempty
  obtain ⟨c, hc_mem, hc_not_bad⟩ := hgood_nonempty
  let s : ℝ := Real.sqrt (1 - c ^ 2)
  have h1c_nonneg : 0 ≤ 1 - c ^ 2 := by nlinarith [hc_mem.1, hc_mem.2]
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [s]; rw [Real.sq_sqrt h1c_nonneg]; ring
  let u : EuclideanSpace ℝ (Fin d) := dirVec hd c s
  have hpts_ne : ∀ i : Fin N, pts i ≠ δ • u ∧ pts i ≠ -(δ • u) := by
    intro i
    constructor
    · intro h
      apply hc_not_bad
      refine Or.inl ⟨i, Set.mem_univ i, ?_⟩
      have hi0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z (idx0 hd)) h
      simp only [u, PiLp.smul_apply, smul_eq_mul, dirVec_idx0] at hi0
      dsimp only
      rw [hi0, mul_div_cancel_left₀ c hδ_pos.ne']
    · intro h
      apply hc_not_bad
      refine Or.inr ⟨i, Set.mem_univ i, ?_⟩
      have hi0 := congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z (idx0 hd)) h
      simp only [u, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, dirVec_idx0] at hi0
      dsimp only
      rw [hi0, neg_neg, mul_div_cancel_left₀ c hδ_pos.ne']
  let Q : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (M_C : ℝ) * (bumpQuad hd c s x) ^ 2
  have hQ_u : Q (δ • u) = (M_C : ℝ) * δ ^ 4 / (4 * (d : ℝ) ^ 2) := by
    dsimp [Q, u]; rw [bumpQuad_smul_dirVec hd hcs]; ring
  have hQ_lt : ∀ i : Fin N, Q (δ • u) < Q (pts i) := by
    intro i
    have hnorm_i : δ ≤ ‖pts i‖ := (mem_puncturedDomain_iff.mp (hpts i)).2
    have hbq_lt := bumpQuad_gt_of_ne_pm_smul_dirVec hd hδ_pos hcs hnorm_i
      (hpts_ne i).1 (hpts_ne i).2
    have hsq_lt : (δ ^ 2 / (2 * (d : ℝ))) ^ 2 < (bumpQuad hd c s (pts i)) ^ 2 :=
      pow_lt_pow_left₀ hbq_lt (by positivity) (by norm_num)
    have h1 : (M_C : ℝ) * (δ ^ 2 / (2 * (d : ℝ))) ^ 2 = Q (δ • u) := by rw [hQ_u]; ring
    rw [← h1]
    exact mul_lt_mul_of_pos_left hsq_lt hMC_pos
  have huniv_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  let m_X : ℝ := Finset.univ.inf' huniv_ne (fun i : Fin N ↦ Q (pts i))
  have hQu_lt_mX : Q (δ • u) < m_X :=
    (Finset.lt_inf'_iff huniv_ne).mpr fun i _ ↦ hQ_lt i
  have hmX_le : ∀ i : Fin N, m_X ≤ Q (pts i) := fun i ↦
    Finset.inf'_le (fun j : Fin N ↦ Q (pts j)) (Finset.mem_univ i)
  let B0 : ℝ := 5 * (M_C : ℝ) * repu2 (bumpRad d δ 0)
  have hB0_eq : B0 = 5 * (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) := by
    dsimp [B0]
    rw [bumpRad_zero, repu2_of_nonneg (by positivity)]
    ring
  have hB0_pos : 0 < B0 := by rw [hB0_eq]; positivity
  have hQu_pos : 0 < Q (δ • u) := by rw [hQ_u]; positivity
  have hQu_lt_B0 : Q (δ • u) < B0 := by
    rw [hQ_u, hB0_eq]
    have hpos : (0 : ℝ) < (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) := by positivity
    linarith [show (M_C : ℝ) * δ ^ 4 / (4 * (d : ℝ) ^ 2) =
      4 * ((M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2)) by ring,
      show 5 * (M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2) =
      5 * ((M_C : ℝ) * δ ^ 4 / (16 * (d : ℝ) ^ 2)) by ring]
  let t : ℝ := min B0 ((Q (δ • u) + m_X) / 2)
  have hQu_lt_t : Q (δ • u) < t := lt_min hQu_lt_B0 (by linarith)
  have ht_pos : 0 < t := hQu_pos.trans hQu_lt_t
  have ht_le_B0 : t ≤ B0 := min_le_left _ _
  have ht_lt_mX : t < m_X := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let A : ℝ := t / B0
  have hA_mem : A ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hB0_pos).mpr ht_le_B0⟩
  obtain ⟨θhat, hθhat_bdd, hφ⟩ := hfamily hcs hA_mem
  have hφ0 : annScalarRealize c₀ repu2 θhat 0 = t := by
    rw [hφ 0, bumpQuad_zero]
    have : 5 * (M_C : ℝ) * (t / B0) * repu2 (bumpRad d δ 0) = t * (B0 / B0) := by
      dsimp [B0]; ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add]
    rw [show 5 * (M_C : ℝ) * A * repu2 (bumpRad d δ 0) = t * (B0 / B0) from this,
      div_self hB0_pos.ne', mul_one]
  have hV_eq : annLyapunovNet c₀ repu2 αbar θhat =
      lyapunovNet (annScalarRealize c₀ repu2 θhat) αbar := by
    ext z; exact annLyapunovNet_def c₀ repu2 αbar θhat z
  have hγ_le_two : γbar ≤ 2 := by
    have : 0 ≤ ε * Real.sqrt d := mul_nonneg hε_pos.le (Real.sqrt_nonneg d)
    linarith
  have horb_pts : ∀ i : Fin N,
      orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) (pts i) ≤
        -γbar * ‖pts i‖ := by
    intro i
    have hnorm_i : δ ≤ ‖pts i‖ := (mem_puncturedDomain_iff.mp (hpts i)).2
    have hne_i : pts i ≠ 0 := ne_zero_of_mem_puncturedDomain hδ_pos (hpts i)
    obtain ⟨hφi_val, hφi_diff, hφi_orb⟩ :=
      orbitalDeriv_bumpScalar_on_punctured hd hδ_pos M_C hφ hnorm_i
    have hgt : annScalarRealize c₀ repu2 θhat 0 < annScalarRealize c₀ repu2 θhat (pts i) := by
      rw [hφ0, hφi_val]; exact ht_lt_mX.trans_le (hmX_le i)
    rw [hV_eq, orbitalDeriv_lyapunovNet_of_gt (fun y ↦ -y) hφi_diff hne_i hgt,
      hφi_orb, orbitalDeriv_norm_neg_id hne_i]
    have h4Q := four_mul_bumpQuad_sq_ge hd hδ_pos hcs hnorm_i
    nlinarith [norm_nonneg (pts i)]
  have hrisk1 : empiricalLyapunovRiskL1 pts (fun y ↦ -y) γbar
      (annLyapunovNet c₀ repu2 αbar θhat) = 0 :=
    (empiricalLyapunovRiskL1_eq_zero_iff hN pts (fun y ↦ -y) γbar _).mpr horb_pts
  have hrisk2 : empiricalLyapunovRisk pts (fun y ↦ -y) γbar
      (annLyapunovNet c₀ repu2 αbar θhat) = 0 :=
    (empiricalLyapunovRisk_eq_zero_iff hN pts (fun y ↦ -y) γbar _).mpr horb_pts
  have hmin1 : ∀ θ ∈ boundedParamSet c₀.paramCount,
      empiricalLyapunovRiskL1 pts (fun y ↦ -y) γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
        empiricalLyapunovRiskL1 pts (fun y ↦ -y) γbar (annLyapunovNet c₀ repu2 αbar θ) :=
    fun _ _ ↦ hrisk1.le.trans (empiricalLyapunovRiskL1_nonneg pts (fun y ↦ -y) γbar _)
  have hmin2 : ∀ θ ∈ boundedParamSet c₀.paramCount,
      empiricalLyapunovRisk pts (fun y ↦ -y) γbar (annLyapunovNet c₀ repu2 αbar θhat) ≤
        empiricalLyapunovRisk pts (fun y ↦ -y) γbar (annLyapunovNet c₀ repu2 αbar θ) :=
    fun _ _ ↦ hrisk2.le.trans (empiricalLyapunovRisk_nonneg pts (fun y ↦ -y) γbar _)
  refine ⟨θhat, hθhat_bdd, hrisk1, hrisk2, hmin1, hmin2, ?_⟩
  intro hlyap
  have hy_mem : δ • u ∈ puncturedDomain (unitSymmCube d) δ :=
    smul_dirVec_mem_puncturedDomain hd hδ_pos le_rfl hδ_lt.le hcs
  have hy_norm : ‖δ • u‖ = δ := by
    dsimp [u]; rw [norm_smul, Real.norm_of_nonneg hδ_pos.le, norm_dirVec hd hcs, mul_one]
  have hy_ne : δ • u ≠ 0 := ne_zero_of_mem_puncturedDomain hδ_pos hy_mem
  obtain ⟨hφy_val, hφy_diff, hφy_orb⟩ :=
    orbitalDeriv_bumpScalar_on_punctured hd hδ_pos M_C hφ (by rw [hy_norm])
  have hlt : annScalarRealize c₀ repu2 θhat (δ • u) < annScalarRealize c₀ repu2 θhat 0 := by
    rw [hφ0, hφy_val]; exact hQu_lt_t
  have horb_y : orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) (δ • u) =
      4 * Q (δ • u) - αbar * δ := by
    rw [hV_eq, orbitalDeriv_lyapunovNet_of_lt (fun y ↦ -y) hφy_diff hy_ne hlt,
      hφy_orb, orbitalDeriv_norm_neg_id hy_ne, hy_norm]
    dsimp [Q]; ring
  have h4Qy : 2 * δ ≤ 4 * Q (δ • u) := by
    have := four_mul_bumpQuad_sq_ge hd hδ_pos hcs (x := δ • u) (by rw [hy_norm])
    rw [hy_norm] at this
    exact this
  have hpos_y : 0 < orbitalDeriv (annLyapunovNet c₀ repu2 αbar θhat) (fun y ↦ -y) (δ • u) := by
    rw [horb_y]; nlinarith
  have hneg_y := (isDeltaAccurateLyapunovOn_iff.mp hlyap).2 (δ • u) hy_mem
  linarith

end MainCounterexamples

end

end Papers.arxiv_2109_13359
