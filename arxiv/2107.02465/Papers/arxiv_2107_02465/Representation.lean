module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingshang Hu, Xiaojuan Li, Xinpeng Li, "A
   note on the convergence rate of Peng's law of large numbers under sublinear expectations",
   arXiv:2107.02465, https://arxiv.org/abs/2107.02465. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_02465.Preliminaries
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Credal Representation Theorem and Conditional Expectation Interval Bounds

This module proves the two core representation and conditional-expectation results from Section 2
of Hu, Li, and Li (`arXiv:2107.02465`):

1. **Theorem 2.1**: Given an `n`-dimensional random vector `X = (X_1, …, X_n)`
   on a sublinear expectation space `(Ω, ℋ, 𝔼̂)`, the induced credal set `credalSet S X` of Borel
   probability measures on `ℝ^n` dominated by `𝔼̂[φ(X)]` (`φ ∈ C_{b,Lip}(ℝ^n)`) is weakly compact
   (`isCompact_credalSet`), nonempty (`nonempty_credalSet`), and attains
   `𝔼̂[φ(X)] = max_{P ∈ 𝒫} E_P[φ]` for every `φ ∈ C_{b,Lip}(ℝ^n)`
   (`expect_eq_max_integral_of_isBoundedLipschitz`, Eq. (4)). Moreover, when `(Ω, ℋ, 𝔼̂)` is
   complete and `max_{1 ≤ i ≤ n} 𝔼̂[|X_i|^r] < ∞` for some `r > 1`, the same attainment holds for
   every `φ ∈ C_{Lip}(ℝ^n)` (`expect_eq_max_integral_of_isLipschitz`, Eq. (5)).
2. **Proposition 2.1**: If `X_{j+1}` is independent of `(X_1, …, X_j)` and
   `𝔼̂[|X_{j+1}|^{1+α}] < ∞` for some `α > 0`, then for every `P ∈ 𝒫`,
   `-𝔼̂[-X_{j+1}] ≤ E_P[X̃_{j+1} | ℱ_j] ≤ 𝔼̂[X_{j+1}]` `P`-almost surely
   (`condExp_coordRV_mem_Icc`, Eq. (7)).

## Main declarations

* `Papers.«arxiv-2107.02465».credalSet`: credal set `𝒫` of probability measures on `(ℝ^n, ℬ(ℝ^n))`.
* `Papers.«arxiv-2107.02465».isCompact_credalSet`: weak compactness of `credalSet S X`.
* `Papers.«arxiv-2107.02465».expect_eq_max_integral_of_isBoundedLipschitz`: Hahn–Banach and
  Riesz–Markov–Kakutani attainment on `C_{b,Lip}(ℝ^n)` (Eq. (4)).
* `Papers.«arxiv-2107.02465».nonempty_credalSet`: nonemptiness of `credalSet S X`.
* `Papers.«arxiv-2107.02465».integrable_abs_coordRV_rpow_of_mem_credalSet`: `L^r` integrability and
  moment domination under `P ∈ credalSet S X`.
* `Papers.«arxiv-2107.02465».expect_eq_max_integral_of_isLipschitz`: extension of the representation
  and maximum attainment to `C_{Lip}(ℝ^n)` under `r > 1` moment finiteness (Eq. (5)).
* `Papers.«arxiv-2107.02465».condExp_coordRV_mem_Icc`: conditional expectation interval bounds
  (Eq. (7)).

## Source correspondence

* Eq. (3): `credalSet`, `credalSet_def`, `mem_credalSet_iff`.
* Theorem 2.1, Eqs. (4)–(5): `isCompact_credalSet`,
  `expect_eq_max_integral_of_isBoundedLipschitz`, `nonempty_credalSet`,
  `expect_eq_max_integral_of_isLipschitz`.
* Proposition 2.1, Eq. (7): `condExp_coordRV_mem_Icc`.
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Finset MeasureTheory Set
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2107_02465

/-! ### 1. Credal set definition and basic properties (Eq. (3)) -/

section CredalSet

/-- Credal set `𝒫` of Borel probability measures `P` on `ℝ^n` satisfying `E_P[φ] ≤ 𝔼̂[φ(X)]` for
all `φ ∈ C_{b,Lip}(ℝ^n)` (Eq. (3)). -/
@[expose] def credalSet {Ω : Type*} (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) : Set (ProbabilityMeasure (Fin n → ℝ)) :=
  {P : ProbabilityMeasure (Fin n → ℝ) |
    ∀ (φ : (Fin n → ℝ) → ℝ), IsBoundedLipschitz φ →
      ∀ hmem : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier,
        ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤ S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩}

/-- Definitional unfolding of `credalSet`. -/
theorem credalSet_def {Ω : Type*} (S : SublinearExpectationSpace Ω) {n : ℕ}
    (X : Fin n → Ω → ℝ) :
    credalSet S X =
      {P : ProbabilityMeasure (Fin n → ℝ) |
        ∀ (φ : (Fin n → ℝ) → ℝ), IsBoundedLipschitz φ →
          ∀ hmem : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier,
            ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
              S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩} := rfl

/-- Membership characterization for `credalSet`. -/
@[simp, grind =] theorem mem_credalSet_iff {Ω : Type*} {S : SublinearExpectationSpace Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {P : ProbabilityMeasure (Fin n → ℝ)} :
    P ∈ credalSet S X ↔
      ∀ (φ : (Fin n → ℝ) → ℝ), IsBoundedLipschitz φ →
        ∀ hmem : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier,
          ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
            S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩ := Iff.rfl

/-- Every `P ∈ credalSet S X` satisfies `E_P[φ] ≤ 𝔼̂[φ(X)]` for `φ ∈ C_{b,Lip}(ℝ^n)`. -/
theorem integral_le_of_mem_credalSet {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ S.carrier) {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsBoundedLipschitz φ) :
    ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
      S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hS.comp_mem hφ hX⟩ :=
  (mem_credalSet_iff.mp hP) φ hφ (hS.comp_mem hφ hX)

/-- Every `P ∈ credalSet S X` satisfies `-𝔼̂[-φ(X)] ≤ E_P[φ]` for `φ ∈ C_{b,Lip}(ℝ^n)`. -/
theorem neg_expect_neg_le_integral_of_mem_credalSet {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S) {n : ℕ}
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsBoundedLipschitz φ) :
    -S.expect ⟨fun ω ↦ -φ (fun i ↦ X i ω), hS.comp_mem hφ.neg hX⟩ ≤
      ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) := by
  have hle := integral_le_of_mem_credalSet hS hX hP hφ.neg
  rw [integral_neg] at hle
  linarith

end CredalSet

/-! ### 2. Weak compactness of `credalSet S X` (Theorem 2.1) -/

section WeakCompactness

private lemma min_one_sum_le_sum_min_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    min (1 : ℝ) (∑ i ∈ s, f i) ≤ ∑ i ∈ s, min (1 : ℝ) (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    let sumRest : ℝ := ∑ i ∈ s, f i
    have hs0 : 0 ≤ sumRest :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hstep : min (1 : ℝ) (f a + sumRest) ≤ min (1 : ℝ) (f a) + min (1 : ℝ) sumRest := by
      rcases le_or_gt 1 (f a) with ha1 | ha1
      · rw [min_eq_left ha1, min_eq_left (by linarith)]
        linarith [le_min zero_le_one hs0]
      · rcases le_or_gt 1 sumRest with hs1 | hs1
        · rw [min_eq_left hs1, min_eq_left (by linarith)]
          linarith [le_min zero_le_one ha0]
        · rw [min_eq_right ha1.le, min_eq_right hs1.le]
          exact min_le_right _ _
    exact hstep.trans
      (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma min_one_sub_le_div {t R : ℝ} (ht : 0 ≤ t) (hR : 0 < R) :
    min (1 : ℝ) (max (0 : ℝ) (t - R)) ≤ t / R := by
  rcases le_or_gt t R with htR | htR
  · rw [max_eq_left (by linarith), min_eq_right zero_le_one]
    exact div_nonneg ht hR.le
  · exact (min_le_left _ _).trans ((one_le_div hR).mpr htR.le)

private lemma abs_min_one_sub_min_one_le (a b : ℝ) :
    |min (1 : ℝ) a - min (1 : ℝ) b| ≤ |a - b| := by
  rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
    simp only [min_eq_left, min_eq_right, *] <;>
    rw [abs_le] <;> constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]

private lemma isBoundedLipschitz_tightCutoff {n : ℕ} (R : ℝ) :
    IsBoundedLipschitz (fun x : Fin n → ℝ ↦
      min (1 : ℝ) (∑ i : Fin n, max (0 : ℝ) (|x i| - R))) := by
  refine ⟨⟨1, fun x ↦ abs_le.mpr ⟨by
    refine le_trans (by norm_num) (le_min zero_le_one ?_)
    exact Finset.sum_nonneg fun i _ ↦ le_max_left _ _, min_le_left _ _⟩⟩, ?_⟩
  refine ⟨(n : ℝ), Nat.cast_nonneg n, fun x y ↦ ?_⟩
  refine (abs_min_one_sub_min_one_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin n, |max (0 : ℝ) (|x i| - R) - max (0 : ℝ) (|y i| - R)|
      ≤ ∑ i : Fin n, |(|x i| - |y i|)| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := abs_max_sub_max_le_abs (|x i| - R) (|y i| - R) 0
        rw [max_comm _ 0, max_comm _ 0, sub_sub_sub_cancel_right] at h
        exact h
    _ ≤ ∑ i : Fin n, |x i - y i| :=
        Finset.sum_le_sum fun i _ ↦ abs_abs_sub_abs_le (x i) (y i)
    _ ≤ ∑ _i : Fin n, dist x y :=
        Finset.sum_le_sum fun i _ ↦ by
          simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i
    _ = (n : ℝ) * dist x y := by simp

/-- **Theorem 2.1 (weak compactness)**: For any `n`-dimensional random vector
`X = (X_1, …, X_n)` on `(Ω, ℋ, 𝔼̂)`, the credal set `credalSet S X` is weakly compact in
`ProbabilityMeasure (Fin n → ℝ)`. -/
theorem isCompact_credalSet {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ S.carrier) :
    IsCompact (credalSet S X) := by
  have hclosed : IsClosed (credalSet S X) := by
    have heq : credalSet S X =
        ⋂ (φ : (Fin n → ℝ) → ℝ) (hφ : IsBoundedLipschitz φ)
          (hmem : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier),
          {P : ProbabilityMeasure (Fin n → ℝ) |
            ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
              S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩} := by
      ext P; simp only [mem_credalSet_iff, mem_iInter, mem_ofPred_eq]
    rw [heq]
    refine isClosed_iInter fun φ ↦ isClosed_iInter fun hφ ↦ isClosed_iInter fun hmem ↦ ?_
    let f : (Fin n → ℝ) →ᵇ ℝ := hφ.toBoundedContinuousFunction
    have hcont : Continuous (fun P : ProbabilityMeasure (Fin n → ℝ) ↦
        ∫ x, f x ∂(P : Measure (Fin n → ℝ))) :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
    have hpre : (fun P : ProbabilityMeasure (Fin n → ℝ) ↦ ∫ x, φ x ∂(P : Measure (Fin n → ℝ))) ⁻¹'
        Set.Iic (S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩) =
        {P : ProbabilityMeasure (Fin n → ℝ) |
          ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
            S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hmem⟩} := rfl
    rw [← hpre]
    refine isClosed_Iic.preimage (hcont.congr fun P ↦ ?_)
    simp only [f, IsBoundedLipschitz.toBoundedContinuousFunction_apply]
  let sumAbs : S.carrier := ∑ i : Fin n, ⟨fun ω ↦ |X i ω|, hS.abs_mem (hX i)⟩
  have hsumAbs_nn : 0 ≤ S.expect sumAbs := by
    have h0 : (0 : S.carrier) ≤ sumAbs := fun ω ↦ by
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sumAbs, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (X i ω)
    simpa only [hS.expect_zero] using hS.mono h0
  let C : ℝ := S.expect sumAbs
  let R : ℕ → ℝ := fun m ↦ ((m + 1 : ℕ) : ℝ) * (C + 1)
  let K : ℕ → Set (Fin n → ℝ) := fun m ↦
    Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (-(R m + 1)) (R m + 1)
  let u : ℕ → ℝ≥0 := fun m ↦ ⟨1 / ((m + 1 : ℕ) : ℝ), by positivity⟩
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [← NNReal.tendsto_coe]
    have hlim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    refine hlim.congr fun m ↦ ?_
    change (1 : ℝ) / ((m : ℝ) + 1) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ)
    push_cast
    rfl
  have hK : ∀ m, IsCompact (K m) := fun m ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hcomp_box : IsCompact {P : ProbabilityMeasure (Fin n → ℝ) | ∀ m, P (K m)ᶜ ≤ u m} :=
    isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le hu hK (Or.inl inferInstance)
  refine hcomp_box.of_isClosed_subset hclosed fun P hP m ↦ ?_
  have hRm_pos : 0 < R m := by positivity
  let ψ : (Fin n → ℝ) → ℝ := fun x ↦ min (1 : ℝ) (∑ i : Fin n, max (0 : ℝ) (|x i| - R m))
  have hψ_bl : IsBoundedLipschitz ψ := isBoundedLipschitz_tightCutoff (R m)
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦
    le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ le_max_left _ _)
  have hψ_one_on : ∀ x ∈ (K m)ᶜ, (1 : ℝ) ≤ ψ x := fun x hx ↦ by
    rw [mem_compl_iff, Set.mem_pi] at hx
    push Not at hx
    obtain ⟨i, _, hi⟩ := hx
    rw [Set.mem_Icc] at hi
    push Not at hi
    have hi_gt : R m + 1 < |x i| := by
      rcases le_or_gt (-(R m + 1)) (x i) with hle | hlt
      · exact lt_of_lt_of_le (hi hle) (le_abs_self (x i))
      · exact lt_of_lt_of_le (by linarith) (neg_le_abs (x i))
    have hterm : (1 : ℝ) ≤ max (0 : ℝ) (|x i| - R m) :=
      le_trans (by linarith) (le_max_right 0 (|x i| - R m))
    have hsum : (1 : ℝ) ≤ ∑ j : Fin n, max (0 : ℝ) (|x j| - R m) :=
      hterm.trans (Finset.single_le_sum (fun j _ ↦ le_max_left 0 (|x j| - R m))
        (Finset.mem_univ i))
    exact le_min le_rfl hsum
  have hψ_int : Integrable ψ (P : Measure (Fin n → ℝ)) :=
    hψ_bl.toBoundedContinuousFunction.integrable (P : Measure (Fin n → ℝ))
  have hind_le : (P (K m)ᶜ : ℝ) ≤ ∫ x, ψ x ∂(P : Measure (Fin n → ℝ)) := by
    have hmeas : MeasurableSet (K m)ᶜ := (hK m).measurableSet.compl
    calc (P (K m)ᶜ : ℝ)
        = ((P : Measure (Fin n → ℝ)) (K m)ᶜ).toReal := rfl
      _ = ∫ x, (K m)ᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂(P : Measure (Fin n → ℝ)) := by
          rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real_def]
      _ ≤ ∫ x, ψ x ∂(P : Measure (Fin n → ℝ)) := by
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) hψ_int fun x ↦ ?_
          by_cases hx : x ∈ (K m)ᶜ
          · simpa [hx] using hψ_one_on x hx
          · simpa [hx] using hψ_nonneg x
  have hexp_le : S.expect ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ_bl hX⟩ ≤
      (u m : ℝ) := by
    have hpt : ∀ ω, ψ (fun i ↦ X i ω) ≤ (1 / R m) * sumAbs.1 ω := fun ω ↦ by
      simp only [ψ]
      calc min (1 : ℝ) (∑ i : Fin n, max (0 : ℝ) (|X i ω| - R m))
          ≤ ∑ i : Fin n, min (1 : ℝ) (max (0 : ℝ) (|X i ω| - R m)) :=
            min_one_sum_le_sum_min_one Finset.univ _ fun _ _ ↦ le_max_left _ _
        _ ≤ ∑ i : Fin n, |X i ω| / R m :=
            Finset.sum_le_sum fun i _ ↦ min_one_sub_le_div (abs_nonneg (X i ω)) hRm_pos
        _ = (1 / R m) * sumAbs.1 ω := by
            simp only [sumAbs, Submodule.coe_sum, Finset.sum_apply, ← Finset.sum_div]
            ring
    have hmono :=
      (hS.mono (X := ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ_bl hX⟩)
        (Y := (1 / R m) • sumAbs) hpt).trans_eq
        (hS.smul_eq (1 / R m) (by positivity) sumAbs)
    refine hmono.trans ?_
    calc (1 / R m) * C
        ≤ (1 / R m) * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / ((m + 1 : ℕ) : ℝ) := by
          dsimp only [R]
          rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one, one_div]
      _ = (u m : ℝ) := rfl
  rw [← NNReal.coe_le_coe]
  exact hind_le.trans ((integral_le_of_mem_credalSet hS hX hP hψ_bl).trans hexp_le)

end WeakCompactness

/-! ### 3. Inf-convolution, Riesz–Markov–Kakutani attainment, and `C_{Lip}` extension -/

section Representation

private lemma exists_bound_and_uniformContinuous_of_compactSupport {n : ℕ}
    (f : C_c(Fin n → ℝ, ℝ)) :
    (∃ B : ℝ, 0 ≤ B ∧ ∀ x, |f x| ≤ B) ∧ UniformContinuous f := by
  have huc : UniformContinuous f :=
    f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  obtain ⟨M, hM⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  refine ⟨⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩, huc⟩
  exact (Real.norm_eq_abs (f x) ▸ hM x).trans (le_max_left _ _)

private def infConv {n : ℕ} (f : (Fin n → ℝ) → ℝ) (k : ℕ) (x : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun y : Fin n → ℝ ↦ f y + (k : ℝ) * dist x y)

private lemma infConv_bddBelow {n : ℕ} {f : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (k : ℕ) (x : Fin n → ℝ) :
    BddBelow (Set.range fun y : Fin n → ℝ ↦ f y + (k : ℝ) * dist x y) := by
  refine ⟨-B, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hy : -B ≤ f y := (abs_le.mp (hB y)).1
  have hk : 0 ≤ (k : ℝ) * dist x y := mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y))
  linarith

private lemma isBoundedLipschitz_infConv {n : ℕ} {f : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (k : ℕ) :
    IsBoundedLipschitz (infConv f k) := by
  refine ⟨⟨B, fun x ↦ abs_le.mpr ⟨?_, ?_⟩⟩, ⟨(k : ℝ), Nat.cast_nonneg k, fun x₁ x₂ ↦ ?_⟩⟩
  · exact le_csInf (Set.range_nonempty _) (by
      rintro _ ⟨y, rfl⟩
      have h1 : -B ≤ f y := (abs_le.mp (hB y)).1
      have h2 : 0 ≤ (k : ℝ) * dist x y :=
        mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y))
      linarith)
  · exact (csInf_le (infConv_bddBelow hB k x) ⟨x, by simp⟩).trans (abs_le.mp (hB x)).2
  · rw [abs_le]
    have h12 : infConv f k x₁ ≤ infConv f k x₂ + (k : ℝ) * dist x₁ x₂ := by
      have hle : infConv f k x₁ - (k : ℝ) * dist x₁ x₂ ≤ infConv f k x₂ := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨y, rfl⟩
        have htri : dist x₁ y ≤ dist x₁ x₂ + dist x₂ y := dist_triangle x₁ x₂ y
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hstep : infConv f k x₁ ≤ f y + (k : ℝ) * dist x₁ y :=
          csInf_le (infConv_bddBelow hB k x₁) ⟨y, rfl⟩
        nlinarith
      linarith
    have h21 : infConv f k x₂ ≤ infConv f k x₁ + (k : ℝ) * dist x₁ x₂ := by
      have hle : infConv f k x₂ - (k : ℝ) * dist x₁ x₂ ≤ infConv f k x₁ := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨y, rfl⟩
        have htri : dist x₂ y ≤ dist x₁ x₂ + dist x₁ y := by
          simpa [dist_comm] using dist_triangle x₂ x₁ y
        have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hstep : infConv f k x₂ ≤ f y + (k : ℝ) * dist x₂ y :=
          csInf_le (infConv_bddBelow hB k x₂) ⟨y, rfl⟩
        nlinarith
      linarith
    exact ⟨by linarith, by linarith⟩

private lemma infConv_uniform_bound {n : ℕ} {f : (Fin n → ℝ) → ℝ} {B : ℝ}
    (hB : ∀ y, |f y| ≤ B) (huc : UniformContinuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∀ x : Fin n → ℝ, |f x - infConv f k x| ≤ ε := by
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge ((2 * max B 0 + 1) / δ)
  refine ⟨K, fun k hk x ↦ ?_⟩
  have hle : infConv f k x ≤ f x := csInf_le (infConv_bddBelow hB k x) ⟨x, by simp⟩
  have hge : f x - ε ≤ infConv f k x := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    rcases lt_or_ge (dist x y) δ with hxy | hxy
    · have hfd : |f x - f y| < ε := hδ_unif (by simpa [dist_comm] using hxy)
      have hk0 : 0 ≤ (k : ℝ) * dist x y :=
        mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y))
      linarith [(abs_lt.mp hfd).2]
    · have hkK : (2 * max B 0 + 1) / δ ≤ (k : ℝ) := hK.trans (Nat.cast_le.mpr hk)
      have hk_mul : 2 * max B 0 + 1 ≤ (k : ℝ) * dist x y := by
        calc 2 * max B 0 + 1 = ((2 * max B 0 + 1) / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
          _ ≤ (k : ℝ) * dist x y :=
              mul_le_mul hkK hxy hδ.le (Nat.cast_nonneg k)
      have hfx : f x ≤ max B 0 := (abs_le.mp (hB x)).2.trans (le_max_left _ _)
      have hfy : -max B 0 ≤ f y := by linarith [(abs_le.mp (hB y)).1, le_max_left B 0]
      linarith
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma infConv_eq_self_of_lipschitz {n : ℕ} {φ : (Fin n → ℝ) → ℝ} {L : ℝ}
    (hφ : IsLipschitzWith L φ) {k : ℕ} (hk : L ≤ (k : ℝ)) (x : Fin n → ℝ) :
    infConv φ k x = φ x := by
  have hbdd : BddBelow (Set.range fun y : Fin n → ℝ ↦ φ y + (k : ℝ) * dist x y) := by
    refine ⟨φ x, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hxy := (abs_le.mp (hφ.2 x y)).2
    have hmul : L * dist x y ≤ (k : ℝ) * dist x y :=
      mul_le_mul_of_nonneg_right hk (dist_nonneg (x := x) (y := y))
    linarith
  refine le_antisymm (csInf_le hbdd ⟨x, by simp⟩) (le_csInf (Set.range_nonempty _) ?_)
  rintro _ ⟨y, rfl⟩
  have hxy := (abs_le.mp (hφ.2 x y)).2
  have hmul : L * dist x y ≤ (k : ℝ) * dist x y :=
    mul_le_mul_of_nonneg_right hk (dist_nonneg (x := x) (y := y))
  linarith

private lemma infConv_mono {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hfg : ∀ y, f y ≤ g y)
    {B : ℝ} (hB : ∀ y, |f y| ≤ B) (k : ℕ) (x : Fin n → ℝ) :
    infConv f k x ≤ infConv g k x := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  have h1 : infConv f k x ≤ f y + (k : ℝ) * dist x y :=
    csInf_le (infConv_bddBelow hB k x) ⟨y, rfl⟩
  have h2 : f y + (k : ℝ) * dist x y ≤ g y + (k : ℝ) * dist x y :=
    add_le_add_left (hfg y) ((k : ℝ) * dist x y)
  exact h1.trans h2

private lemma infConv_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) (k : ℕ)
    (x : Fin n → ℝ) : 0 ≤ infConv f k x := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨y, rfl⟩
  exact add_nonneg (hf y) (mul_nonneg (Nat.cast_nonneg k) (dist_nonneg (x := x) (y := y)))

private def radialCutoff {n : ℕ} (R : ℝ) (x : Fin n → ℝ) : ℝ :=
  max (0 : ℝ) (min (1 : ℝ) (R + 1 - dist x 0))

private lemma isBoundedLipschitz_radialCutoff {n : ℕ} (R : ℝ) :
    IsBoundedLipschitz (radialCutoff (n := n) R) := by
  refine ⟨⟨1, fun x ↦ abs_le.mpr ⟨by
    exact le_trans (by norm_num) (le_max_left (0 : ℝ) (min 1 (R + 1 - dist x 0))),
    max_le zero_le_one (min_le_left _ _)⟩⟩, ⟨1, zero_le_one, fun x y ↦ ?_⟩⟩
  rw [one_mul, radialCutoff, radialCutoff]
  have h1 : |max (0 : ℝ) (min 1 (R + 1 - dist x 0)) - max (0 : ℝ) (min 1 (R + 1 - dist y 0))| ≤
      |min (1 : ℝ) (R + 1 - dist x 0) - min (1 : ℝ) (R + 1 - dist y 0)| := by
    simpa only [max_comm (0 : ℝ)] using
      abs_max_sub_max_le_abs (min (1 : ℝ) (R + 1 - dist x 0))
        (min (1 : ℝ) (R + 1 - dist y 0)) 0
  refine h1.trans ((abs_min_one_sub_min_one_le _ _).trans ?_)
  rw [show (R + 1 - dist x 0) - (R + 1 - dist y 0) = dist y 0 - dist x 0 by ring]
  simpa [dist_comm] using abs_dist_sub_le y x 0

private def radialCutoffCc {n : ℕ} (R : ℝ) : C_c(Fin n → ℝ, ℝ) where
  toFun := radialCutoff R
  continuous_toFun := (isBoundedLipschitz_radialCutoff (n := n) R).continuous
  hasCompactSupport' := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : Fin n → ℝ) (max (R + 1) 0)) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    rw [Metric.mem_closedBall]
    by_contra! hgt
    have h1 : R + 1 < dist x 0 := lt_of_le_of_lt (le_max_left _ _) hgt
    have h0 : radialCutoff (n := n) R x = 0 := by
      simp only [radialCutoff, min_eq_right (by linarith : R + 1 - dist x 0 ≤ 1),
        max_eq_left (by linarith : R + 1 - dist x 0 ≤ 0)]
    exact hx h0

private lemma radialCutoffCc_eq_one_on {n : ℕ} (R : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) R) :
    radialCutoffCc (n := n) R x = 1 := by
  rw [Metric.mem_closedBall] at hx
  change radialCutoff (n := n) R x = 1
  simp only [radialCutoff, min_eq_left (by linarith : 1 ≤ R + 1 - dist x 0),
    max_eq_right zero_le_one]

private lemma radialCutoffCc_bounds {n : ℕ} (R : ℝ) (x : Fin n → ℝ) :
    0 ≤ radialCutoffCc (n := n) R x ∧ radialCutoffCc (n := n) R x ≤ 1 := by
  change 0 ≤ radialCutoff (n := n) R x ∧ radialCutoff (n := n) R x ≤ 1
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma one_sub_radialCutoff_le_div {n : ℕ} {R : ℝ} (hR : 0 < R) (x : Fin n → ℝ) :
    1 - radialCutoff (n := n) R x ≤ (∑ i : Fin n, |x i|) / R := by
  rcases le_or_gt (dist x 0) R with hx | hx
  · have h1 : radialCutoff (n := n) R x = 1 :=
      radialCutoffCc_eq_one_on R (Metric.mem_closedBall.mpr hx)
    rw [h1, sub_self]
    exact div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)) hR.le
  · have h0 : 0 ≤ radialCutoff (n := n) R x := (radialCutoffCc_bounds R x).1
    have hdist : dist x 0 ≤ ∑ i : Fin n, |x i| := by
      rw [dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))]
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    calc 1 - radialCutoff (n := n) R x ≤ 1 := by linarith
      _ ≤ dist x 0 / R := (one_le_div hR).mpr hx.le
      _ ≤ (∑ i : Fin n, |x i|) / R := div_le_div_of_nonneg_right hdist hR.le

private lemma tendsto_dom_functional_of_uniform {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    (ℓ : S.carrier →ₚ[ℝ] ℝ) (hℓ_unit : ℓ hS.unitRV = 1)
    (hℓ_le : ∀ Y : S.carrier, ℓ Y ≤ S.expect Y) :
    ∃ Λ : C_c(Fin n → ℝ, ℝ) →ₚ[ℝ] ℝ,
      (∀ (f : C_c(Fin n → ℝ, ℝ)) (u : ℕ → (Fin n → ℝ) → ℝ)
        (hu_bl : ∀ k, IsBoundedLipschitz (u k))
        (_hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |f x - u k x| ≤ ε),
        Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
          atTop (𝓝 (Λ f))) ∧
      (∀ (f : C_c(Fin n → ℝ, ℝ)) (g : (Fin n → ℝ) → ℝ) (hg : IsBoundedLipschitz g),
        (∀ x, f x ≤ g x) →
        Λ f ≤ ℓ ⟨fun ω ↦ g (fun i ↦ X i ω), hS.comp_mem hg hX⟩) ∧
      (∀ (f : C_c(Fin n → ℝ, ℝ)) (g : (Fin n → ℝ) → ℝ) (hg : IsBoundedLipschitz g),
        (∀ x, g x ≤ f x) →
        ℓ ⟨fun ω ↦ g (fun i ↦ X i ω), hS.comp_mem hg hX⟩ ≤ Λ f) := by
  have hℓ_abs : ∀ Y : S.carrier, |ℓ Y| ≤ S.expect ⟨fun ω ↦ |Y.1 ω|, hS.abs_mem Y.2⟩ := fun Y ↦ by
    let absY : S.carrier := ⟨fun ω ↦ |Y.1 ω|, hS.abs_mem Y.2⟩
    have h1 : ℓ Y ≤ S.expect absY := (ℓ.mono fun ω ↦ le_abs_self (Y.1 ω)).trans (hℓ_le absY)
    have h2 : -ℓ Y ≤ S.expect absY := by
      rw [← map_neg ℓ]
      exact (ℓ.mono fun ω ↦ neg_le_abs (Y.1 ω)).trans (hℓ_le absY)
    exact abs_le.mpr ⟨by linarith, h1⟩
  have hℓ_const : ∀ c : ℝ, ℓ (c • hS.unitRV) = c := fun c ↦ by
    rw [map_smul, hℓ_unit, smul_eq_mul, mul_one]
  have h_cauchy : ∀ (f : C_c(Fin n → ℝ, ℝ)) (u : ℕ → (Fin n → ℝ) → ℝ)
      (hu_bl : ∀ k, IsBoundedLipschitz (u k))
      (hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |f x - u k x| ≤ ε),
      ∃ L : ℝ, Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
        atTop (𝓝 L) := by
    intro f u hu_bl hu_lim
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
    obtain ⟨K, hK⟩ := hu_lim (ε / 3) (by positivity)
    refine ⟨K, fun m hm k hk ↦ ?_⟩
    let Um : S.carrier := ⟨fun ω ↦ u m (fun i ↦ X i ω), hS.comp_mem (hu_bl m) hX⟩
    let Uk : S.carrier := ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩
    rw [Real.dist_eq, ← map_sub ℓ]
    refine (hℓ_abs (Um - Uk)).trans_lt ?_
    let epsTerm : S.carrier := (2 * (ε / 3)) • hS.unitRV
    have hpt : ∀ ω, |(Um - Uk).1 ω| ≤ epsTerm.1 ω := fun ω ↦ by
      change |u m (fun i ↦ X i ω) - u k (fun i ↦ X i ω)| ≤ 2 * (ε / 3) * 1
      have hm' := hK m hm (fun i ↦ X i ω)
      have hk' := hK k hk (fun i ↦ X i ω)
      rw [abs_le] at hm' hk' ⊢
      constructor <;> linarith
    refine (hS.mono hpt).trans_lt ?_
    have hsm : epsTerm = ⟨fun _ ↦ 2 * (ε / 3), hS.const_mem (2 * (ε / 3))⟩ := by
      ext ω; simp [epsTerm]
    rw [hsm, hS.expect_const]
    linarith
  have h_same_lim : ∀ (f : C_c(Fin n → ℝ, ℝ)) (u v : ℕ → (Fin n → ℝ) → ℝ)
      (hu_bl : ∀ k, IsBoundedLipschitz (u k)) (hv_bl : ∀ k, IsBoundedLipschitz (v k))
      (hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |f x - u k x| ≤ ε)
      (hv_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |f x - v k x| ≤ ε)
      {Lu Lv : ℝ}
      (hLu : Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
        atTop (𝓝 Lu))
      (hLv : Tendsto (fun k ↦ ℓ ⟨fun ω ↦ v k (fun i ↦ X i ω), hS.comp_mem (hv_bl k) hX⟩)
        atTop (𝓝 Lv)), Lu = Lv := by
    intro f u v hu_bl hv_bl hu_lim hv_lim Lu Lv hLu hLv
    refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨K₁, hK₁⟩ := hu_lim (ε / 4) (by positivity)
    obtain ⟨K₂, hK₂⟩ := hv_lim (ε / 4) (by positivity)
    obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hLu (ε / 4) (by positivity)
    obtain ⟨K₄, hK₄⟩ := Metric.tendsto_atTop.mp hLv (ε / 4) (by positivity)
    let k := max (max K₁ K₂) (max K₃ K₄)
    have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans (le_max_left _ _)
    have hk₂ : K₂ ≤ k := (le_max_right K₁ K₂).trans (le_max_left _ _)
    have hk₃ : K₃ ≤ k := (le_max_left K₃ K₄).trans (le_max_right _ _)
    have hk₄ : K₄ ≤ k := (le_max_right K₃ K₄).trans (le_max_right _ _)
    let Uk : S.carrier := ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩
    let Vk : S.carrier := ⟨fun ω ↦ v k (fun i ↦ X i ω), hS.comp_mem (hv_bl k) hX⟩
    have huv : dist (ℓ Uk) (ℓ Vk) ≤ ε / 2 := by
      rw [Real.dist_eq, ← map_sub ℓ]
      refine (hℓ_abs (Uk - Vk)).trans ?_
      have hpt : ∀ ω, |(Uk - Vk).1 ω| ≤ ((ε / 2) • hS.unitRV).1 ω := fun ω ↦ by
        simp only [Uk, Vk, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul_of_tower,
          Pi.smul_apply, smul_eq_mul, hS.unitRV_apply, mul_one]
        have hm' := hK₁ k hk₁ (fun i ↦ X i ω)
        have hk' := hK₂ k hk₂ (fun i ↦ X i ω)
        rw [abs_le] at hm' hk' ⊢
        constructor <;> linarith
      refine (hS.mono hpt).trans_eq ?_
      have hsm : ((ε / 2) • hS.unitRV : S.carrier) =
          ⟨fun _ ↦ ε / 2, hS.const_mem (ε / 2)⟩ := by ext ω; simp
      rw [hsm, hS.expect_const]
    have h3 := abs_lt.mp (Real.dist_eq (ℓ Uk) Lu ▸ hK₃ k hk₃)
    have h4 := abs_lt.mp (Real.dist_eq (ℓ Vk) Lv ▸ hK₄ k hk₄)
    rw [Real.dist_eq] at huv ⊢
    rw [abs_le] at huv ⊢
    constructor <;> linarith
  have h_exists : ∀ f : C_c(Fin n → ℝ, ℝ),
      ∃ L : ℝ, Tendsto (fun k ↦ ℓ ⟨fun ω ↦ infConv f k (fun i ↦ X i ω),
        hS.comp_mem (isBoundedLipschitz_infConv
          (exists_bound_and_uniformContinuous_of_compactSupport f).1.choose_spec.2 k) hX⟩)
        atTop (𝓝 L) := by
    intro f
    obtain ⟨⟨B, _, hB⟩, huc⟩ := exists_bound_and_uniformContinuous_of_compactSupport f
    exact h_cauchy f (infConv f) (fun k ↦ isBoundedLipschitz_infConv hB k)
      (fun ε hε ↦ infConv_uniform_bound hB huc hε)
  choose val hval using h_exists
  have hval_any : ∀ (f : C_c(Fin n → ℝ, ℝ)) (u : ℕ → (Fin n → ℝ) → ℝ)
      (hu_bl : ∀ k, IsBoundedLipschitz (u k))
      (hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |f x - u k x| ≤ ε),
      Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
        atTop (𝓝 (val f)) := by
    intro f u hu_bl hu_lim
    obtain ⟨Lu, hLu⟩ := h_cauchy f u hu_bl hu_lim
    obtain ⟨⟨B, _, hB⟩, huc⟩ := exists_bound_and_uniformContinuous_of_compactSupport f
    have heq := h_same_lim f u (infConv f) hu_bl
      (fun k ↦ isBoundedLipschitz_infConv hB k) hu_lim
      (fun ε hε ↦ infConv_uniform_bound hB huc hε) hLu
      ((hval f).congr fun _ ↦ rfl)
    rwa [← heq]
  have hadd : ∀ f g : C_c(Fin n → ℝ, ℝ), val (f + g) = val f + val g := by
    intro f g
    obtain ⟨⟨Bf, _, hBf⟩, hucf⟩ := exists_bound_and_uniformContinuous_of_compactSupport f
    obtain ⟨⟨Bg, _, hBg⟩, hucg⟩ := exists_bound_and_uniformContinuous_of_compactSupport g
    let u : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦ infConv f k x + infConv g k x
    have hu_bl : ∀ k, IsBoundedLipschitz (u k) := fun k ↦
      (isBoundedLipschitz_infConv hBf k).add (isBoundedLipschitz_infConv hBg k)
    have hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |(f + g) x - u k x| ≤ ε := by
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := infConv_uniform_bound hBf hucf (ε := ε / 2) (by positivity)
      obtain ⟨K₂, hK₂⟩ := infConv_uniform_bound hBg hucg (ε := ε / 2) (by positivity)
      refine ⟨max K₁ K₂, fun k hk x ↦ ?_⟩
      dsimp only [u]
      rw [CompactlySupportedContinuousMap.add_apply]
      have h1 := abs_le.mp (hK₁ k ((le_max_left _ _).trans hk) x)
      have h2 := abs_le.mp (hK₂ k ((le_max_right _ _).trans hk) x)
      rw [abs_le]
      constructor <;> linarith
    have hlim_sum : Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
        atTop (𝓝 (val f + val g)) := by
      have hterm : (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩) =
          fun k ↦
            ℓ ⟨fun ω ↦ infConv f k (fun i ↦ X i ω),
              hS.comp_mem (isBoundedLipschitz_infConv hBf k) hX⟩ +
            ℓ ⟨fun ω ↦ infConv g k (fun i ↦ X i ω),
              hS.comp_mem (isBoundedLipschitz_infConv hBg k) hX⟩ := by
        ext k; rw [← map_add ℓ]; rfl
      rw [hterm]
      exact (hval f).add (hval g)
    exact tendsto_nhds_unique (hval_any (f + g) u hu_bl hu_lim) hlim_sum
  have hsmul : ∀ (c : ℝ) (f : C_c(Fin n → ℝ, ℝ)), val (c • f) = c * val f := by
    intro c f
    obtain ⟨⟨Bf, _, hBf⟩, hucf⟩ := exists_bound_and_uniformContinuous_of_compactSupport f
    let u : ℕ → (Fin n → ℝ) → ℝ := fun k x ↦ c * infConv f k x
    have hu_bl : ∀ k, IsBoundedLipschitz (u k) := fun k ↦
      (isBoundedLipschitz_infConv hBf k).const_mul c
    have hu_lim : ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ x, |(c • f) x - u k x| ≤ ε := by
      intro ε hε
      obtain ⟨K, hK⟩ := infConv_uniform_bound hBf hucf (ε := ε / (|c| + 1)) (by positivity)
      refine ⟨K, fun k hk x ↦ ?_⟩
      dsimp only [u]
      rw [CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul]
      calc |c| * |f x - infConv f k x|
          ≤ (|c| + 1) * (ε / (|c| + 1)) :=
            mul_le_mul (by linarith) (hK k hk x) (abs_nonneg _) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hlim_smul : Tendsto (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩)
        atTop (𝓝 (c * val f)) := by
      have hterm : (fun k ↦ ℓ ⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩) =
          fun k ↦ c * ℓ ⟨fun ω ↦ infConv f k (fun i ↦ X i ω),
            hS.comp_mem (isBoundedLipschitz_infConv hBf k) hX⟩ := by
        ext k
        have h : (⟨fun ω ↦ u k (fun i ↦ X i ω), hS.comp_mem (hu_bl k) hX⟩ : S.carrier) =
            c • ⟨fun ω ↦ infConv f k (fun i ↦ X i ω),
              hS.comp_mem (isBoundedLipschitz_infConv hBf k) hX⟩ := by
          ext ω; simp [u]
        rw [h, map_smul ℓ, smul_eq_mul]
      rw [hterm]
      exact (hval f).const_mul c
    exact tendsto_nhds_unique (hval_any (c • f) u hu_bl hu_lim) hlim_smul
  have hmono : ∀ f g : C_c(Fin n → ℝ, ℝ), f ≤ g → val f ≤ val g := by
    intro f g hfg
    suffices h0 : ∀ h : C_c(Fin n → ℝ, ℝ), 0 ≤ h → 0 ≤ val h by
      have hsub : 0 ≤ val (g - f) := h0 (g - f) (sub_nonneg.mpr hfg)
      rw [sub_eq_add_neg, hadd g (-f), show -f = (-1 : ℝ) • f by ext x; simp, hsmul (-1) f]
        at hsub
      linarith
    intro h hh
    refine ge_of_tendsto (hval h) (Eventually.of_forall fun k ↦ ?_)
    exact ℓ.map_nonneg fun ω ↦ infConv_nonneg hh k (fun i ↦ X i ω)
  have hval0 : val 0 = 0 := by simpa using hsmul 0 0
  let Λ : C_c(Fin n → ℝ, ℝ) →ₚ[ℝ] ℝ :=
    PositiveLinearMap.mk₀
      { toFun := val
        map_add' := hadd
        map_smul' := fun c f ↦ by simp [hsmul c f] }
      fun f hf ↦ hval0 ▸ hmono 0 f hf
  refine ⟨Λ, hval_any, (fun f g hg hfg ↦ ?_), (fun f g hg hgf ↦ ?_)⟩
  · obtain ⟨⟨Bf, _, hBf⟩, _⟩ := exists_bound_and_uniformContinuous_of_compactSupport f
    refine le_of_tendsto (hval f) (Eventually.of_forall fun k ↦ ℓ.mono fun ω ↦ ?_)
    exact (csInf_le (infConv_bddBelow hBf k _) ⟨fun i ↦ X i ω, by simp⟩).trans (hfg _)
  · obtain ⟨⟨Bg, hBg⟩, ⟨L, hL0, hL⟩⟩ := hg
    obtain ⟨K, hK⟩ := exists_nat_ge L
    refine ge_of_tendsto (hval f) (eventually_atTop.mpr ⟨K, fun k hk ↦ ℓ.mono fun ω ↦ ?_⟩)
    have heq := infConv_eq_self_of_lipschitz (φ := g) ⟨hL0, hL⟩
      (hK.trans (Nat.cast_le.mpr hk)) (fun i ↦ X i ω)
    dsimp only
    rw [← heq]
    exact infConv_mono hgf (fun y ↦ hBg y) k (fun i ↦ X i ω)

private lemma hasDerivAt_abs_rpow_of_one_lt {r : ℝ} (hr : 1 < r) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ r) (r * |t| ^ (r - 1) * Real.sign t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hsign : Real.sign t = -1 := Real.sign_of_neg ht
    have habs : |t| = -t := abs_of_neg ht
    rw [hsign, habs]
    have hid : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := (hasDerivAt_id' t).neg
    have hd : HasDerivAt (fun u : ℝ ↦ (-u) ^ r) ((r * (-t) ^ (r - 1)) * (-1 : ℝ)) t :=
      (Real.hasDerivAt_rpow_const (Or.inl (by linarith : -t ≠ 0))).comp t hid
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht] with u hu
    rw [abs_of_neg hu]
  · have hr0 : r ≠ 0 := by linarith
    have hr1 : r - 1 ≠ 0 := by linarith
    simp only [abs_zero, Real.zero_rpow hr1, Real.sign_zero, mul_zero]
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hsub : 0 < r - 1 := by linarith
    have htend : Tendsto (fun h : ℝ ↦ |h| ^ (r - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hsub.ne'] using
        ((continuous_abs.rpow_const fun _ ↦ Or.inr hsub.le).tendsto 0).mono_left
          nhdsWithin_le_nhds
    have hle : ∀ h : ℝ, |h⁻¹ • (|0 + h| ^ r - |0| ^ r)| ≤ |h| ^ (r - 1) := fun h ↦ by
      rcases eq_or_ne h 0 with rfl | hh
      · simp [Real.zero_rpow hsub.ne']
      · rw [zero_add, abs_zero, Real.zero_rpow hr0, sub_zero, smul_eq_mul, abs_mul, abs_inv,
          abs_of_nonneg (Real.rpow_nonneg (abs_nonneg h) r)]
        have hpos : 0 < |h| := abs_pos.mpr hh
        exact le_of_eq (by
          rw [← Real.rpow_neg_one |h|, mul_comm, ← Real.rpow_add hpos, ← sub_eq_add_neg])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using htend.neg) htend
      (Eventually.of_forall fun h ↦ (abs_le.mp (hle h)).1)
      (Eventually.of_forall fun h ↦ (abs_le.mp (hle h)).2)
  · have hsign : Real.sign t = 1 := Real.sign_of_pos ht
    have habs : |t| = t := abs_of_pos ht
    rw [hsign, habs, mul_one]
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht.ne')
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds ht] with u hu
    rw [abs_of_pos hu]

private lemma isBoundedLipschitz_min_abs_rpow {n : ℕ} (i : Fin n) {r : ℝ} (hr : 1 ≤ r)
    (N : ℕ) :
    IsBoundedLipschitz (fun x : Fin n → ℝ ↦ min (|x i| ^ r) (N : ℝ)) := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  let M : ℝ := (N : ℝ) ^ (1 / r)
  have hM_nn : 0 ≤ M := Real.rpow_nonneg (Nat.cast_nonneg N) (1 / r)
  have hMr : M ^ r = (N : ℝ) := by
    rw [← Real.rpow_mul (Nat.cast_nonneg N), one_div_mul_cancel hr_pos.ne', Real.rpow_one]
  have hid : ∀ t : ℝ, min (|t| ^ r) (N : ℝ) = |clampR M t| ^ r := fun t ↦ by
    rcases le_or_gt |t| M with ht | ht
    · rw [clampR_eq_self ht]
      have hle : |t| ^ r ≤ (N : ℝ) := hMr ▸ Real.rpow_le_rpow (abs_nonneg t) ht hr_pos.le
      exact min_eq_left hle
    · have hgt : (N : ℝ) ≤ |t| ^ r := hMr ▸ Real.rpow_le_rpow hM_nn ht.le hr_pos.le
      have habs_clamp : |clampR M t| = M := by
        rw [clampR_apply]
        rcases le_total t 0 with ht0 | ht0
        · have ht_neg : t < -M := by linarith [abs_of_nonpos ht0]
          rw [min_eq_right (by linarith), max_eq_left ht_neg.le, abs_neg, abs_of_nonneg hM_nn]
        · have ht_pos : M < t := by linarith [abs_of_nonneg ht0]
          rw [min_eq_left ht_pos.le, max_eq_right (by linarith), abs_of_nonneg hM_nn]
      rw [min_eq_right hgt, habs_clamp, hMr]
  refine ⟨⟨(N : ℝ), fun x ↦ abs_le.mpr ⟨by
    exact le_trans (by norm_num)
      (le_min (Real.rpow_nonneg (abs_nonneg _) r) (Nat.cast_nonneg N)),
    min_le_right _ _⟩⟩, ?_⟩
  rcases eq_or_lt_of_le hr with rfl | hr_gt
  · refine ⟨1, zero_le_one, fun x y ↦ ?_⟩
    have hid1 : ∀ t : ℝ, min |t| (N : ℝ) = |clampR (N : ℝ) t| := fun t ↦ by
      simpa [M] using hid t
    dsimp only
    rw [one_mul, Real.rpow_one, Real.rpow_one, hid1 (x i), hid1 (y i)]
    calc |(|clampR (N : ℝ) (x i)| - |clampR (N : ℝ) (y i)|)|
        ≤ |clampR (N : ℝ) (x i) - clampR (N : ℝ) (y i)| := abs_abs_sub_abs_le _ _
      _ ≤ |x i - y i| := abs_clampR_sub_clampR_le (N : ℝ) (x i) (y i)
      _ ≤ dist x y := by
          simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i
  · let L : ℝ := r * M ^ (r - 1)
    have hL_nn : 0 ≤ L := mul_nonneg hr_pos.le (Real.rpow_nonneg hM_nn (r - 1))
    let Lnn : ℝ≥0 := ⟨L, hL_nn⟩
    have hderiv_le : ∀ t ∈ Set.Icc (-M) M,
        ‖r * |t| ^ (r - 1) * Real.sign t‖₊ ≤ Lnn := fun t ht ↦ by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_pos hr_pos, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) (r - 1))]
      have habs_t : |t| ≤ M := abs_le.mpr ht
      have hsign : |Real.sign t| ≤ 1 := by
        rcases Real.sign_apply_eq t with h | h | h <;> rw [h] <;> norm_num
      have hpos_coef : 0 ≤ r * |t| ^ (r - 1) :=
        mul_nonneg hr_pos.le (Real.rpow_nonneg (abs_nonneg t) _)
      calc r * |t| ^ (r - 1) * |Real.sign t|
          ≤ r * |t| ^ (r - 1) * 1 := mul_le_mul_of_nonneg_left hsign hpos_coef
        _ = r * |t| ^ (r - 1) := mul_one _
        _ ≤ r * M ^ (r - 1) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg t) habs_t (by linarith))
              hr_pos.le
    have hlipOn : LipschitzOnWith Lnn (fun t : ℝ ↦ |t| ^ r) (Set.Icc (-M) M) :=
      (convex_Icc (-M) M).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun t _ ↦ (hasDerivAt_abs_rpow_of_one_lt hr_gt t).hasDerivWithinAt) hderiv_le
    refine ⟨L, hL_nn, fun x y ↦ ?_⟩
    dsimp only
    rw [hid (x i), hid (y i)]
    have hxM : clampR M (x i) ∈ Set.Icc (-M) M := abs_le.mp (abs_clampR_le hM_nn (x i))
    have hyM : clampR M (y i) ∈ Set.Icc (-M) M := abs_le.mp (abs_clampR_le hM_nn (y i))
    have h1 : dist (|clampR M (x i)| ^ r) (|clampR M (y i)| ^ r) ≤
        L * dist (clampR M (x i)) (clampR M (y i)) :=
      hlipOn.dist_le_mul (clampR M (x i)) hxM (clampR M (y i)) hyM
    rw [Real.dist_eq, Real.dist_eq] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL_nn)
    exact (abs_clampR_sub_clampR_le M (x i) (y i)).trans
      (by simpa [Real.norm_eq_abs, dist_eq_norm] using norm_le_pi_norm (x - y) i)

/-- **Theorem 2.1 (representation on `C_{b,Lip}(ℝ^n)`, Eq. (4))**:
For any `n`-dimensional random vector `X = (X_1, …, X_n)` on `(Ω, ℋ, 𝔼̂)` and any
`φ₀ ∈ C_{b,Lip}(ℝ^n)`, there exists `P ∈ credalSet S X` such that
`𝔼̂[φ₀(X)] = ∫ x, φ₀ x ∂P`. -/
theorem expect_eq_max_integral_of_isBoundedLipschitz {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {φ₀ : (Fin n → ℝ) → ℝ} (hφ₀ : IsBoundedLipschitz φ₀) :
    ∃ P ∈ credalSet S X,
      S.expect ⟨fun ω ↦ φ₀ (fun i ↦ X i ω), hS.comp_mem hφ₀ hX⟩ =
        ∫ x, φ₀ x ∂(P : Measure (Fin n → ℝ)) := by
  let Y₀ : S.carrier := ⟨fun ω ↦ φ₀ (fun i ↦ X i ω), hS.comp_mem hφ₀ hX⟩
  obtain ⟨ℓ, hℓ_mem, hℓ_eq⟩ :=
    hS.isSublinearExpectation.exists_mem_dominatingExpectations_apply_eq Y₀
  rw [ProbabilityTheory.mem_dominatingExpectations_iff] at hℓ_mem
  obtain ⟨hℓ_unit, hℓ_le⟩ := hℓ_mem
  obtain ⟨Λ, _, hΛ_le, hΛ_ge⟩ := tendsto_dom_functional_of_uniform hS hX ℓ hℓ_unit hℓ_le
  let μ : Measure (Fin n → ℝ) := RealRMK.rieszMeasure Λ
  let sumAbs : S.carrier := ∑ i : Fin n, ⟨fun ω ↦ |X i ω|, hS.abs_mem (hX i)⟩
  have hsumAbs_nn : 0 ≤ S.expect sumAbs := by
    have h0 : (0 : S.carrier) ≤ sumAbs := fun ω ↦ by
      simp only [ZeroMemClass.coe_zero, Pi.zero_apply, sumAbs, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ ↦ abs_nonneg (X i ω)
    simpa only [hS.expect_zero] using hS.mono h0
  let C : ℝ := S.expect sumAbs
  have h_one_sub_eta : ∀ {R : ℝ}, 0 < R →
      ℓ ⟨fun ω ↦ 1 - radialCutoff (n := n) R (fun i ↦ X i ω),
        hS.comp_mem ((isBoundedLipschitz_const 1).sub (isBoundedLipschitz_radialCutoff R)) hX⟩ ≤
        C / R := by
    intro R hR
    refine (hℓ_le _).trans ?_
    have hpt : ∀ ω, 1 - radialCutoff (n := n) R (fun i ↦ X i ω) ≤ (1 / R) * sumAbs.1 ω :=
      fun ω ↦ by
        have h := one_sub_radialCutoff_le_div hR (fun i ↦ X i ω)
        simp only [sumAbs, Submodule.coe_sum, Finset.sum_apply]
        linarith [show (∑ i : Fin n, |X i ω|) / R = (1 / R) * ∑ i : Fin n, |X i ω| by ring]
    exact (hS.mono (Y := (1 / R) • sumAbs) hpt).trans_eq
      ((hS.smul_eq (1 / R) (by positivity) sumAbs).trans (by ring))
  have h_eta_ge : ∀ {R : ℝ}, 0 < R →
      1 - C / R ≤
        ℓ ⟨fun ω ↦ radialCutoff (n := n) R (fun i ↦ X i ω),
          hS.comp_mem (isBoundedLipschitz_radialCutoff R) hX⟩ := by
    intro R hR
    have h_one_sub_bl : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ 1 - radialCutoff R x) :=
      (isBoundedLipschitz_const 1).sub (isBoundedLipschitz_radialCutoff R)
    have hdecomp : hS.unitRV =
        ⟨fun ω ↦ radialCutoff (n := n) R (fun i ↦ X i ω),
          hS.comp_mem (isBoundedLipschitz_radialCutoff R) hX⟩ +
        ⟨fun ω ↦ 1 - radialCutoff (n := n) R (fun i ↦ X i ω),
          hS.comp_mem h_one_sub_bl hX⟩ := by
      ext ω; simp
    have hsum := congrArg ℓ hdecomp
    rw [map_add ℓ, hℓ_unit] at hsum
    linarith [h_one_sub_eta hR]
  have h_eta_le : ∀ R : ℝ,
      ℓ ⟨fun ω ↦ radialCutoff (n := n) R (fun i ↦ X i ω),
        hS.comp_mem (isBoundedLipschitz_radialCutoff R) hX⟩ ≤ 1 := by
    intro R
    have hmono : ℓ ⟨fun ω ↦ radialCutoff (n := n) R (fun i ↦ X i ω),
        hS.comp_mem (isBoundedLipschitz_radialCutoff R) hX⟩ ≤ ℓ hS.unitRV :=
      ℓ.mono fun ω ↦ (radialCutoffCc_bounds R (fun i ↦ X i ω)).2
    rwa [hℓ_unit] at hmono
  have hμ_le_one : μ Set.univ ≤ 1 := by
    have huniv : (Set.univ : Set (Fin n → ℝ)) =
        ⋃ m : ℕ, Metric.closedBall (0 : Fin n → ℝ) (m + 1 : ℕ) := by
      ext x
      simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
      obtain ⟨m, hm⟩ := exists_nat_ge (dist x 0)
      exact ⟨m, hm.trans (by exact_mod_cast Nat.le_add_right m 1)⟩
    have hterm : ∀ m : ℕ, μ (Metric.closedBall (0 : Fin n → ℝ) (m + 1 : ℕ)) ≤ 1 := fun m ↦ by
      have hcomp : IsCompact (Metric.closedBall (0 : Fin n → ℝ) ((m + 1 : ℕ) : ℝ)) :=
        isCompact_closedBall _ _
      have hle := RealRMK.rieszMeasure_le_of_eq_one Λ
        (fun x ↦ (radialCutoffCc_bounds ((m + 1 : ℕ) : ℝ) x).1) hcomp
        (fun x hx ↦ radialCutoffCc_eq_one_on ((m + 1 : ℕ) : ℝ) hx)
      have hΛ := hΛ_le (radialCutoffCc ((m + 1 : ℕ) : ℝ))
        (radialCutoff ((m + 1 : ℕ) : ℝ)) (isBoundedLipschitz_radialCutoff _) (fun _ ↦ le_rfl)
      exact hle.trans (ENNReal.ofReal_le_one.mpr (hΛ.trans (h_eta_le _)))
    have hlim : Tendsto (fun m : ℕ ↦ μ (Metric.closedBall (0 : Fin n → ℝ) (m + 1 : ℕ)))
        atTop (𝓝 (μ (⋃ m : ℕ, Metric.closedBall (0 : Fin n → ℝ) (m + 1 : ℕ)))) :=
      tendsto_measure_iUnion_atTop fun a b hab ↦
        Metric.closedBall_subset_closedBall (by exact_mod_cast Nat.add_le_add_right hab 1)
    rw [← huniv] at hlim
    exact le_of_tendsto hlim (Eventually.of_forall hterm)
  have hμ_univ : μ Set.univ = 1 := by
    refine le_antisymm hμ_le_one ?_
    have hge_real : ∀ ε : ℝ, 0 < ε → 1 - ε ≤ (μ Set.univ).toReal := fun ε hε ↦ by
      obtain ⟨R, hR_pos, hCR⟩ : ∃ R : ℝ, 0 < R ∧ C / R ≤ ε := by
        refine ⟨max 1 (C / ε), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
        rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
        calc C = (C / ε) * ε := (div_mul_cancel₀ C hε.ne').symm
          _ ≤ max 1 (C / ε) * ε := mul_le_mul_of_nonneg_right (le_max_right _ _) hε.le
          _ = ε * max 1 (C / ε) := mul_comm _ _
      have hle := RealRMK.le_rieszMeasure_tsupport_subset Λ
        (fun x ↦ radialCutoffCc_bounds R x) (Set.subset_univ _)
      have hΛ := hΛ_ge (radialCutoffCc (n := n) R)
        (radialCutoff (n := n) R) (isBoundedLipschitz_radialCutoff R) (fun _ ↦ le_rfl)
      have h1 : 1 - ε ≤ Λ (radialCutoffCc (n := n) R) := by linarith [h_eta_ge hR_pos]
      have h2 : ENNReal.ofReal (1 - ε) ≤ μ Set.univ := (ENNReal.ofReal_le_ofReal h1).trans hle
      have hne : μ Set.univ ≠ ⊤ := (lt_of_le_of_lt hμ_le_one ENNReal.one_lt_top).ne
      exact (ENNReal.ofReal_le_iff_le_toReal hne).mp h2
    have hone_real : 1 ≤ (μ Set.univ).toReal :=
      le_of_forall_pos_le_add fun ε hε ↦ by linarith [hge_real ε hε]
    rw [← ENNReal.ofReal_toReal (lt_of_le_of_lt hμ_le_one ENNReal.one_lt_top).ne]
    simpa using ENNReal.ofReal_le_ofReal hone_real
  let P : ProbabilityMeasure (Fin n → ℝ) := ⟨μ, isProbabilityMeasure_iff.mpr hμ_univ⟩
  have hP_eq : ∀ (ψ : (Fin n → ℝ) → ℝ) (hψ : IsBoundedLipschitz ψ),
      ∫ x, ψ x ∂(P : Measure (Fin n → ℝ)) =
        ℓ ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ hX⟩ := by
    intro ψ hψ
    obtain ⟨B, hB⟩ := hψ.1
    have hB_nn : 0 ≤ B := le_trans (abs_nonneg (ψ 0)) (hB 0)
    let ψ_R : ℕ → C_c(Fin n → ℝ, ℝ) := fun m ↦
      ⟨⟨fun x ↦ ψ x * radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ) x,
        hψ.continuous.mul (radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ)).continuous⟩,
        (radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ)).hasCompactSupport.mul_left⟩
    have hlim_int : Tendsto (fun m : ℕ ↦ ∫ x, ψ_R m x ∂(P : Measure (Fin n → ℝ)))
        atTop (𝓝 (∫ x, ψ x ∂(P : Measure (Fin n → ℝ)))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
        (fun m ↦ (ψ_R m).continuous.aestronglyMeasurable)
        (by exact integrable_const B)
        (fun m ↦ ae_of_all (P : Measure (Fin n → ℝ)) fun x ↦ ?_)
        (ae_of_all (P : Measure (Fin n → ℝ)) fun x ↦ ?_)
      · rw [Real.norm_eq_abs]
        have hval : (ψ_R m : (Fin n → ℝ) → ℝ) x =
            ψ x * radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ) x := rfl
        rw [hval, abs_mul]
        have hb := radialCutoffCc_bounds (n := n) ((m + 1 : ℕ) : ℝ) x
        calc |ψ x| * |radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ) x|
            ≤ B * 1 := mul_le_mul (hB x) (abs_le.mpr ⟨by linarith, hb.2⟩) (abs_nonneg _) hB_nn
          _ = B := mul_one B
      · obtain ⟨M, hM⟩ := exists_nat_ge (dist x 0)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop M] with m hm
        have hx : x ∈ Metric.closedBall (0 : Fin n → ℝ) ((m + 1 : ℕ) : ℝ) := by
          rw [Metric.mem_closedBall]
          exact hM.trans (by exact_mod_cast hm.trans (Nat.le_add_right m 1))
        have hval : (ψ_R m : (Fin n → ℝ) → ℝ) x =
            ψ x * radialCutoffCc (n := n) ((m + 1 : ℕ) : ℝ) x := rfl
        rw [hval, radialCutoffCc_eq_one_on ((m + 1 : ℕ) : ℝ) hx, mul_one]
    have hlim_Λ : Tendsto (fun m : ℕ ↦ Λ (ψ_R m)) atTop
        (𝓝 (ℓ ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ hX⟩)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let R₀ : ℝ := max 1 ((B * C + 1) / ε)
      obtain ⟨M, hM⟩ := exists_nat_ge R₀
      refine ⟨M, fun m hm ↦ ?_⟩
      let Rm : ℝ := ((m + 1 : ℕ) : ℝ)
      have hRm_pos : 0 < Rm := by positivity
      have hRm_ge : R₀ ≤ Rm := hM.trans (Nat.cast_le.mpr (hm.trans (Nat.le_add_right m 1)))
      have h_one_sub_bl : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ 1 - radialCutoff Rm x) :=
        (isBoundedLipschitz_const 1).sub (isBoundedLipschitz_radialCutoff Rm)
      let err : (Fin n → ℝ) → ℝ := fun x ↦ B * (1 - radialCutoff (n := n) Rm x)
      have herr_bl : IsBoundedLipschitz err := h_one_sub_bl.const_mul B
      have herr_pt : ∀ x, |(ψ_R m : (Fin n → ℝ) → ℝ) x - ψ x| ≤ err x := fun x ↦ by
        have hval : (ψ_R m : (Fin n → ℝ) → ℝ) x = ψ x * radialCutoff (n := n) Rm x := rfl
        have h1 : 0 ≤ 1 - radialCutoff (n := n) Rm x :=
          sub_nonneg.mpr (radialCutoffCc_bounds Rm x).2
        rw [hval, show ψ x * radialCutoff (n := n) Rm x - ψ x =
          -ψ x * (1 - radialCutoff (n := n) Rm x) by ring, abs_mul, abs_neg, abs_of_nonneg h1]
        exact mul_le_mul_of_nonneg_right (hB x) h1
      have hup : ∀ x, (ψ_R m : (Fin n → ℝ) → ℝ) x ≤ ψ x + err x := fun x ↦ by
        linarith [(abs_le.mp (herr_pt x)).2]
      have hdn : ∀ x, ψ x - err x ≤ (ψ_R m : (Fin n → ℝ) → ℝ) x := fun x ↦ by
        linarith [(abs_le.mp (herr_pt x)).1]
      have hΛ1 := hΛ_le (ψ_R m) (fun x ↦ ψ x + err x) (hψ.add herr_bl) hup
      have hΛ2 := hΛ_ge (ψ_R m) (fun x ↦ ψ x - err x) (hψ.sub herr_bl) hdn
      have hadd : (⟨fun ω ↦ ψ (fun i ↦ X i ω) + err (fun i ↦ X i ω),
          hS.comp_mem (hψ.add herr_bl) hX⟩ : S.carrier) =
          ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ hX⟩ +
          ⟨fun ω ↦ err (fun i ↦ X i ω), hS.comp_mem herr_bl hX⟩ := by ext ω; rfl
      have hsub : (⟨fun ω ↦ ψ (fun i ↦ X i ω) - err (fun i ↦ X i ω),
          hS.comp_mem (hψ.sub herr_bl) hX⟩ : S.carrier) =
          ⟨fun ω ↦ ψ (fun i ↦ X i ω), hS.comp_mem hψ hX⟩ -
          ⟨fun ω ↦ err (fun i ↦ X i ω), hS.comp_mem herr_bl hX⟩ := by ext ω; rfl
      rw [hadd, map_add ℓ] at hΛ1
      rw [hsub, map_sub ℓ] at hΛ2
      have herr_sm : (⟨fun ω ↦ err (fun i ↦ X i ω), hS.comp_mem herr_bl hX⟩ : S.carrier) =
          B • ⟨fun ω ↦ 1 - radialCutoff (n := n) Rm (fun i ↦ X i ω),
            hS.comp_mem h_one_sub_bl hX⟩ := by
        ext ω; rfl
      have herr_val : ℓ ⟨fun ω ↦ err (fun i ↦ X i ω), hS.comp_mem herr_bl hX⟩ ≤ B * (C / Rm) := by
        rw [herr_sm, map_smul ℓ, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (h_one_sub_eta hRm_pos) hB_nn
      have hBC_lt : B * (C / Rm) < ε := by
        have hRm2 : (B * C + 1) / ε ≤ Rm := le_trans (le_max_right _ _) hRm_ge
        rw [div_le_iff₀ hε] at hRm2
        have h1 : B * C < ε * Rm := by linarith
        calc B * (C / Rm) = (B * C) / Rm := by ring
          _ < (ε * Rm) / Rm := div_lt_div_of_pos_right h1 hRm_pos
          _ = ε := mul_div_cancel_right₀ ε hRm_pos.ne'
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    exact tendsto_nhds_unique hlim_int (hlim_Λ.congr fun m ↦
      (RealRMK.integral_rieszMeasure Λ (ψ_R m)).symm)
  refine ⟨P, fun φ hφ hmem ↦ ?_, ?_⟩
  · rw [hP_eq φ hφ]
    exact (hℓ_le _).trans_eq (congrArg S.expect rfl)
  · rw [← hℓ_eq, hP_eq φ₀ hφ₀]

/-- Representation of `𝔼̂[φ₀(X)]` as the supremum of expectations over `credalSet S X` for
`φ₀ ∈ C_{b,Lip}(ℝ^n)` (Eq. (4)). -/
theorem expect_eq_sSup_integral_of_isBoundedLipschitz {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {φ₀ : (Fin n → ℝ) → ℝ} (hφ₀ : IsBoundedLipschitz φ₀) :
    S.expect ⟨fun ω ↦ φ₀ (fun i ↦ X i ω), hS.comp_mem hφ₀ hX⟩ =
      sSup ((fun P : ProbabilityMeasure (Fin n → ℝ) ↦
        ∫ x, φ₀ x ∂(P : Measure (Fin n → ℝ))) '' credalSet S X) := by
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := expect_eq_max_integral_of_isBoundedLipschitz hS hX hφ₀
  refine le_antisymm ?_ ?_
  · rw [hP₀_eq]
    refine le_csSup ⟨S.expect ⟨fun ω ↦ φ₀ (fun i ↦ X i ω), hS.comp_mem hφ₀ hX⟩, ?_⟩
      ⟨P₀, hP₀, rfl⟩
    rintro _ ⟨P, hP, rfl⟩
    exact integral_le_of_mem_credalSet hS hX hP hφ₀
  · refine csSup_le ⟨∫ x, φ₀ x ∂(P₀ : Measure (Fin n → ℝ)), ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact integral_le_of_mem_credalSet hS hX hP hφ₀

/-- Nonemptiness of the credal set `credalSet S X` (Theorem 2.1). -/
theorem nonempty_credalSet {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ S.carrier) :
    (credalSet S X).Nonempty := by
  obtain ⟨P, hP, _⟩ := expect_eq_max_integral_of_isBoundedLipschitz hS hX
    (isBoundedLipschitz_const (0 : ℝ))
  exact ⟨P, hP⟩

/-- For any `P ∈ credalSet S X` and `r ≥ 1` with `𝔼̂[|X_i|^r] < ∞`, the coordinate `|x_i|^r` is
`P`-integrable and satisfies `E_P[|X̃_i|^r] ≤ 𝔼̂[|X_i|^r]`. -/
theorem integrable_abs_coordRV_rpow_of_mem_credalSet {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    (i : Fin n) {r : ℝ} (hr : 1 ≤ r) (hXr : (fun ω ↦ |X i ω| ^ r) ∈ S.carrier) :
    Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) (P : Measure (Fin n → ℝ)) ∧
      ∫ x : Fin n → ℝ, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) ≤
        S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr⟩ := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  have haesm : AEStronglyMeasurable (fun x : Fin n → ℝ ↦ |x i| ^ r) μ :=
    ((continuous_apply i).abs.rpow_const fun _ ↦ Or.inr (by linarith)).aestronglyMeasurable
  let fN : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦ min (|x i| ^ r) (N : ℝ)
  have hfN_bl : ∀ N : ℕ, IsBoundedLipschitz (fN N) := fun N ↦ isBoundedLipschitz_min_abs_rpow i hr N
  have hfN_nn : ∀ (N : ℕ) (x : Fin n → ℝ), 0 ≤ fN N x := fun N x ↦
    le_min (Real.rpow_nonneg (abs_nonneg (x i)) r) (Nat.cast_nonneg N)
  have hfN_mono : ∀ x : Fin n → ℝ, Monotone fun N : ℕ ↦ ENNReal.ofReal (fN N x) :=
    fun x N M hNM ↦ ENNReal.ofReal_le_ofReal
      (min_le_min le_rfl (Nat.cast_le.mpr hNM))
  have hfN_tendsto : ∀ x : Fin n → ℝ,
      Tendsto (fun N : ℕ ↦ ENNReal.ofReal (fN N x)) atTop (𝓝 (ENNReal.ofReal (|x i| ^ r))) := by
    intro x
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|x i| ^ r)
    have h1 : Tendsto (fun N : ℕ ↦ min (|x i| ^ r) (N : ℝ)) atTop (𝓝 (|x i| ^ r)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      exact (min_eq_left (hN₀.trans (Nat.cast_le.mpr hN))).symm
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
  have hlint_eq : ∫⁻ x, ENNReal.ofReal (|x i| ^ r) ∂μ =
      ⨆ N : ℕ, ∫⁻ x, ENNReal.ofReal (fN N x) ∂μ := by
    have hlim := lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ (hfN_bl N).continuous.measurable.ennreal_ofReal.aemeasurable)
      (ae_of_all μ hfN_mono) (ae_of_all μ hfN_tendsto)
    exact tendsto_nhds_unique hlim (tendsto_atTop_iSup fun N M hNM ↦
      lintegral_mono fun x ↦ hfN_mono x hNM)
  have hbound : ∀ N : ℕ, ∫⁻ x, ENNReal.ofReal (fN N x) ∂μ ≤
      ENNReal.ofReal (S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr⟩) := fun N ↦ by
    have hint_N : Integrable (fN N) μ :=
      (hfN_bl N).toBoundedContinuousFunction.integrable μ
    have heq_N : ∫⁻ x, ENNReal.ofReal (fN N x) ∂μ = ENNReal.ofReal (∫ x, fN N x ∂μ) :=
      (ofReal_integral_eq_lintegral_ofReal hint_N (ae_of_all μ (hfN_nn N))).symm
    have hP_N : ∫ x, fN N x ∂μ ≤
        S.expect ⟨fun ω ↦ fN N (fun j ↦ X j ω), hS.comp_mem (hfN_bl N) hX⟩ :=
      integral_le_of_mem_credalSet hS hX hP (hfN_bl N)
    have hS_N : S.expect ⟨fun ω ↦ fN N (fun j ↦ X j ω), hS.comp_mem (hfN_bl N) hX⟩ ≤
        S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr⟩ :=
      hS.mono fun ω ↦ min_le_left _ _
    rw [heq_N]
    exact ENNReal.ofReal_le_ofReal (hP_N.trans hS_N)
  have hlint_le : ∫⁻ x, ENNReal.ofReal (|x i| ^ r) ∂μ ≤
      ENNReal.ofReal (S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr⟩) :=
    hlint_eq ▸ iSup_le hbound
  have hint : Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) μ := by
    refine ⟨haesm, ?_⟩
    have heq_norm : (fun x : Fin n → ℝ ↦ ‖|x i| ^ r‖ₑ) = fun x ↦ ENNReal.ofReal (|x i| ^ r) := by
      ext x
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (x i)) r)]
    rw [HasFiniteIntegral, heq_norm]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have hS_nn : 0 ≤ S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr⟩ := by
    have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X i ω| ^ r, hXr⟩ :=
      fun ω ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) r
    simpa only [hS.expect_zero] using hS.mono h0
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all μ fun x ↦ Real.rpow_nonneg (abs_nonneg _) r)
    haesm]
  exact ENNReal.toReal_le_of_le_ofReal hS_nn hlint_le

/-- Subadditivity difference inequality `𝔼̂[X] - 𝔼̂[Y] ≤ 𝔼̂[X - Y]` on `S.carrier`. -/
theorem expect_sub_le {Ω : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (X Y : S.carrier) :
    S.expect X - S.expect Y ≤ S.expect (X - Y) := by
  have h := hS.add_le Y (X - Y)
  rw [add_sub_cancel] at h
  linarith

/-- Finite-sum subadditivity `𝔼̂[∑ i ∈ s, f i] ≤ ∑ i ∈ s, 𝔼̂[f i]` on `S.carrier`. -/
theorem expect_sum_le {Ω ι : Type*} {S : SublinearExpectationSpace Ω}
    (hS : IsSublinearExpectationSpace S) (s : Finset ι) (f : ι → S.carrier) :
    S.expect (∑ i ∈ s, f i) ≤ ∑ i ∈ s, S.expect (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hS.expect_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hS.add_le (f a) (∑ i ∈ s, f i)).trans (add_le_add le_rfl ih)

private lemma integral_abs_sub_clampVec_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} {L : ℝ} (hφ : IsLipschitzWith L φ)
    (hφ_int : Integrable φ (P : Measure (Fin n → ℝ)))
    {N : ℝ} (hN_pos : 0 < N) :
    ∫ x, |φ x - φ (clampVec N x)| ∂(P : Measure (Fin n → ℝ)) ≤
      (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
  have hr_mom : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) (P : Measure (Fin n → ℝ)) ∧
        ∫ x : Fin n → ℝ, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) ≤
          S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
    fun i ↦ integrable_abs_coordRV_rpow_of_mem_credalSet hS hX hP i hr.le (hXr i)
  have hr_int : ∀ i : Fin n,
      Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) (P : Measure (Fin n → ℝ)) :=
    fun i ↦ (hr_mom i).1
  have hφN_bl : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampVec N x)) :=
    isBoundedLipschitz_comp_clampVec hN_pos.le hφ
  have hφN_int : Integrable (fun x : Fin n → ℝ ↦ φ (clampVec N x)) (P : Measure (Fin n → ℝ)) :=
    hφN_bl.toBoundedContinuousFunction.integrable (P : Measure (Fin n → ℝ))
  have hsum_int : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i| ^ r)
      (P : Measure (Fin n → ℝ)) :=
    integrable_finsetSum Finset.univ fun i _ ↦ hr_int i
  have hNr_pos : 0 < N ^ (r - 1) := Real.rpow_pos_of_pos hN_pos (r - 1)
  have hc_nn : 0 ≤ L / N ^ (r - 1) := div_nonneg hφ.1 hNr_pos.le
  have hpt : ∀ x : Fin n → ℝ,
      |φ x - φ (clampVec N x)| ≤ (L / N ^ (r - 1)) * ∑ i : Fin n, |x i| ^ r := fun x ↦ by
    have h1 : |φ x - φ (clampVec N x)| ≤ L * dist (clampVec N x) x := by
      rw [dist_comm]
      exact hφ.2 x (clampVec N x)
    have h2 : L * dist (clampVec N x) x ≤ L * ((∑ i : Fin n, |x i| ^ r) / N ^ (r - 1)) :=
      mul_le_mul_of_nonneg_left (dist_clampVec_self_le_sum_rpow_div hN_pos hr x) hφ.1
    have h3 : L * ((∑ i : Fin n, |x i| ^ r) / N ^ (r - 1)) =
        (L / N ^ (r - 1)) * ∑ i : Fin n, |x i| ^ r := by
      rw [mul_div_assoc', div_mul_eq_mul_div]
    exact (h1.trans h2).trans_eq h3
  have habs_int : Integrable (fun x : Fin n → ℝ ↦ |φ x - φ (clampVec N x)|)
      (P : Measure (Fin n → ℝ)) :=
    (hφ_int.sub hφN_int).abs
  have hrhs_int : Integrable (fun x : Fin n → ℝ ↦ (L / N ^ (r - 1)) * ∑ i : Fin n, |x i| ^ r)
      (P : Measure (Fin n → ℝ)) :=
    hsum_int.const_mul (L / N ^ (r - 1))
  have hs2 : ∫ x, |φ x - φ (clampVec N x)| ∂(P : Measure (Fin n → ℝ)) ≤
      ∫ x, (L / N ^ (r - 1)) * ∑ i : Fin n, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) :=
    MeasureTheory.integral_mono habs_int hrhs_int hpt
  have hs3 : ∫ x, (L / N ^ (r - 1)) * ∑ i : Fin n, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) =
      (L / N ^ (r - 1)) * ∑ i : Fin n, ∫ x, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) := by
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hr_int i]
  have hs4 : (L / N ^ (r - 1)) * ∑ i : Fin n, ∫ x, |x i| ^ r ∂(P : Measure (Fin n → ℝ)) ≤
      (L / N ^ (r - 1)) * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hr_mom i).2) hc_nn
  have hs5 : (L / N ^ (r - 1)) * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ =
      (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
    rw [div_mul_eq_mul_div]
  exact (hs2.trans_eq hs3).trans (hs4.trans_eq hs5)

private lemma abs_integral_sub_clampVec_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} {L : ℝ} (hφ : IsLipschitzWith L φ)
    (hφ_int : Integrable φ (P : Measure (Fin n → ℝ)))
    {N : ℝ} (hN_pos : 0 < N) :
    |∫ x, φ x ∂(P : Measure (Fin n → ℝ)) -
        ∫ x, φ (clampVec N x) ∂(P : Measure (Fin n → ℝ))| ≤
      (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
  have hφN_bl : IsBoundedLipschitz (fun x : Fin n → ℝ ↦ φ (clampVec N x)) :=
    isBoundedLipschitz_comp_clampVec hN_pos.le hφ
  have hφN_int : Integrable (fun x : Fin n → ℝ ↦ φ (clampVec N x)) (P : Measure (Fin n → ℝ)) :=
    hφN_bl.toBoundedContinuousFunction.integrable (P : Measure (Fin n → ℝ))
  have hs1 : |∫ x, φ x ∂(P : Measure (Fin n → ℝ)) -
      ∫ x, φ (clampVec N x) ∂(P : Measure (Fin n → ℝ))| ≤
      ∫ x, |φ x - φ (clampVec N x)| ∂(P : Measure (Fin n → ℝ)) := by
    rw [← MeasureTheory.integral_sub hφ_int hφN_int]
    simpa only [Real.norm_eq_abs] using
      MeasureTheory.norm_integral_le_integral_norm (fun x ↦ φ x - φ (clampVec N x))
        (μ := (P : Measure (Fin n → ℝ)))
  exact hs1.trans (integral_abs_sub_clampVec_le hS hX hP hr hXr hφ hφ_int hN_pos)

private lemma expect_sub_clampVec_le {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} {L : ℝ} (hφ : IsLipschitzWith L φ)
    (hφX : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier)
    {N : ℝ} (hN_pos : 0 < N) :
    |S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩ -
        S.expect ⟨fun ω ↦ φ (clampVec N fun i ↦ X i ω),
          hS.comp_mem (isBoundedLipschitz_comp_clampVec hN_pos.le hφ) hX⟩| ≤
      (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
  let hφN_bl := isBoundedLipschitz_comp_clampVec hN_pos.le hφ
  let Yφ : S.carrier := ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩
  let YφN : S.carrier := ⟨fun ω ↦ φ (clampVec N fun i ↦ X i ω), hS.comp_mem hφN_bl hX⟩
  let sumPow : S.carrier := ∑ i : Fin n, ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  have hsum_le : S.expect sumPow ≤ ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
    expect_sum_le hS Finset.univ fun i ↦ ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  have hNr_pos : 0 < N ^ (r - 1) := Real.rpow_pos_of_pos hN_pos (r - 1)
  let c : ℝ := L / N ^ (r - 1)
  have hc_nn : 0 ≤ c := div_nonneg hφ.1 hNr_pos.le
  have hbound : ∀ (A B : S.carrier),
      (∀ ω, (A - B).1 ω ≤ (c • sumPow).1 ω) → S.expect A - S.expect B ≤
        (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
    intro A B hpt
    have hmono := (hS.mono hpt).trans_eq (hS.smul_eq c hc_nn sumPow)
    calc S.expect A - S.expect B ≤ S.expect (A - B) := expect_sub_le hS A B
      _ ≤ c * S.expect sumPow := hmono
      _ ≤ c * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
          mul_le_mul_of_nonneg_left hsum_le hc_nn
      _ = (L * ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩) / N ^ (r - 1) := by
          dsimp only [c]; rw [div_mul_eq_mul_div]
  have hdist_pt : ∀ ω, |φ (fun i ↦ X i ω) - φ (clampVec N fun i ↦ X i ω)| ≤
      (c • sumPow).1 ω := fun ω ↦ by
    simp only [sumPow, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_sum, Finset.sum_apply]
    have h1 : |φ (fun i ↦ X i ω) - φ (clampVec N fun i ↦ X i ω)| ≤
        L * dist (clampVec N fun i ↦ X i ω) (fun i ↦ X i ω) := by
      rw [dist_comm]
      exact hφ.2 (fun i ↦ X i ω) (clampVec N fun i ↦ X i ω)
    have h2 : L * dist (clampVec N fun i ↦ X i ω) (fun i ↦ X i ω) ≤
        L * ((∑ i : Fin n, |X i ω| ^ r) / N ^ (r - 1)) :=
      mul_le_mul_of_nonneg_left (dist_clampVec_self_le_sum_rpow_div hN_pos hr _) hφ.1
    have h3 : L * ((∑ i : Fin n, |X i ω| ^ r) / N ^ (r - 1)) =
        c * ∑ i : Fin n, |X i ω| ^ r := by
      dsimp only [c]; rw [mul_div_assoc', div_mul_eq_mul_div]
    exact (h1.trans h2).trans_eq h3
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hle := hbound YφN Yφ fun ω ↦ by
      change φ (clampVec N fun i ↦ X i ω) - φ (fun i ↦ X i ω) ≤ (c • sumPow).1 ω
      calc φ (clampVec N fun i ↦ X i ω) - φ (fun i ↦ X i ω)
          ≤ |φ (clampVec N fun i ↦ X i ω) - φ (fun i ↦ X i ω)| := le_abs_self _
        _ = |φ (fun i ↦ X i ω) - φ (clampVec N fun i ↦ X i ω)| := abs_sub_comm _ _
        _ ≤ (c • sumPow).1 ω := hdist_pt ω
    linarith only [hle]
  · exact hbound Yφ YφN fun ω ↦ (le_abs_self _).trans (hdist_pt ω)

/-- For any `P ∈ credalSet S X` and `r ≥ 1` with `𝔼̂[|X_i|^r] < ∞` for all `i`, every
`φ ∈ C_{Lip}(ℝ^n)` is `P`-integrable and satisfies `E_P[φ] ≤ 𝔼̂[φ(X)]`. -/
theorem integrable_and_integral_le_of_isLipschitz {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {P : ProbabilityMeasure (Fin n → ℝ)} (hP : P ∈ credalSet S X)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitz φ)
    (hφX : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier) :
    Integrable φ (P : Measure (Fin n → ℝ)) ∧
      ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) ≤
        S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩ := by
  let μ : Measure (Fin n → ℝ) := (P : Measure (Fin n → ℝ))
  obtain ⟨L, hL0, hL⟩ := hφ
  have hr1 : 1 ≤ r := hr.le
  have hr_int : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |x i| ^ r) μ :=
    fun i ↦ (integrable_abs_coordRV_rpow_of_mem_credalSet hS hX hP i hr1 (hXr i)).1
  have hx_int : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ ↦ |x i|) μ := fun i ↦ by
    refine ((integrable_const (1 : ℝ)).add (hr_int i)).mono'
      (continuous_apply i).abs.aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    change |x i| ≤ 1 + |x i| ^ r
    rcases le_or_gt |x i| 1 with h1 | h1
    · linarith [Real.rpow_nonneg (abs_nonneg (x i)) r]
    · have hp1 : |x i| ^ (1 : ℝ) ≤ |x i| ^ r :=
        Real.rpow_le_rpow_of_exponent_le h1.le hr1
      rw [Real.rpow_one] at hp1
      linarith
  have hsum_abs_int : Integrable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, |x i|) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hx_int i
  have hφ_int : Integrable φ μ := by
    refine ((integrable_const |φ 0|).add (hsum_abs_int.const_mul L)).mono'
      (IsLipschitz.continuous ⟨L, hL0, hL⟩).aestronglyMeasurable (ae_of_all μ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    change |φ x| ≤ |φ 0| + L * ∑ i : Fin n, |x i|
    have hdiff : |φ x - φ 0| ≤ L * ∑ i : Fin n, |x i| := by
      refine (hL x 0).trans (mul_le_mul_of_nonneg_left ?_ hL0)
      rw [dist_eq_norm, sub_zero, pi_norm_le_iff_of_nonneg
        (Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i))]
      intro i
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)
    have habs : |φ x| ≤ |φ 0| + |φ x - φ 0| := by
      simpa only [add_sub_cancel] using abs_add_le (φ 0) (φ x - φ 0)
    linarith
  refine ⟨hφ_int, ?_⟩
  let C : ℝ := ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  let M : ℝ := L * (C + 1)
  have hM_nn : 0 ≤ M := mul_nonneg hL0 (by
    have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
      have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
        fun ω ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) r
      simpa only [hS.expect_zero] using hS.mono h0
    linarith)
  have hr1_pos : 0 < r - 1 := by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let N : ℝ := max 1 ((M / (ε / 2)) ^ (1 / (r - 1)))
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hNr_pos : 0 < N ^ (r - 1) := Real.rpow_pos_of_pos hN_pos (r - 1)
  let φN : (Fin n → ℝ) → ℝ := fun x ↦ φ (clampVec N x)
  have hφN_bl : IsBoundedLipschitz φN := isBoundedLipschitz_comp_clampVec hN_pos.le ⟨hL0, hL⟩
  have hLC_le_M : (L * C) / N ^ (r - 1) ≤ M / N ^ (r - 1) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hL0) hNr_pos.le
  have hint_diff : ∫ x, φ x ∂μ - ∫ x, φN x ∂μ ≤ M / N ^ (r - 1) :=
    (abs_le.mp (abs_integral_sub_clampVec_le hS hX hP hr hXr ⟨hL0, hL⟩ hφ_int hN_pos)).2.trans
      hLC_le_M
  have hS_diff : S.expect ⟨fun ω ↦ φN (fun i ↦ X i ω), hS.comp_mem hφN_bl hX⟩ -
      S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩ ≤ M / N ^ (r - 1) := by
    have h := expect_sub_clampVec_le hS hX hr hXr ⟨hL0, hL⟩ hφX hN_pos
    rw [abs_sub_comm] at h
    exact (abs_le.mp h).2.trans hLC_le_M
  have hM_le : M / N ^ (r - 1) ≤ ε / 2 := by
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · rw [← hM0, zero_div]; positivity
    · have hNr : M / (ε / 2) ≤ N ^ (r - 1) := by
        calc M / (ε / 2) = ((M / (ε / 2)) ^ (1 / (r - 1))) ^ (r - 1) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1_pos.ne', Real.rpow_one]
          _ ≤ N ^ (r - 1) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hr1_pos.le
      calc M / N ^ (r - 1) ≤ M / (M / (ε / 2)) :=
            div_le_div_of_nonneg_left hM_nn (by positivity) hNr
        _ = ε / 2 := div_div_cancel₀ hM_pos.ne'
  have hP_N : ∫ x, φN x ∂μ ≤
      S.expect ⟨fun ω ↦ φN (fun i ↦ X i ω), hS.comp_mem hφN_bl hX⟩ :=
    integral_le_of_mem_credalSet hS hX hP hφN_bl
  linarith only [hint_diff, hS_diff, hM_le, hP_N]

/-- **Theorem 2.1 (representation and attainment on `C_{Lip}(ℝ^n)`, Eq. (5))**:
When `(Ω, ℋ, 𝔼̂)` is complete and `max_{1 ≤ i ≤ n} 𝔼̂[|X_i|^r] < ∞` for some
`r > 1`, every `φ ∈ C_{Lip}(ℝ^n)` satisfies `𝔼̂[φ(X)] = max_{P ∈ 𝒫} E_P[φ]`. -/
theorem expect_eq_max_integral_of_isLipschitz {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitz φ) :
    ∃ P ∈ credalSet S X,
      S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω),
        hcomp.comp_lipschitz_mem hS hX hr hXr hφ⟩ =
        ∫ x, φ x ∂(P : Measure (Fin n → ℝ)) := by
  let hφX : (fun ω ↦ φ (fun i ↦ X i ω)) ∈ S.carrier :=
    hcomp.comp_lipschitz_mem hS hX hr hXr hφ
  obtain ⟨L, hL0, hL⟩ := hφ
  let C : ℝ := ∑ i : Fin n, S.expect ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ by
    have h0 : (0 : S.carrier) ≤ ⟨fun ω ↦ |X i ω| ^ r, hXr i⟩ :=
      fun ω ↦ Real.rpow_nonneg (abs_nonneg (X i ω)) r
    simpa only [hS.expect_zero] using hS.mono h0
  let φN : ℕ → (Fin n → ℝ) → ℝ := fun N x ↦ φ (clampVec ((N + 1 : ℕ) : ℝ) x)
  have hφN_bl : ∀ N : ℕ, IsBoundedLipschitz (φN N) :=
    fun N ↦ isBoundedLipschitz_comp_clampVec (by positivity) ⟨hL0, hL⟩
  let F : ProbabilityMeasure (Fin n → ℝ) → ℝ :=
    fun P ↦ ∫ x, φ x ∂(P : Measure (Fin n → ℝ))
  let FN : ℕ → ProbabilityMeasure (Fin n → ℝ) → ℝ :=
    fun N P ↦ ∫ x, φN N x ∂(P : Measure (Fin n → ℝ))
  have hFN_cont : ∀ N : ℕ, Continuous (FN N) := fun N ↦ by
    simpa only [FN, IsBoundedLipschitz.toBoundedContinuousFunction_apply] using
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction
        (hφN_bl N).toBoundedContinuousFunction
  have hF_unif : ∀ (N : ℕ) (P : ProbabilityMeasure (Fin n → ℝ)),
      P ∈ credalSet S X → |F P - FN N P| ≤ (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) := by
    intro N P hP
    have hφ_int : Integrable φ (P : Measure (Fin n → ℝ)) :=
      (integrable_and_integral_le_of_isLipschitz hS hX hP hr hXr ⟨L, hL0, hL⟩ hφX).1
    exact abs_integral_sub_clampVec_le hS hX hP hr hXr ⟨hL0, hL⟩ hφ_int (by positivity)
  have hF_cont : ContinuousOn F (credalSet S X) := by
    have hunif : TendstoUniformlyOn FN F atTop (credalSet S X) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hr1 : 0 < r - 1 := by linarith
      let K0 : ℝ := ((L * C + 1) / ε) ^ (1 / (r - 1))
      have hK0_nn : 0 ≤ K0 := Real.rpow_nonneg (by positivity) _
      obtain ⟨M, hM⟩ := exists_nat_ge K0
      refine eventually_atTop.mpr ⟨M, fun N hN P hP ↦ ?_⟩
      have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hNr_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) ^ (r - 1) :=
        Real.rpow_pos_of_pos hN1_pos (r - 1)
      have hN1_ge : K0 ≤ ((N + 1 : ℕ) : ℝ) :=
        hM.trans (Nat.cast_le.mpr (hN.trans (Nat.le_succ N)))
      have hNr : (L * C + 1) / ε ≤ ((N + 1 : ℕ) : ℝ) ^ (r - 1) := by
        calc (L * C + 1) / ε
            = K0 ^ (r - 1) := by
              dsimp only [K0]
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr1.ne', Real.rpow_one]
          _ ≤ ((N + 1 : ℕ) : ℝ) ^ (r - 1) := Real.rpow_le_rpow hK0_nn hN1_ge hr1.le
      rw [Real.dist_eq]
      refine (hF_unif N P hP).trans_lt ?_
      calc (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1)
          < (L * C + 1) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) :=
            div_lt_div_of_pos_right (by linarith) hNr_pos
        _ ≤ (L * C + 1) / ((L * C + 1) / ε) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hNr
        _ = ε := div_div_cancel₀ (by positivity)
    exact hunif.continuousOn (Eventually.of_forall fun N ↦ (hFN_cont N).continuousOn).frequently
  obtain ⟨Pstar, hPstar_mem, hPstar_max⟩ :=
    (isCompact_credalSet hS hX).exists_isMaxOn (nonempty_credalSet hS hX) hF_cont
  refine ⟨Pstar, hPstar_mem, le_antisymm ?_
    (integrable_and_integral_le_of_isLipschitz hS hX hPstar_mem hr hXr ⟨L, hL0, hL⟩ hφX).2⟩
  have hS_bound : ∀ N : ℕ,
      S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩ ≤
        F Pstar + (2 * (L * C)) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) := fun N ↦ by
    obtain ⟨PN, hPN_mem, hPN_eq⟩ :=
      expect_eq_max_integral_of_isBoundedLipschitz hS hX (hφN_bl N)
    have hS_step : S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω), hφX⟩ ≤
        S.expect ⟨fun ω ↦ φN N (fun i ↦ X i ω), hS.comp_mem (hφN_bl N) hX⟩ +
          (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) := by
      have h := expect_sub_clampVec_le hS hX hr hXr ⟨hL0, hL⟩ hφX
        (Nat.cast_pos.mpr (Nat.succ_pos N))
      linarith only [(abs_le.mp h).2]
    have hFN_step : S.expect ⟨fun ω ↦ φN N (fun i ↦ X i ω), hS.comp_mem (hφN_bl N) hX⟩ ≤
        F PN + (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) := by
      have h2 := (abs_le.mp (hF_unif N PN hPN_mem)).1
      linarith only [hPN_eq, h2]
    have hmax_step : F PN ≤ F Pstar := hPstar_max hPN_mem
    have hadd_div : (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) +
        (L * C) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) =
        (2 * (L * C)) / ((N + 1 : ℕ) : ℝ) ^ (r - 1) := by
      rw [← add_div, ← two_mul]
    linarith only [hS_step, hFN_step, hmax_step, hadd_div]
  have htend : Tendsto (fun N : ℕ ↦ F Pstar + (2 * (L * C)) / ((N + 1 : ℕ) : ℝ) ^ (r - 1))
      atTop (𝓝 (F Pstar + 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_)
    have hr1 : 0 < r - 1 := by linarith
    exact (tendsto_rpow_atTop hr1).comp
      ((tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1))
  rw [add_zero] at htend
  exact ge_of_tendsto htend (Eventually.of_forall hS_bound)

/-- Representation of `𝔼̂[φ(X)]` as the supremum over `credalSet S X` for `φ ∈ C_{Lip}(ℝ^n)`
(Eq. (5)). -/
theorem expect_eq_sSup_integral_of_isLipschitz {Ω : Type*}
    {S : SublinearExpectationSpace Ω} (hS : IsSublinearExpectationSpace S)
    (hcomp : IsComplete S) {n : ℕ} {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ S.carrier)
    {r : ℝ} (hr : 1 < r) (hXr : ∀ i, (fun ω ↦ |X i ω| ^ r) ∈ S.carrier)
    {φ : (Fin n → ℝ) → ℝ} (hφ : IsLipschitz φ) :
    S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω),
      hcomp.comp_lipschitz_mem hS hX hr hXr hφ⟩ =
      sSup ((fun P : ProbabilityMeasure (Fin n → ℝ) ↦
        ∫ x, φ x ∂(P : Measure (Fin n → ℝ))) '' credalSet S X) := by
  obtain ⟨P₀, hP₀, hP₀_eq⟩ := expect_eq_max_integral_of_isLipschitz hS hcomp hX hr hXr hφ
  refine le_antisymm ?_ ?_
  · rw [hP₀_eq]
    refine le_csSup ⟨S.expect ⟨fun ω ↦ φ (fun i ↦ X i ω),
      hcomp.comp_lipschitz_mem hS hX hr hXr hφ⟩, ?_⟩ ⟨P₀, hP₀, rfl⟩
    rintro _ ⟨P, hP, rfl⟩
    exact (integrable_and_integral_le_of_isLipschitz hS hX hP hr hXr hφ _).2
  · refine csSup_le ⟨∫ x, φ x ∂(P₀ : Measure (Fin n → ℝ)), ⟨P₀, hP₀, rfl⟩⟩ ?_
    rintro _ ⟨P, hP, rfl⟩
    exact (integrable_and_integral_le_of_isLipschitz hS hX hP hr hXr hφ _).2

end Representation

end Papers.arxiv_2107_02465
