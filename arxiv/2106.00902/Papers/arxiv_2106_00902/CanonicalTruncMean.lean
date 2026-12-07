module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Gaofeng Zong, "On the necessary
   and sufficient conditions for Peng's law of large numbers under sublinear expectations",
   arXiv:2106.00902, https://arxiv.org/abs/2106.00902. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2106_00902.CanonicalSpace
public import Papers.arxiv_2106_00902.SublinearSpace

/-!
# Symmetric Truncation Operator and Truncated Means on Canonical Space

This module formalizes the symmetric truncation operator `(-n ∨ x) ∧ n` and the truncated upper
and lower means `overline{μ}_n` and `underline{μ}_n` used in Section 3 (Theorem 3.1,
equations `(3.1)` and `(3.2)`) of Li and Zong (`arXiv:2106.00902`), together with marginal
invariance under `canonicalIIDLawSet 𝓟₀` and convex-compact realization of intermediate means.

## Main declarations

* `Papers.arxiv_2106_00902.truncRV`, `Papers.arxiv_2106_00902.truncRV_def`,
  `Papers.arxiv_2106_00902.truncRV_apply`, `Papers.arxiv_2106_00902.abs_truncRV_le`,
  `Papers.arxiv_2106_00902.truncRV_eq_of_abs_le`, `Papers.arxiv_2106_00902.truncRV_neg`,
  `Papers.arxiv_2106_00902.truncRV_isBoundedLip`,
  `Papers.arxiv_2106_00902.continuous_truncRV`,
  `Papers.arxiv_2106_00902.measurable_truncRV`, `Papers.arxiv_2106_00902.truncRVBCF`:
  symmetric truncation operator `(-n ∨ x) ∧ n` and its bounded Lipschitz regularity.
* `Papers.arxiv_2106_00902.upperTruncMean`, `Papers.arxiv_2106_00902.lowerTruncMean`,
  `Papers.arxiv_2106_00902.lowerTruncMean_le_upperTruncMean`: upper and lower truncated means
  `overline{μ}_n` and `underline{μ}_n`.
* `Papers.arxiv_2106_00902.upperExpectation_canonicalIIDLawSet_comp_canonicalRV`,
  `Papers.arxiv_2106_00902.upperProb_canonicalIIDLawSet_canonicalRV_mem`,
  `Papers.arxiv_2106_00902.upperExpectation_canonicalIIDLawSet_truncRV`,
  `Papers.arxiv_2106_00902.neg_upperExpectation_canonicalIIDLawSet_truncRV_neg`,
  `Papers.arxiv_2106_00902.exists_mem_canonicalIIDLawSet_integral_truncRV_eq`: marginal
  invariance under `canonicalIIDLawSet 𝓟₀` and realization of intermediate truncated means.

## Source correspondence

Reference: `main.tex` (Section 3, lines 235–249 and 446–505).

* Theorem 3.1 (eq. `(3.1)` and eq. `(3.2)`): `truncRV`,
  `upperTruncMean`, `lowerTruncMean`, `lowerTruncMean_le_upperTruncMean`,
  `exists_mem_canonicalIIDLawSet_integral_truncRV_eq`.

## Formalization Notes

None.
-/

public section

open Finset Function MeasurableSpace MeasureTheory Preorder ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2106_00902

/-! ### 1. Symmetric Truncation Operator `truncRV` -/

section TruncationOperator

/-- Symmetric truncation operator `(-n ∨ x) ∧ n = max (-n) (min n x)` at level `n : ℕ`. -/
def truncRV (n : ℕ) (x : ℝ) : ℝ :=
  max (-(n : ℝ)) (min (n : ℝ) x)

/-- Function-level unfolding of `truncRV n`. -/
theorem truncRV_def (n : ℕ) :
    truncRV n = fun x ↦ max (-(n : ℝ)) (min (n : ℝ) x) := by
  rfl

/-- Pointwise evaluation `truncRV n x = max (-n) (min n x)`. -/
@[simp, grind =] theorem truncRV_apply (n : ℕ) (x : ℝ) :
    truncRV n x = max (-(n : ℝ)) (min (n : ℝ) x) := by
  rfl

/-- For every `n : ℕ` and `x : ℝ`, `|truncRV n x| ≤ n`. -/
theorem abs_truncRV_le (n : ℕ) (x : ℝ) : |truncRV n x| ≤ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [truncRV_apply, abs_le]
  refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- Whenever `|x| ≤ n`, `truncRV n x = x`. -/
theorem truncRV_eq_of_abs_le {n : ℕ} {x : ℝ} (hx : |x| ≤ (n : ℝ)) :
    truncRV n x = x := by
  obtain ⟨hlow, hhigh⟩ := abs_le.mp hx
  rw [truncRV_apply, min_eq_right hhigh, max_eq_right hlow]

/-- `truncRV n` is odd: `truncRV n (-x) = -truncRV n x`. -/
theorem truncRV_neg (n : ℕ) (x : ℝ) : truncRV n (-x) = -truncRV n x := by
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  rcases le_or_gt (n : ℝ) x with hx_hi | hx_lt
  · have h1 : truncRV n x = (n : ℝ) := by
      rw [truncRV_apply, min_eq_left hx_hi, max_eq_right (by linarith)]
    have h2 : truncRV n (-x) = -(n : ℝ) := by
      rw [truncRV_apply, min_eq_right (by linarith), max_eq_left (by linarith)]
    rw [h1, h2]
  · rcases le_or_gt x (-(n : ℝ)) with hx_lo | hx_mid
    · have h1 : truncRV n x = -(n : ℝ) := by
        rw [truncRV_apply, min_eq_right (by linarith), max_eq_left hx_lo]
      have h2 : truncRV n (-x) = (n : ℝ) := by
        rw [truncRV_apply, min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [h1, h2, neg_neg]
    · have h1 : truncRV n x = x := truncRV_eq_of_abs_le (abs_le.mpr ⟨hx_mid.le, hx_lt.le⟩)
      have h2 : truncRV n (-x) = -x := by
        refine truncRV_eq_of_abs_le ?_
        rw [abs_neg]
        exact abs_le.mpr ⟨hx_mid.le, hx_lt.le⟩
      rw [h1, h2]

/-- `truncRV n` is bounded and `1`-Lipschitz for every `n : ℕ`. -/
theorem truncRV_isBoundedLip (n : ℕ) : IsBoundedLip (truncRV n) := by
  rw [isBoundedLip_iff]
  refine ⟨⟨(n : ℝ), fun x ↦ abs_truncRV_le n x⟩, ⟨1, ?_⟩⟩
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, truncRV_apply, truncRV_apply]
  have hmax : ∀ a b c : ℝ, |max a b - max a c| ≤ |b - c| := fun a b c ↦ by
    rcases le_total a b with hab | hab <;> rcases le_total a c with hac | hac <;>
      simp only [max_eq_left, max_eq_right, hab, hac] <;>
      rw [abs_le] <;> constructor <;> linarith [neg_abs_le (b - c), le_abs_self (b - c)]
  have hmin : ∀ a b c : ℝ, |min a b - min a c| ≤ |b - c| := fun a b c ↦ by
    rcases le_total a b with hab | hab <;> rcases le_total a c with hac | hac <;>
      simp only [min_eq_left, min_eq_right, hab, hac] <;>
      rw [abs_le] <;> constructor <;> linarith [neg_abs_le (b - c), le_abs_self (b - c)]
  exact (hmax _ _ _).trans (hmin _ _ _)

/-- `truncRV n` is continuous for every `n : ℕ`. -/
theorem continuous_truncRV (n : ℕ) : Continuous (truncRV n) :=
  (truncRV_isBoundedLip n).continuous

/-- `truncRV n` is Borel measurable for every `n : ℕ`. -/
@[fun_prop] theorem measurable_truncRV (n : ℕ) : Measurable (truncRV n) :=
  (continuous_truncRV n).measurable

/-- `truncRV n` bundled as a bounded continuous function `ℝ →ᵇ ℝ`. -/
@[expose] def truncRVBCF (n : ℕ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (truncRV n) (continuous_truncRV n) (n : ℝ)
    (fun x ↦ by simpa [Real.norm_eq_abs] using abs_truncRV_le n x)

/-- Pointwise evaluation of `truncRVBCF n`. -/
@[simp, grind =] theorem truncRVBCF_apply (n : ℕ) (x : ℝ) :
    truncRVBCF n x = truncRV n x := by
  rfl

/-- Norm bound `‖truncRVBCF n‖ ≤ n`. -/
theorem norm_truncRVBCF_le (n : ℕ) : ‖truncRVBCF n‖ ≤ (n : ℝ) :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (Nat.cast_nonneg n) _

end TruncationOperator

/-! ### 2. Truncated Upper/Lower Means and Convex-Compact Realization -/

section TruncatedMeans

/-- Upper truncated mean `overline{μ}_n := 𝔼^𝓟[(-n ∨ X₀) ∧ n]` on `CanonicalSpace`. -/
noncomputable def upperTruncMean (𝓟 : Set (Measure CanonicalSpace)) (n : ℕ) : ℝ :=
  ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (canonicalRV 0 ω))

/-- Function-level unfolding of `upperTruncMean 𝓟`. -/
theorem upperTruncMean_def (𝓟 : Set (Measure CanonicalSpace)) :
    upperTruncMean 𝓟 = fun n ↦
      ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (canonicalRV 0 ω)) := by
  rfl

/-- Pointwise evaluation of `upperTruncMean 𝓟 n`. -/
@[simp, grind =] theorem upperTruncMean_apply (𝓟 : Set (Measure CanonicalSpace)) (n : ℕ) :
    upperTruncMean 𝓟 n =
      ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (canonicalRV 0 ω)) := by
  rfl

/-- Lower truncated mean `underline{μ}_n := -𝔼^𝓟[(-n ∨ -X₀) ∧ n]` on `CanonicalSpace`. -/
noncomputable def lowerTruncMean (𝓟 : Set (Measure CanonicalSpace)) (n : ℕ) : ℝ :=
  -ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (-canonicalRV 0 ω))

/-- Function-level unfolding of `lowerTruncMean 𝓟`. -/
theorem lowerTruncMean_def (𝓟 : Set (Measure CanonicalSpace)) :
    lowerTruncMean 𝓟 = fun n ↦
      -ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (-canonicalRV 0 ω)) := by
  rfl

/-- Pointwise evaluation of `lowerTruncMean 𝓟 n`. -/
@[simp, grind =] theorem lowerTruncMean_apply (𝓟 : Set (Measure CanonicalSpace)) (n : ℕ) :
    lowerTruncMean 𝓟 n =
      -ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (-canonicalRV 0 ω)) := by
  rfl

/-- For any nonempty credal family `𝓟` of probability measures,
`lowerTruncMean 𝓟 n ≤ upperTruncMean 𝓟 n`. -/
theorem lowerTruncMean_le_upperTruncMean {𝓟 : Set (Measure CanonicalSpace)}
    (hne : 𝓟.Nonempty) (hprob : ∀ P ∈ 𝓟, IsProbabilityMeasure P) (n : ℕ) :
    lowerTruncMean 𝓟 n ≤ upperTruncMean 𝓟 n := by
  have hcont0 : Continuous (canonicalRV 0) := by
    rw [canonicalRV_def]; exact continuous_apply 0
  have hbdd_up : BddAbove ((fun Q : Measure CanonicalSpace ↦
      ∫ ω, truncRV n (canonicalRV 0 ω) ∂Q) '' 𝓟) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have := hprob Q hQ
    let ψ : CanonicalSpace →ᵇ ℝ := (truncRVBCF n).compContinuous ⟨canonicalRV 0, hcont0⟩
    have h1 : ∫ ω, truncRV n (canonicalRV 0 ω) ∂Q = ∫ ω, ψ ω ∂Q := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q ψ).trans
      ((BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_truncRVBCF_le n)))
  have hbdd_neg : BddAbove ((fun Q : Measure CanonicalSpace ↦
      ∫ ω, truncRV n (-canonicalRV 0 ω) ∂Q) '' 𝓟) := by
    refine ⟨(n : ℝ), ?_⟩
    rintro _ ⟨Q, hQ, rfl⟩
    dsimp only
    have := hprob Q hQ
    let ψ : CanonicalSpace →ᵇ ℝ :=
      (truncRVBCF n).compContinuous ⟨fun ω ↦ -canonicalRV 0 ω, hcont0.neg⟩
    have h1 : ∫ ω, truncRV n (-canonicalRV 0 ω) ∂Q = ∫ ω, ψ ω ∂Q := rfl
    rw [h1]
    exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q ψ).trans
      ((BoundedContinuousFunction.norm_compContinuous_le _ _).trans (norm_truncRVBCF_le n)))
  obtain ⟨P, hP⟩ := hne
  have := hprob P hP
  have h1 : ∫ ω, truncRV n (canonicalRV 0 ω) ∂P ≤ upperTruncMean 𝓟 n :=
    le_upperExpectation_of_mem hbdd_up hP
  have h2 : ∫ ω, truncRV n (-canonicalRV 0 ω) ∂P ≤
      ProbabilityTheory.upperExpectation 𝓟 (fun ω ↦ truncRV n (-canonicalRV 0 ω)) :=
    le_upperExpectation_of_mem hbdd_neg hP
  have hneg_eq : (fun ω ↦ truncRV n (-canonicalRV 0 ω)) =
      fun ω ↦ -truncRV n (canonicalRV 0 ω) := by
    ext ω; exact truncRV_neg n (canonicalRV 0 ω)
  rw [hneg_eq, integral_neg] at h2
  rw [← hneg_eq] at h2
  rw [lowerTruncMean_apply]
  linarith

/-- Under `canonicalIIDLawSet 𝓟₀`, the upper expectation of `φ(Xᵢ)` coincides with the marginal
upper expectation `upperExpectation 𝓟₀ φ` for every `φ : ℝ →ᵇ ℝ` and `i : ℕ`. -/
theorem upperExpectation_canonicalIIDLawSet_comp_canonicalRV
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) (φ : ℝ →ᵇ ℝ) (i : ℕ) :
    ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ φ (canonicalRV i ω)) =
      ProbabilityTheory.upperExpectation 𝓟₀ φ := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  have hconti : Continuous (canonicalRV i) := by
    rw [canonicalRV_def]; exact continuous_apply i
  apply le_antisymm
  · rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
    obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
    let Q := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
    have : IsProbabilityMeasure Q := inferInstance
    cases i with
    | zero =>
      have hmarg : Q.map (canonicalRV 0) = μ₀ := by
        have hcomp : canonicalRV 0 =
            (fun x : Π _ : Finset.Iic 0, ℝ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
              Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0 := by
          ext ω; rw [canonicalRV_apply]; rfl
        change (ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ).map
          (canonicalRV 0) = μ₀
        rw [hcomp,
          ← Measure.map_map (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
            (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) 0),
          map_frestrictLe_trajMeasure_eq μ₀ κ 0,
          ProbabilityTheory.Kernel.partialTraj_self, Measure.id_comp,
          Measure.map_map (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
            (MeasurableEquiv.measurable _)]
        have hid : ((fun f : Π _ : Finset.Iic 0, ℝ ↦ f ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
            (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℝ).symm) = id := by
          ext x; rfl
        rw [hid, Measure.map_id]
      have hint : ∫ ω, φ (canonicalRV 0 ω) ∂Q = ∫ x, φ x ∂μ₀ := by
        rw [← hmarg, integral_map (measurable_canonicalRV 0).aemeasurable
          φ.continuous.aestronglyMeasurable]
      change ∫ ω, φ (canonicalRV 0 ω) ∂Q ≤ ProbabilityTheory.upperExpectation 𝓟₀ φ
      rw [hint]
      exact le_upperExpectation_of_mem (bddAbove_image_integral_bcf hprob φ) hμ₀_mem
    | succ m =>
      have hint_cond : ∫ ω, φ (canonicalRV (m + 1) ω) ∂Q =
          ∫ ω, MeasureTheory.condExp (canonicalFiltration (m + 1)) Q
            (fun ω' ↦ φ (canonicalRV (m + 1) ω')) ω ∂Q :=
        (integral_condExp (canonicalFiltration_le (m + 1))).symm
      change ∫ ω, φ (canonicalRV (m + 1) ω) ∂Q ≤ ProbabilityTheory.upperExpectation 𝓟₀ φ
      rw [hint_cond]
      have hae_le : MeasureTheory.condExp (canonicalFiltration (m + 1)) Q
          (fun ω' ↦ φ (canonicalRV (m + 1) ω')) ≤ᵐ[Q]
          fun _ ↦ ProbabilityTheory.upperExpectation 𝓟₀ φ := by
        filter_upwards [condExp_canonicalFiltration_succ_trajMeasure μ₀ κ φ m] with ω hω
        rw [hω]
        have hν_mem : κ m (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m ω) ∈ 𝓟₀ := hκ_mem m _
        exact le_upperExpectation_of_mem (bddAbove_image_integral_bcf hprob φ) hν_mem
      calc ∫ ω, MeasureTheory.condExp (canonicalFiltration (m + 1)) Q
            (fun ω' ↦ φ (canonicalRV (m + 1) ω')) ω ∂Q
        _ ≤ ∫ _ : CanonicalSpace, ProbabilityTheory.upperExpectation 𝓟₀ φ ∂Q :=
            integral_mono_ae integrable_condExp (integrable_const _) hae_le
        _ = ProbabilityTheory.upperExpectation 𝓟₀ φ := by simp [probReal_univ]
  · rw [ProbabilityTheory.upperExpectation_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    dsimp only
    have hν_prob : IsProbabilityMeasure ν := hprob ν hν
    let P_ν := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)
    have hP_ν_mem : P_ν ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν hν_prob
    have hint : ∫ x, φ x ∂ν = ∫ ω, φ (canonicalRV i ω) ∂P_ν := by
      rw [← map_canonicalRV_trajMeasure_const ν i,
        integral_map (measurable_canonicalRV i).aemeasurable φ.continuous.aestronglyMeasurable]
    rw [hint]
    have hbdd : BddAbove ((fun Q : Measure CanonicalSpace ↦
        ∫ ω, φ (canonicalRV i ω) ∂Q) '' 𝓟) := by
      refine ⟨‖φ‖, ?_⟩
      rintro _ ⟨Q, hQ, rfl⟩
      dsimp only
      have := h𝓟_prob Q hQ
      let ψ : CanonicalSpace →ᵇ ℝ := φ.compContinuous ⟨canonicalRV i, hconti⟩
      have h1 : ∫ ω, φ (canonicalRV i ω) ∂Q = ∫ ω, ψ ω ∂Q := rfl
      rw [h1]
      exact (le_abs_self _).trans ((abs_integral_bcf_le_norm Q ψ).trans
        (BoundedContinuousFunction.norm_compContinuous_le _ _))
    exact le_upperExpectation_of_mem hbdd hP_ν_mem

/-- Under `canonicalIIDLawSet 𝓟₀`, the upper capacity of `{ω | canonicalRV i ω ∈ B}` coincides
with `upperProb 𝓟₀ B` for every Borel set `B : Set ℝ` and `i : ℕ`. -/
theorem upperProb_canonicalIIDLawSet_canonicalRV_mem
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    {B : Set ℝ} (hB : MeasurableSet B) (i : ℕ) :
    ProbabilityTheory.upperProb (canonicalIIDLawSet 𝓟₀) {ω | canonicalRV i ω ∈ B} =
      ProbabilityTheory.upperProb 𝓟₀ B := by
  let 𝓟 := canonicalIIDLawSet 𝓟₀
  have h𝓟_ne : 𝓟.Nonempty := by
    dsimp only [𝓟]; rw [canonicalIIDLawSet_def]
    exact nonempty_canonicalLawSet (fun _ ↦ hne) (fun _ ↦ hprob)
  have h𝓟_prob : ∀ P ∈ 𝓟, IsProbabilityMeasure P := fun P hP ↦ by
    dsimp only [𝓟] at hP; rw [canonicalIIDLawSet_def] at hP
    exact isProbabilityMeasure_of_mem_canonicalLawSet hP
  apply le_antisymm
  · rw [ProbabilityTheory.upperProb_apply]
    refine csSup_le (h𝓟_ne.image _) ?_
    rintro _ ⟨P, hP, rfl⟩
    dsimp only
    rw [mem_canonicalIIDLawSet_iff, mem_canonicalLawSet_iff] at hP
    obtain ⟨μ₀, hμ₀_prob, κ, hκ_markov, hμ₀_mem, hκ_mem, rfl⟩ := hP
    let Q := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) μ₀ κ
    have : IsProbabilityMeasure Q := inferInstance
    cases i with
    | zero =>
      let A0 : Set (Π _ : Finset.Iic 0, ℝ) :=
        {y | y ⟨0, Finset.mem_Iic.mpr le_rfl⟩ ∈ B}
      have hA0 : MeasurableSet A0 :=
        hB.preimage (measurable_pi_apply (⟨0, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic 0))
      have hpre0 : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) 0 ⁻¹' A0 =
          {ω : CanonicalSpace | canonicalRV 0 ω ∈ B} := by
        ext ω; simp [A0, canonicalRV_apply]
      change Q.real {ω : CanonicalSpace | canonicalRV 0 ω ∈ B} ≤ ProbabilityTheory.upperProb 𝓟₀ B
      rw [← hpre0, canonicalLawSet_cylinder_real_zero μ₀ κ hA0]
      have hind : (fun x₀ : ℝ ↦ A0.indicator (1 : (Π _ : Finset.Iic 0, ℝ) → ℝ)
          (fun _ : Finset.Iic 0 ↦ x₀)) = B.indicator (1 : ℝ → ℝ) := by
        ext x₀; by_cases hx : x₀ ∈ B <;> simp [A0, hx]
      rw [hind, integral_indicator_one hB]
      exact le_upperProb_of_mem hprob hμ₀_mem B
    | succ m =>
      let Am : Set (Π _ : Finset.Iic (m + 1), ℝ) :=
        {y | y ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ ∈ B}
      have hAm : MeasurableSet Am :=
        hB.preimage (measurable_pi_apply (⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic (m + 1)))
      have hprem : Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) (m + 1) ⁻¹' Am =
          {ω : CanonicalSpace | canonicalRV (m + 1) ω ∈ B} := by
        ext ω; simp [Am, canonicalRV_apply]
      change Q.real {ω : CanonicalSpace | canonicalRV (m + 1) ω ∈ B} ≤
        ProbabilityTheory.upperProb 𝓟₀ B
      rw [← hprem, canonicalLawSet_cylinder_real_succ μ₀ κ m hAm]
      let Pm := Q.map (Preorder.frestrictLe (π := fun _ : ℕ ↦ ℝ) m)
      have : IsProbabilityMeasure Pm :=
        (Measure.isProbabilityMeasure_map_iff
          (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ ℝ) m).aemeasurable).mpr inferInstance
      have hinner : ∀ x : Π _ : Finset.Iic m, ℝ,
          ∫ z, Am.indicator (1 : (Π _ : Finset.Iic (m + 1), ℝ) → ℝ)
            (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)) ∂(κ m x) =
            (κ m x).real B := by
        intro x
        have hind_z : (fun z : ℝ ↦ Am.indicator (1 : (Π _ : Finset.Iic (m + 1), ℝ) → ℝ)
            (IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z))) =
            B.indicator (1 : ℝ → ℝ) := by
          ext z
          have heval : IicProdIoc (X := fun _ : ℕ ↦ ℝ) m (m + 1)
              (x, MeasurableEquiv.piSingleton (X := fun _ : ℕ ↦ ℝ) m z)
              ⟨m + 1, Finset.mem_Iic.mpr le_rfl⟩ = z := by
            simp [IicProdIoc_def, MeasurableEquiv.piSingleton]
          by_cases hz : z ∈ B <;> simp [Am, heval, hz]
        rw [hind_z, integral_indicator_one hB]
      simp_rw [hinner]
      have hmeas_outer : Measurable (fun x : Π _ : Finset.Iic m, ℝ ↦ (κ m x).real B) :=
        ENNReal.measurable_toReal.comp (Kernel.measurable_coe _ hB)
      have hint_outer : Integrable (fun x : Π _ : Finset.Iic m, ℝ ↦ (κ m x).real B) Pm :=
        Integrable.of_bound hmeas_outer.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
            exact (measureReal_mono (subset_univ B)).trans_eq probReal_univ)
      calc ∫ x, (κ m x).real B ∂Pm
        _ ≤ ∫ _ : Π _ : Finset.Iic m, ℝ, ProbabilityTheory.upperProb 𝓟₀ B ∂Pm :=
            integral_mono hint_outer (integrable_const _) fun x ↦
              le_upperProb_of_mem hprob (hκ_mem m x) B
        _ = ProbabilityTheory.upperProb 𝓟₀ B := by simp [probReal_univ]
  · rw [ProbabilityTheory.upperProb_apply]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨ν, hν, rfl⟩
    dsimp only
    have hν_prob : IsProbabilityMeasure ν := hprob ν hν
    let P_ν := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ ℝ) ν
      (fun m ↦ ProbabilityTheory.Kernel.const (Π _ : Finset.Iic m, ℝ) ν)
    have hP_ν_mem : P_ν ∈ 𝓟 := productMeasure_mem_canonicalIIDLawSet hν hν_prob
    have hreal : ν.real B = P_ν.real {ω | canonicalRV i ω ∈ B} := by
      rw [← map_canonicalRV_trajMeasure_const ν i, Measure.real_def, Measure.real_def,
        Measure.map_apply (measurable_canonicalRV i) hB]
      rfl
    rw [hreal]
    exact le_upperProb_of_mem h𝓟_prob hP_ν_mem _

/-- For every `i : ℕ`,
`upperExpectation (canonicalIIDLawSet 𝓟₀) (fun ω ↦ truncRV n (canonicalRV i ω))`
equals `upperTruncMean (canonicalIIDLawSet 𝓟₀) n`. -/
theorem upperExpectation_canonicalIIDLawSet_truncRV
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) (n i : ℕ) :
    ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ truncRV n (canonicalRV i ω)) =
      upperTruncMean (canonicalIIDLawSet 𝓟₀) n := by
  have h1 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob (truncRVBCF n) i
  have h0 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob (truncRVBCF n) 0
  exact h1.trans h0.symm

/-- For every `i : ℕ`,
`-upperExpectation (canonicalIIDLawSet 𝓟₀) (fun ω ↦ truncRV n (-canonicalRV i ω))`
equals `lowerTruncMean (canonicalIIDLawSet 𝓟₀) n`. -/
theorem neg_upperExpectation_canonicalIIDLawSet_truncRV_neg
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν) (n i : ℕ) :
    -ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ truncRV n (-canonicalRV i ω)) =
      lowerTruncMean (canonicalIIDLawSet 𝓟₀) n := by
  let ψ : ℝ →ᵇ ℝ := (truncRVBCF n).compContinuous ⟨Neg.neg, continuous_neg⟩
  have h1 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ i
  have h0 := upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ 0
  have heq : ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ truncRV n (-canonicalRV i ω)) =
      ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ truncRV n (-canonicalRV 0 ω)) := h1.trans h0.symm
  rw [heq, lowerTruncMean_apply]

/-- When `𝓟₀ : Set (Measure ℝ)` is nonempty, convex, consists of probability measures, and is
narrowly compact, every `μ ∈ [lowerTruncMean (canonicalIIDLawSet 𝓟₀) n, upperTruncMean ... n]`
is realized as `∫ x, truncRV n x ∂ν` for some `ν ∈ 𝓟₀`. -/
theorem exists_mem_canonicalIIDLawSet_integral_truncRV_eq
    {𝓟₀ : Set (Measure ℝ)} (hne : 𝓟₀.Nonempty)
    (hprob : ∀ ν ∈ 𝓟₀, IsProbabilityMeasure ν)
    (hconv : Convex ℝ≥0 𝓟₀)
    (hcomp : IsCompact {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀})
    (n : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Icc (lowerTruncMean (canonicalIIDLawSet 𝓟₀) n)
      (upperTruncMean (canonicalIIDLawSet 𝓟₀) n)) :
    ∃ ν ∈ 𝓟₀, IsProbabilityMeasure ν ∧ ∫ x, truncRV n x ∂ν = μ := by
  let K : Set (ProbabilityMeasure ℝ) := {ν : ProbabilityMeasure ℝ | (ν : Measure ℝ) ∈ 𝓟₀}
  have hK_ne : K.Nonempty := by
    obtain ⟨ν₀, hν₀⟩ := hne
    exact ⟨⟨ν₀, hprob ν₀ hν₀⟩, hν₀⟩
  let F : ProbabilityMeasure ℝ → ℝ := fun ν ↦ ∫ x, truncRV n x ∂(ν : Measure ℝ)
  have hF_cont : Continuous F := by
    have hc := ProbabilityMeasure.continuous_integral_boundedContinuousFunction (truncRVBCF n)
    simpa [F] using hc
  have hFK_comp : IsCompact (F '' K) := hcomp.image hF_cont
  have hFK_ne : (F '' K).Nonempty := hK_ne.image F
  have hFK_conv : Convex ℝ (F '' K) := by
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
    let a' : ℝ≥0 := ⟨a, ha⟩
    let b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := by ext; exact hab
    let ν_mix : Measure ℝ := a' • (ν₁ : Measure ℝ) + b' • (ν₂ : Measure ℝ)
    have hν_mix_mem : ν_mix ∈ 𝓟₀ := hconv hν₁ hν₂ ha hb hab'
    have hν_mix_prob : IsProbabilityMeasure ν_mix := by
      refine ⟨?_⟩
      simp only [ν_mix, add_apply, smul_apply, measure_univ]
      rw [ENNReal.smul_def, ENNReal.smul_def, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
      exact_mod_cast hab'
    have hint1 : Integrable (truncRV n) (ν₁ : Measure ℝ) :=
      (truncRVBCF n).integrable (ν₁ : Measure ℝ)
    have hint2 : Integrable (truncRV n) (ν₂ : Measure ℝ) :=
      (truncRVBCF n).integrable (ν₂ : Measure ℝ)
    refine ⟨⟨ν_mix, hν_mix_prob⟩, hν_mix_mem, ?_⟩
    have hsmul1 : a' • (ν₁ : Measure ℝ) = (a' : ℝ≥0∞) • (ν₁ : Measure ℝ) := rfl
    have hsmul2 : b' • (ν₂ : Measure ℝ) = (b' : ℝ≥0∞) • (ν₂ : Measure ℝ) := rfl
    simp only [F, ProbabilityMeasure.coe_mk, ν_mix]
    rw [hsmul1, hsmul2, integral_add_measure (hint1.smul_measure ENNReal.coe_ne_top)
          (hint2.smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure]
    simp only [ENNReal.coe_toReal, smul_eq_mul]
    rfl
  have hsup_eq : upperTruncMean (canonicalIIDLawSet 𝓟₀) n = sSup (F '' K) := by
    rw [upperTruncMean_apply]
    change ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
      (fun ω ↦ (truncRVBCF n) (canonicalRV 0 ω)) = sSup (F '' K)
    rw [upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob (truncRVBCF n) 0,
      ProbabilityTheory.upperExpectation_apply]
    congr 1
    ext y
    simp only [Set.mem_image, F, K, Set.mem_ofPred_eq, truncRVBCF_apply]
    constructor
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨⟨ν, hprob ν hν⟩, hν, rfl⟩
    · rintro ⟨ν, hν, rfl⟩
      exact ⟨(ν : Measure ℝ), hν, rfl⟩
  have hinf_eq : lowerTruncMean (canonicalIIDLawSet 𝓟₀) n = sInf (F '' K) := by
    let ψ : ℝ →ᵇ ℝ := (truncRVBCF n).compContinuous ⟨Neg.neg, continuous_neg⟩
    have hneg_int : ∀ ν : Measure ℝ, ∫ x, truncRV n (-x) ∂ν = -∫ x, truncRV n x ∂ν := fun ν ↦ by
      have hfn : (fun x : ℝ ↦ truncRV n (-x)) = fun x : ℝ ↦ -truncRV n x := by
        ext x; exact truncRV_neg n x
      rw [hfn, integral_neg]
    have h1 : ProbabilityTheory.upperExpectation (canonicalIIDLawSet 𝓟₀)
        (fun ω ↦ truncRV n (-canonicalRV 0 ω)) =
        ProbabilityTheory.upperExpectation 𝓟₀ ψ :=
      upperExpectation_canonicalIIDLawSet_comp_canonicalRV hne hprob ψ 0
    apply le_antisymm
    · refine le_csInf hFK_ne ?_
      rintro _ ⟨ν, hν, rfl⟩
      dsimp only [F]
      rw [lowerTruncMean_apply, h1, neg_le, ProbabilityTheory.upperExpectation_apply]
      have hbdd : BddAbove ((fun Q : Measure ℝ ↦ ∫ x, ψ x ∂Q) '' 𝓟₀) :=
        bddAbove_image_integral_bcf hprob ψ
      have heq_neg : -∫ x, truncRV n x ∂(ν : Measure ℝ) = ∫ x, ψ x ∂(ν : Measure ℝ) :=
        (hneg_int (ν : Measure ℝ)).symm
      rw [heq_neg]
      exact le_csSup hbdd ⟨(ν : Measure ℝ), hν, rfl⟩
    · rw [lowerTruncMean_apply, h1, le_neg, ProbabilityTheory.upperExpectation_apply]
      refine csSup_le (hne.image _) ?_
      rintro _ ⟨ν, hν, rfl⟩
      dsimp only
      have heq_neg : ∫ x, ψ x ∂ν = -∫ x, truncRV n x ∂ν := hneg_int ν
      rw [heq_neg, neg_le_neg_iff]
      exact csInf_le hFK_comp.bddBelow ⟨⟨ν, hprob ν hν⟩, hν, rfl⟩
  rw [hinf_eq, hsup_eq] at hμ
  have hmem_FK : μ ∈ F '' K :=
    hFK_conv.ordConnected.out (hFK_comp.sInf_mem hFK_ne) (hFK_comp.sSup_mem hFK_ne) hμ
  obtain ⟨ν, hν_mem, hFν⟩ := hmem_FK
  exact ⟨(ν : Measure ℝ), hν_mem, ν.2, hFν⟩

end TruncatedMeans

end Papers.arxiv_2106_00902

end
