module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hampus Engsner, "Least Squares Monte Carlo
   applied to Dynamic Monetary Utility Functions", arXiv:2101.10947 (v2),
   https://arxiv.org/abs/2101.10947. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2101_10947.Defs

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw

/-!
# Conditional $L^2$-Norm Calculus, Projection Optimality, and Cost-of-Capital Utility

This module develops the conditional $L^2$-norm calculus, normal-equation optimality of the
population $L^2$ projection, and the Cost-of-Capital dynamic utility properties from Sections 3.1
and 6 of Hampus Engsner, *Least Squares Monte Carlo applied to Dynamic Monetary Utility Functions*
(`arXiv:2101.10947v2`):

1. **Conditional $L^2$-norm calculus and orthogonal projection optimality**: Minkowski triangle
   inequality `condL2Norm_add_le`, `condL2Norm_sub_le`, scalar homogeneity `condL2Norm_const_smul`,
   determinism under independence `condL2Norm_ae_eq_const_of_indep`, and normal-equation optimality
   `integral_sq_sub_idealProjection_le`.
2. **Cost-of-Capital utility structure and conditional $L^1$-Lipschitz bounds**: threshold
   monotonicity `monotone_costOfCapital_threshold` (Lemma 9), proof that
   `costOfCapitalUtility` forms a dynamic monetary utility function
   `costOfCapitalUtility_isDynamicMonetaryUtility`, and conditional-$L^1$ Lipschitz preservation
   `condL1Lipschitz_costOfCapitalUtility` (Lemma 4).

## Main declarations

* `Papers.arxiv_2101_10947.condL2Norm_add_le`,
  `Papers.arxiv_2101_10947.condL2Norm_sub_le`,
  `Papers.arxiv_2101_10947.condL2Norm_const_smul`,
  `Papers.arxiv_2101_10947.condL2Norm_ae_eq_const_of_indep`,
  `Papers.arxiv_2101_10947.integral_sq_sub_idealProjection_le`
* `Papers.arxiv_2101_10947.monotone_costOfCapital_threshold`,
  `Papers.arxiv_2101_10947.costOfCapitalUtility_isDynamicMonetaryUtility`,
  `Papers.arxiv_2101_10947.condL1Lipschitz_costOfCapitalUtility`

## Source correspondence

Source file: `HampusEngsner_20210412.tex` (`arXiv:2101.10947v2`):

* Lemma 4: `condL1Lipschitz_costOfCapitalUtility`.
* Lemma 9: `monotone_costOfCapital_threshold`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2101_10947

/-! ### Conditional $L^2$-Norm Calculus and Orthogonal Projection Optimality -/

section CondL2Calculus

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma integrable_sq_of_memLp_two {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ (Z ω) ^ 2) P := by
  simpa [Real.norm_eq_abs, sq_abs] using hZ.integrable_norm_rpow (by norm_num) (by norm_num)

private lemma integrable_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma integral_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    (∫ ω, ∑ i ∈ s, f i ω ∂P) = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P :=
      integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum' {ι : Type*} {P : Measure Ω} (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : MemLp (f a) 2 P := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 2 P :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = f a + fun ω ↦ ∑ i ∈ s, f i ω := by
      ext ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma real_add_sq_le_rat_weighted (x y : ℝ) {q : ℚ} (hq : (0 : ℚ) < q) :
    (x + y) ^ 2 ≤ (1 + (q : ℝ)) * x ^ 2 + (1 + ((q : ℝ))⁻¹) * y ^ 2 := by
  have hq' : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hsq : 0 ≤ (Real.sqrt (q : ℝ) * x - (Real.sqrt (q : ℝ))⁻¹ * y) ^ 2 := sq_nonneg _
  have hmul : Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hq')
  have hsq1 : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt hq'.le
  have hsq2 : ((Real.sqrt (q : ℝ))⁻¹) ^ 2 = ((q : ℝ))⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hq'.le]
  calc (x + y) ^ 2 = x ^ 2 + 2 * x * y + y ^ 2 := by ring
    _ ≤ x ^ 2 + 2 * x * y + y ^ 2 +
          (Real.sqrt (q : ℝ) * x - (Real.sqrt (q : ℝ))⁻¹ * y) ^ 2 := le_add_of_nonneg_right hsq
    _ = (1 + Real.sqrt (q : ℝ) ^ 2) * x ^ 2 + (1 + ((Real.sqrt (q : ℝ))⁻¹) ^ 2) * y ^ 2 +
          2 * (1 - Real.sqrt (q : ℝ) * (Real.sqrt (q : ℝ))⁻¹) * (x * y) := by ring
    _ = (1 + (q : ℝ)) * x ^ 2 + (1 + ((q : ℝ))⁻¹) * y ^ 2 := by rw [hmul, hsq1, hsq2]; ring

private lemma real_sqrt_add_sq_le_of_forall_rat {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ q : ℚ, (0 : ℚ) < q → c ≤ (1 + (q : ℝ)) * a + (1 + ((q : ℝ))⁻¹) * b) :
    Real.sqrt c ≤ Real.sqrt a + Real.sqrt b := by
  suffices hsq : c ≤ (Real.sqrt a + Real.sqrt b) ^ 2 by
    calc Real.sqrt c ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt a + Real.sqrt b :=
        Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))
  by_cases ha0 : a = 0
  · subst ha0
    simp only [Real.sqrt_zero, zero_add, Real.sq_sqrt hb]
    by_contra hlt
    push Not at hlt
    have hdiff : 0 < c - b := sub_pos.mpr hlt
    by_cases hb0 : b = 0
    · subst hb0
      have h1 := h 1 zero_lt_one
      simp at h1
      linarith
    · obtain ⟨n, hn⟩ := exists_nat_gt (b / (c - b))
      have hnpos : (0 : ℚ) < (n : ℚ) + 1 := by exact_mod_cast Nat.succ_pos n
      have hq : c ≤ (1 + (((n : ℚ) + 1 : ℚ) : ℝ)⁻¹) * b := by
        simpa using h ((n : ℚ) + 1) hnpos
      have hnr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hinv : (((n : ℚ) + 1 : ℚ) : ℝ)⁻¹ * b < c - b := by
        push_cast
        rw [inv_mul_lt_iff₀ hnr]
        have h1 : b / (c - b) < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hdiff] at h1
        nlinarith
      linarith
  · by_cases hb0 : b = 0
    · subst hb0
      simp only [Real.sqrt_zero, add_zero, Real.sq_sqrt ha]
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < c - a := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (a / (c - a))
      have hnpos : (0 : ℚ) < 1 / ((n : ℚ) + 1) :=
        div_pos zero_lt_one (by exact_mod_cast Nat.succ_pos n)
      have hq : c ≤ (1 + ((1 / ((n : ℚ) + 1) : ℚ) : ℝ)) * a := by
        simpa using h (1 / ((n : ℚ) + 1)) hnpos
      have hnr : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hmul : ((1 / ((n : ℚ) + 1) : ℚ) : ℝ) * a < c - a := by
        push_cast
        rw [one_div, inv_mul_lt_iff₀ hnr]
        have h1 : a / (c - a) < (n : ℝ) + 1 := by linarith
        rw [div_lt_iff₀ hdiff] at h1
        nlinarith
      linarith
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      let r : ℝ := Real.sqrt b / Real.sqrt a
      have hrpos : 0 < r := div_pos (Real.sqrt_pos.mpr hbpos) (Real.sqrt_pos.mpr hapos)
      have hle_lim : c ≤ (1 + r) * a + (1 + r⁻¹) * b := by
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn (lt_add_of_pos_right r (div_pos hε hapos))
        have hq_pos : (0 : ℚ) < q := Rat.cast_pos.mp (hrpos.trans hq_gt)
        have hq_bound := h q hq_pos
        have hinv_le : ((q : ℝ))⁻¹ ≤ r⁻¹ := inv_anti₀ hrpos hq_gt.le
        have hqa_le : (1 + (q : ℝ)) * a ≤ (1 + r) * a + ε := by
          have h1 : ((q : ℝ) - r) * a < (ε / a) * a :=
            mul_lt_mul_of_pos_right (by linarith) hapos
          rw [div_mul_cancel₀ _ hapos.ne'] at h1
          linarith
        have hqb_le : (1 + ((q : ℝ))⁻¹) * b ≤ (1 + r⁻¹) * b :=
          mul_le_mul_of_nonneg_right (by linarith) hb
        linarith
      have hident : (1 + r) * a + (1 + r⁻¹) * b = (Real.sqrt a + Real.sqrt b) ^ 2 := by
        have hsa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
        have hsb : Real.sqrt b ≠ 0 := (Real.sqrt_pos.mpr hbpos).ne'
        calc (1 + r) * a + (1 + r⁻¹) * b
            = (1 + Real.sqrt b / Real.sqrt a) * (Real.sqrt a ^ 2) +
                (1 + Real.sqrt a / Real.sqrt b) * (Real.sqrt b ^ 2) := by
              dsimp [r]
              rw [inv_div, Real.sq_sqrt ha, Real.sq_sqrt hb]
          _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by
              field_simp [hsa, hsb]
              ring
      linarith

/-- Conditional Minkowski $L^2$-triangle inequality for `condL2Norm`:
`‖X + Y‖_2 ≤ ‖X‖_2 + ‖Y‖_2` almost surely. -/
theorem condL2Norm_add_le {P : Measure Ω} {mH0 : MeasurableSpace Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    condL2Norm P mH0 (X + Y) ≤ᵐ[P] condL2Norm P mH0 X + condL2Norm P mH0 Y := by
  have hX2 : Integrable (fun ω ↦ (X ω) ^ 2) P := integrable_sq_of_memLp_two hX
  have hY2 : Integrable (fun ω ↦ (Y ω) ^ 2) P := integrable_sq_of_memLp_two hY
  have hXY2 : Integrable (fun ω ↦ ((X + Y) ω) ^ 2) P := integrable_sq_of_memLp_two (hX.add hY)
  have hnonnegX : 0 ≤ᵐ[P] P[fun ω ↦ (X ω) ^ 2 | mH0] :=
    condExp_nonneg (ae_of_all P fun ω ↦ sq_nonneg (X ω))
  have hnonnegY : 0 ≤ᵐ[P] P[fun ω ↦ (Y ω) ^ 2 | mH0] :=
    condExp_nonneg (ae_of_all P fun ω ↦ sq_nonneg (Y ω))
  have hrat : ∀ q : ℚ, (0 : ℚ) < q →
      P[fun ω ↦ ((X + Y) ω) ^ 2 | mH0] ≤ᵐ[P]
        (1 + (q : ℝ)) • P[fun ω ↦ (X ω) ^ 2 | mH0] +
          (1 + ((q : ℝ))⁻¹) • P[fun ω ↦ (Y ω) ^ 2 | mH0] := by
    intro q hq
    have hX2s : Integrable ((1 + (q : ℝ)) • fun ω ↦ (X ω) ^ 2) P := hX2.smul (1 + (q : ℝ))
    have hY2s : Integrable ((1 + ((q : ℝ))⁻¹) • fun ω ↦ (Y ω) ^ 2) P :=
      hY2.smul (1 + ((q : ℝ))⁻¹)
    have hmono := condExp_mono (m := mH0) hXY2 (hX2s.add hY2s)
      (ae_of_all P fun ω ↦ by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
          real_add_sq_le_rat_weighted (X ω) (Y ω) hq)
    filter_upwards [hmono, condExp_add hX2s hY2s mH0,
      condExp_smul (1 + (q : ℝ)) (fun ω ↦ (X ω) ^ 2) mH0,
      condExp_smul (1 + ((q : ℝ))⁻¹) (fun ω ↦ (Y ω) ^ 2) mH0] with ω h1 h2 h3 h4
    simpa [h2, h3, h4, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using h1
  have hrat_all : ∀ᵐ ω ∂P, ∀ q : ℚ, (0 : ℚ) < q →
      P[fun ω' ↦ ((X + Y) ω') ^ 2 | mH0] ω ≤
        (1 + (q : ℝ)) * P[fun ω' ↦ (X ω') ^ 2 | mH0] ω +
          (1 + ((q : ℝ))⁻¹) * P[fun ω' ↦ (Y ω') ^ 2 | mH0] ω := by
    rw [ae_all_iff]
    intro q
    by_cases hq : (0 : ℚ) < q
    · filter_upwards [hrat q hq] with ω hω _ using hω
    · exact ae_of_all P fun _ hq' ↦ absurd hq' hq
  filter_upwards [hnonnegX, hnonnegY, hrat_all] with ω ha hb hq
  simp only [condL2Norm_apply, Pi.add_apply]
  exact real_sqrt_add_sq_le_of_forall_rat ha hb hq

/-- Conditional $L^2$-triangle inequality for subtraction:
`‖X - Z‖_2 ≤ ‖X - Y‖_2 + ‖Y - Z‖_2` almost surely. -/
theorem condL2Norm_sub_le {P : Measure Ω} {mH0 : MeasurableSpace Ω}
    {X Y Z : Ω → ℝ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (hZ : MemLp Z 2 P) :
    condL2Norm P mH0 (X - Z) ≤ᵐ[P] condL2Norm P mH0 (X - Y) + condL2Norm P mH0 (Y - Z) := by
  have heq : X - Z = (X - Y) + (Y - Z) := by ext ω; simp
  rw [heq]
  exact condL2Norm_add_le (hX.sub hY) (hY.sub hZ)

/-- Homogeneity of `condL2Norm` under scalar multiplication:
`‖c • X‖_2 = |c| * ‖X‖_2` almost surely. -/
theorem condL2Norm_const_smul {P : Measure Ω} {mH0 : MeasurableSpace Ω}
    (c : ℝ) (X : Ω → ℝ) :
    condL2Norm P mH0 (c • X) =ᵐ[P] fun ω ↦ |c| * condL2Norm P mH0 X ω := by
  have hmul : (fun ω ↦ ((c • X) ω) ^ 2) = c ^ 2 • fun ω ↦ (X ω) ^ 2 := by
    ext ω; simp [Pi.smul_apply, smul_eq_mul]; ring
  filter_upwards [condExp_smul (c ^ 2) (fun ω ↦ (X ω) ^ 2) mH0] with ω hω
  simp only [condL2Norm_apply, hmul]
  have hce : P[c ^ 2 • fun ω' ↦ (X ω') ^ 2 | mH0] ω =
      c ^ 2 * P[fun ω' ↦ (X ω') ^ 2 | mH0] ω := by
    simpa [Pi.smul_apply, smul_eq_mul] using hω
  rw [hce, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- When `Z` is independent of `mH0`, `condL2Norm P mH0 Z` is almost surely equal to the
deterministic constant `(∫ ω, (Z ω)^2 ∂P)^{1/2}`. -/
theorem condL2Norm_ae_eq_const_of_indep {P : Measure Ω} [IsProbabilityMeasure P]
    {mH0 : MeasurableSpace Ω} (hm : mH0 ≤ m0) {Z : Ω → ℝ} (hZ : MemLp Z 2 P)
    (hindep : Indep mH0 (MeasurableSpace.comap Z inferInstance) P) :
    condL2Norm P mH0 Z =ᵐ[P] fun _ ↦ Real.sqrt (∫ ω, (Z ω) ^ 2 ∂P) := by
  have hce : (fun _ : Ω ↦ ∫ ω', (Z ω') ^ 2 ∂P) =ᵐ[P] P[fun ω ↦ (Z ω) ^ 2 | mH0] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm (integrable_sq_of_memLp_two hZ)
      (fun _ _ _ ↦ integrableOn_const (hs := measure_ne_top P _)) ?_
      (aestronglyMeasurable_const (m := mH0))
    intro s hs _
    have hind := hindep.setIntegral_eq_mul hm hZ.aemeasurable hs
      ((continuous_pow 2).aestronglyMeasurable)
    rw [hind, setIntegral_const, smul_eq_mul]
  filter_upwards [hce.symm] with ω hω
  simp [condL2Norm_apply, hω]

/-- **Normal-equation optimality of `idealProjection`**: if `idealGramMatrix P Φt St N` is
positive definite (`PosDef`), then `idealProjection P Φt St N Zt` minimizes the $L^2(\mathbb{P})$
distance to `Zt` over `approxSubspace Φt St N`. -/
theorem integral_sq_sub_idealProjection_le {P : Measure Ω} {d : ℕ}
    (Φt : ℕ → (Fin d → ℝ) → ℝ) (St : Ω → Fin d → ℝ) (N : ℕ) {Zt : Ω → ℝ}
    (hbasis : ∀ j : Fin (N + 1), MemLp (fun ω ↦ basisVec Φt N (St ω) j) 2 P)
    (hZt : MemLp Zt 2 P) (hpos : (idealGramMatrix P Φt St N).PosDef)
    (γ : Fin (N + 1) → ℝ) :
    ∫ ω, (Zt ω - idealProjection P Φt St N Zt ω) ^ 2 ∂P ≤
      ∫ ω, (Zt ω - ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j) ^ 2 ∂P := by
  let β := idealBeta P Φt St N Zt
  have hunit : IsUnit (idealGramMatrix P Φt St N).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hpos.isUnit
  have hnorm_eq : idealGramMatrix P Φt St N *ᵥ β = idealCrossVec P Φt St N Zt := by
    dsimp [β]
    rw [idealBeta_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have horth : ∀ j : Fin (N + 1),
      ∫ ω, basisVec Φt N (St ω) j * (Zt ω - idealProjection P Φt St N Zt ω) ∂P = 0 := by
    intro j
    have hj := congrFun hnorm_eq j
    simp only [Matrix.mulVec, dotProduct, idealGramMatrix_apply, idealCrossVec_apply] at hj
    have hint1 : ∀ k : Fin (N + 1),
        Integrable (fun ω ↦ basisVec Φt N (St ω) j * (β k * basisVec Φt N (St ω) k)) P := by
      intro k
      have hjk := (hbasis j).integrable_mul (hbasis k)
      simpa [mul_left_comm, mul_assoc] using hjk.const_mul (β k)
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin (N + 1),
        basisVec Φt N (St ω) j * (β k * basisVec Φt N (St ω) k)) P :=
      integrable_finset_sum' Finset.univ fun k _ ↦ hint1 k
    have hprod_int : Integrable (fun ω ↦ basisVec Φt N (St ω) j * Zt ω) P :=
      (hbasis j).integrable_mul hZt
    have hexpand : (fun ω ↦ basisVec Φt N (St ω) j * (Zt ω - idealProjection P Φt St N Zt ω)) =
        fun ω ↦ basisVec Φt N (St ω) j * Zt ω -
          ∑ k : Fin (N + 1), basisVec Φt N (St ω) j * (β k * basisVec Φt N (St ω) k) := by
      ext ω
      simp only [idealProjection_apply, β, mul_sub, Finset.mul_sum]
    rw [hexpand, integral_sub hprod_int hsum_int,
      integral_finset_sum' Finset.univ (fun k _ ↦ hint1 k)]
    have hswap : ∀ k : Fin (N + 1),
        (∫ ω, basisVec Φt N (St ω) j * (β k * basisVec Φt N (St ω) k) ∂P) =
          (∫ ω, basisVec Φt N (St ω) j * basisVec Φt N (St ω) k ∂P) * β k := by
      intro k
      have hfun : (fun ω ↦ basisVec Φt N (St ω) j * (β k * basisVec Φt N (St ω) k)) =
          fun ω ↦ β k * (basisVec Φt N (St ω) j * basisVec Φt N (St ω) k) := by
        ext ω; ring
      rw [hfun, integral_const_mul, mul_comm]
    simp_rw [hswap]
    linarith
  let Phat : Ω → ℝ := idealProjection P Φt St N Zt
  let B : Ω → ℝ := fun ω ↦ ∑ j : Fin (N + 1), γ j * basisVec Φt N (St ω) j
  have hPhat_L2 : MemLp Phat 2 P :=
    memLp_finset_sum' Finset.univ fun j _ ↦ (hbasis j).const_mul (β j)
  have hB_L2 : MemLp B 2 P :=
    memLp_finset_sum' Finset.univ fun j _ ↦ (hbasis j).const_mul (γ j)
  have hres_L2 : MemLp (Zt - Phat) 2 P := hZt.sub hPhat_L2
  have hdiff_L2 : MemLp (Phat - B) 2 P := hPhat_L2.sub hB_L2
  have hcross : ∫ ω, (Zt ω - Phat ω) * (Phat ω - B ω) ∂P = 0 := by
    have hfun : (fun ω ↦ (Zt ω - Phat ω) * (Phat ω - B ω)) =
        fun ω ↦ ∑ j : Fin (N + 1),
          (β j - γ j) * (basisVec Φt N (St ω) j * (Zt ω - Phat ω)) := by
      ext ω
      simp only [Phat, B, idealProjection_apply, β, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hfun, integral_finset_sum' Finset.univ
      (f := fun j ω ↦ (β j - γ j) * (basisVec Φt N (St ω) j * (Zt ω - Phat ω)))
      (fun j _ ↦ ((hbasis j).integrable_mul hres_L2).const_mul (β j - γ j))]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, horth j, mul_zero]
  have hpyth : ∫ ω, (Zt ω - B ω) ^ 2 ∂P =
      (∫ ω, (Zt ω - Phat ω) ^ 2 ∂P) + ∫ ω, (Phat ω - B ω) ^ 2 ∂P := by
    let f1 : Ω → ℝ := fun ω ↦ (Zt ω - Phat ω) ^ 2
    let f2 : Ω → ℝ := fun ω ↦ (Phat ω - B ω) ^ 2
    let f3 : Ω → ℝ := fun ω ↦ 2 * ((Zt ω - Phat ω) * (Phat ω - B ω))
    have hsq : (fun ω ↦ (Zt ω - B ω) ^ 2) = (f1 + f2) + f3 := by
      ext ω; simp only [f1, f2, f3, Pi.add_apply]; ring
    have h1 : Integrable f1 P := integrable_sq_of_memLp_two hres_L2
    have h2 : Integrable f2 P := integrable_sq_of_memLp_two hdiff_L2
    have h3 : Integrable f3 P := (hres_L2.integrable_mul hdiff_L2).const_mul 2
    have hadd123 : integral P (f1 + f2 + f3) = ∫ ω, (f1 + f2) ω + f3 ω ∂P := rfl
    have hadd12 : integral P (f1 + f2) = ∫ ω, f1 ω + f2 ω ∂P := rfl
    rw [hsq, hadd123, integral_add (h1.add h2) h3, hadd12, integral_add h1 h2,
      integral_const_mul, hcross]
    dsimp [f1, f2]
    ring
  have hnonneg : 0 ≤ ∫ ω, (Phat ω - B ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  dsimp [Phat, B, β] at hpyth hnonneg
  simp only [idealProjection_apply] at hpyth hnonneg ⊢
  linarith

end CondL2Calculus

/-! ### Cost-of-Capital Utility Properties and $L^1$-Lipschitz Continuity -/

section CostOfCapitalProperties

variable {Ω : Type*} {m0 : MeasurableSpace Ω}

private lemma max_sub_zero_sub_le_of_le {r1 r2 x : ℝ} (h : r1 ≤ r2) :
    max (r2 - x) 0 - max (r1 - x) 0 ≤ r2 - r1 := by
  rcases le_or_gt r2 x with h2 | h2
  · have h1 : r1 ≤ x := h.trans h2
    simp [max_eq_right (sub_nonpos.mpr h2), max_eq_right (sub_nonpos.mpr h1), sub_nonneg.mpr h]
  · rcases le_or_gt r1 x with h1 | h1
    · simp [max_eq_left (sub_nonneg.mpr h2.le), max_eq_right (sub_nonpos.mpr h1)]
      linarith
    · simp [max_eq_left (sub_nonneg.mpr h2.le), max_eq_left (sub_nonneg.mpr h1.le)]

/-- **Threshold monotonicity (Lemma 9)**: for `R₁ ≤ R₂` a.s., `X ∈ L¹(ℙ)`, and
`0 ≤ η`,
$$R_1 - \frac{1}{1 + \eta} \mathbb{E}[(R_1 - X)^+ \mid \mathcal{H}_t] \le
  R_2 - \frac{1}{1 + \eta} \mathbb{E}[(R_2 - X)^+ \mid \mathcal{H}_t] \quad \text{a.s.}$$ -/
theorem monotone_costOfCapital_threshold {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {X R1 R2 : Ω → ℝ}
    (hX : Integrable X P) (hR1_meas : AEStronglyMeasurable[mHt] R1 P)
    (hR2_meas : AEStronglyMeasurable[mHt] R2 P) (hR1 : Integrable R1 P) (hR2 : Integrable R2 P)
    {η : ℝ} (hη : 0 ≤ η) (hle : R1 ≤ᵐ[P] R2) :
    (fun ω ↦ R1 ω - (1 / (1 + η)) * P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω) ≤ᵐ[P]
      (fun ω ↦ R2 ω - (1 / (1 + η)) * P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω) := by
  have hint1 : Integrable (fun ω ↦ max (R1 ω - X ω) 0) P := (hR1.sub hX).pos_part
  have hint2 : Integrable (fun ω ↦ max (R2 ω - X ω) 0) P := (hR2.sub hX).pos_part
  have hdiff_le : (fun ω ↦ max (R2 ω - X ω) 0 - max (R1 ω - X ω) 0) ≤ᵐ[P]
      fun ω ↦ R2 ω - R1 ω :=
    hle.mono fun ω hω ↦ max_sub_zero_sub_le_of_le hω
  have hce_mono := condExp_mono (m := mHt) (hint2.sub hint1) (hR2.sub hR1) hdiff_le
  have hce_sub := condExp_sub hint2 hint1 mHt
  have hce_R := condExp_of_aestronglyMeasurable' hm (hR2_meas.sub hR1_meas) (hR2.sub hR1)
  have hcoeff_le_one : 1 / (1 + η) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hce_nonneg := condExp_mono (m := mHt) hint1 hint2
    (hle.mono fun ω hω ↦ max_le_max_right 0 (by linarith))
  filter_upwards [hle, hce_mono, hce_sub, hce_R, hce_nonneg] with ω hω1 hω2 hω3 hω4 hω5
  have h1 : P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω -
      P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω ≤ R2 ω - R1 ω := by
    simpa [hω3, hω4, Pi.sub_apply] using hω2
  have h2 : (1 / (1 + η)) * (P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω -
      P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω) ≤ R2 ω - R1 ω :=
    calc (1 / (1 + η)) * (P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω -
            P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω)
        ≤ 1 * (P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω -
            P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω) :=
          mul_le_mul_of_nonneg_right hcoeff_le_one (sub_nonneg.mpr hω5)
      _ = P[fun ω' ↦ max (R2 ω' - X ω') 0 | mHt] ω -
            P[fun ω' ↦ max (R1 ω' - X ω') 0 | mHt] ω := one_mul _
      _ ≤ R2 ω - R1 ω := h1
  linarith

private lemma memLp_two_condExp_pos_part {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt : MeasurableSpace Ω} (hm : mHt ≤ m0) {Z : Ω → ℝ} (hZ : MemLp Z 2 P) :
    InCondL2 P mHt (P[fun ω ↦ max (Z ω) 0 | mHt]) := by
  have hint : Integrable (fun ω ↦ max (Z ω) 0) P := (hZ.integrable one_le_two).pos_part
  have hpos_lp : MemLp (fun ω ↦ max (Z ω) 0) 2 P := hZ.sup (MemLp.zero)
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ 2) := convexOn_pow 2
  have hcont : LowerSemicontinuousOn (fun x : ℝ ↦ x ^ 2) (Set.Ici (0 : ℝ)) :=
    (continuous_pow 2).lowerSemicontinuous.lowerSemicontinuousOn _
  have hnonneg_ae : ∀ᵐ ω ∂P, max (Z ω) 0 ∈ Set.Ici (0 : ℝ) :=
    ae_of_all P fun ω ↦ le_max_right _ _
  have hjensen := hcvx.map_condExp_le hm hcont hnonneg_ae isClosed_Ici
    hint (integrable_sq_of_memLp_two hpos_lp)
  have hsm_t : AEStronglyMeasurable[mHt] (P[fun ω' ↦ max (Z ω') 0 | mHt]) P :=
    (stronglyMeasurable_condExp (μ := P) (m := mHt) (f := fun ω ↦ max (Z ω) 0)).aestronglyMeasurable
  have hsm_ce : AEStronglyMeasurable[m0] (P[fun ω' ↦ max (Z ω') 0 | mHt]) P :=
    hsm_t.mono hm
  refine ⟨hsm_t, ?_⟩
  have hsq_int : Integrable (fun ω ↦ (P[fun ω' ↦ max (Z ω') 0 | mHt] ω) ^ 2) P := by
    refine (integrable_condExp (μ := P) (m := mHt) (f := fun ω ↦ max (Z ω) 0 ^ 2)).mono'
      (hsm_ce.pow 2) ?_
    filter_upwards [hjensen] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa [Function.comp_def] using hω
  exact (memLp_two_iff_integrable_sq hsm_ce).mpr hsq_int

/-- **Cost-of-Capital utility is a dynamic monetary utility function**: for any dynamic monetary
risk measure `ρ` and nonnegative margins `η : Fin T → ℝ`,
`φ_t(Y) = ρ_t(-Y) - (1 + η_t)⁻¹ \mathbb{E}[(\rho_t(-Y) - Y)^+ \mid \mathcal{H}_t]`
is a dynamic monetary utility function (Definition 2). -/
theorem costOfCapitalUtility_isDynamicMonetaryUtility {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω} (hH : ∀ t, H t ≤ m0)
    {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)} (hρ : IsDynamicMonetaryRiskMeasure P H ρ)
    {η : Fin T → ℝ} (hη : ∀ t, 0 ≤ η t) :
    IsDynamicMonetaryUtility P H
      (fun t Y ↦ costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) Y) where
  mem_range t Y hY := by
    have hR : InCondL2 P (H t.castSucc) (ρ t (-Y)) := hρ.mem_range t hY.neg
    have hdiff : MemLp (ρ t (-Y) - Y) 2 P := hR.2.sub hY.2
    have hce := memLp_two_condExp_pos_part (hH t.castSucc) hdiff
    exact hR.sub (hce.const_smul (1 / (1 + η t)))
  trans_equivariant t Y lam hY hlam := by
    have hneg_add : -(Y + lam) = -Y + -lam := by ext ω; simp; ring
    have hti : ρ t (-(Y + lam)) =ᵐ[P] ρ t (-Y) + lam := by
      rw [hneg_add]
      filter_upwards [hρ.trans_invariant t hY.neg hlam.neg] with ω hω
      simpa [sub_neg_eq_add] using hω
    have hcongr_ce :
        P[fun ω' ↦ max (ρ t (-(Y + lam)) ω' - (Y + lam) ω') 0 | H t.castSucc] =ᵐ[P]
          P[fun ω' ↦ max (ρ t (-Y) ω' - Y ω') 0 | H t.castSucc] := by
      refine condExp_congr_ae ?_
      filter_upwards [hti] with ω hω
      have hdiff : ρ t (-(Y + lam)) ω - (Y + lam) ω = ρ t (-Y) ω - Y ω := by
        simp only [Pi.add_apply] at hω ⊢
        linarith
      rw [hdiff]
    filter_upwards [hti, hcongr_ce] with ω h1 h2
    simp only [costOfCapitalUtility_apply, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]
    ring
  monotone t Y Y' hY hY' hle := by
    have hR1 : InCondL2 P (H t.castSucc) (ρ t (-Y)) := hρ.mem_range t hY.neg
    have hR2 : InCondL2 P (H t.castSucc) (ρ t (-Y')) := hρ.mem_range t hY'.neg
    have hR_le : ρ t (-Y) ≤ᵐ[P] ρ t (-Y') :=
      hρ.antitone t hY'.neg hY.neg (hle.mono fun _ hω ↦ neg_le_neg hω)
    have hstep1 := monotone_costOfCapital_threshold (hH t.castSucc)
      (hY.2.integrable one_le_two) hR1.1 hR2.1
      (hR1.2.integrable one_le_two) (hR2.2.integrable one_le_two) (hη t) hR_le
    have hce_mono :
        P[fun ω' ↦ max (ρ t (-Y') ω' - Y' ω') 0 | H t.castSucc] ≤ᵐ[P]
          P[fun ω' ↦ max (ρ t (-Y') ω' - Y ω') 0 | H t.castSucc] := by
      refine condExp_mono (m := H t.castSucc)
        ((hR2.2.sub hY'.2).integrable one_le_two |>.pos_part)
        ((hR2.2.sub hY.2).integrable one_le_two |>.pos_part) ?_
      filter_upwards [hle] with ω hω
      exact max_le_max_right 0 (by linarith)
    have hcoeff : 0 ≤ 1 / (1 + η t) := by
      have : 0 < 1 + η t := by linarith [hη t]
      positivity
    filter_upwards [hstep1, hce_mono] with ω h1 h2
    simp only [costOfCapitalUtility_apply]
    have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
    linarith
  map_zero t := by
    have h0 : ρ t (-0) =ᵐ[P] 0 := by simpa only [neg_zero] using hρ.map_zero t
    have hce0 : P[fun ω' ↦ max (ρ t (-0) ω' - (0 : Ω → ℝ) ω') 0 | H t.castSucc] =ᵐ[P] 0 := by
      have hc : (fun ω' ↦ max (ρ t (-0) ω' - (0 : Ω → ℝ) ω') 0) =ᵐ[P] 0 := by
        filter_upwards [h0] with ω hω
        rw [hω]
        simp
      exact (condExp_congr_ae hc).trans (EventuallyEq.of_eq condExp_zero)
    filter_upwards [h0, hce0] with ω h1 h2
    rw [costOfCapitalUtility_apply, h1, h2]
    simp

/-- **Conditional $L^1$-Lipschitz preservation (Lemma 4)**: if a conditional monetary
risk measure `ρt` is conditional-$L^1$ $K$-Lipschitz, then `costOfCapitalUtility P mHt ρt ηt`
is conditional-$L^1$ $(2K)$-Lipschitz for any `ηt ≥ 0`. -/
theorem condL1Lipschitz_costOfCapitalUtility {P : Measure Ω} [IsProbabilityMeasure P]
    {mHt mHt1 : MeasurableSpace Ω} (hm : mHt ≤ m0)
    {ρt : (Ω → ℝ) → (Ω → ℝ)} {ηt K : ℝ} (hη : 0 ≤ ηt)
    (hρ_trans : ∀ {Y lam : Ω → ℝ}, InCondL2 P mHt1 Y → InCondL2 P mHt lam →
      ρt (Y + lam) =ᵐ[P] ρt Y - lam)
    (hρ_zero : ρt 0 =ᵐ[P] 0)
    (hρ_anti : ∀ {U V : Ω → ℝ}, Integrable U P → Integrable V P → U ≤ᵐ[P] V → ρt V ≤ᵐ[P] ρt U)
    (hρ_meas : ∀ {Z : Ω → ℝ}, Integrable Z P → AEStronglyMeasurable[mHt] (ρt Z) P)
    (hρ_int : ∀ {Z : Ω → ℝ}, Integrable Z P → Integrable (ρt Z) P)
    (hρ_lip : ∀ {U V : Ω → ℝ}, Integrable U P → Integrable V P →
      (fun ω ↦ |ρt U ω - ρt V ω|) ≤ᵐ[P] fun ω ↦ K * P[fun ω' ↦ |U ω' - V ω'| | mHt] ω)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P) :
    (fun ω ↦ |costOfCapitalUtility P mHt ρt ηt X ω - costOfCapitalUtility P mHt ρt ηt Y ω|)
      ≤ᵐ[P] fun ω ↦ (2 * K) * P[fun ω' ↦ |X ω' - Y ω'| | mHt] ω := by
  have hone_L2_t : InCondL2 P mHt (fun _ ↦ (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, memLp_const 1⟩
  have hrho1 : ρt (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun _ ↦ (-1 : ℝ) := by
    have hadd : (fun _ : Ω ↦ (1 : ℝ)) = (0 : Ω → ℝ) + fun _ ↦ (1 : ℝ) := by ext; simp
    rw [hadd]
    filter_upwards [hρ_trans (inCondL2_zero P mHt1) hone_L2_t, hρ_zero] with ω h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp
  have hK_ge_one : 1 ≤ K := by
    have hlip10 := hρ_lip (integrable_const (1 : ℝ)) (integrable_zero Ω ℝ P)
    have hce1 : P[fun ω' ↦ |(1 : ℝ) - (0 : Ω → ℝ) ω'| | mHt] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have hc : (fun ω' : Ω ↦ |(1 : ℝ) - (0 : Ω → ℝ) ω'|) = fun _ ↦ (1 : ℝ) := by
        ext; simp
      rw [hc]
      exact EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
    obtain ⟨ω, hω1, hω0, hω2, hω3⟩ := (hrho1.and (hρ_zero.and (hlip10.and hce1))).exists
    dsimp only at hω2
    rw [hω1, hω0, hω3] at hω2
    simp at hω2
    linarith
  have hK_pos : 0 < K := by linarith
  have hcoeff_nonneg : 0 ≤ 1 / (1 + ηt) := by
    have : 0 < 1 + ηt := by linarith
    positivity
  have hcoeff_le_one : 1 / (1 + ηt) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hmono_φ : ∀ {U V : Ω → ℝ}, Integrable U P → Integrable V P → U ≤ᵐ[P] V →
      costOfCapitalUtility P mHt ρt ηt U ≤ᵐ[P] costOfCapitalUtility P mHt ρt ηt V := by
    intro U V hU hV huv
    have hR_le : ρt (-U) ≤ᵐ[P] ρt (-V) :=
      hρ_anti hV.neg hU.neg (huv.mono fun _ hω ↦ neg_le_neg hω)
    have hstep1 := monotone_costOfCapital_threshold hm hU
      (hρ_meas hU.neg) (hρ_meas hV.neg) (hρ_int hU.neg) (hρ_int hV.neg) hη hR_le
    have hce_mono :
        P[fun ω' ↦ max (ρt (-V) ω' - V ω') 0 | mHt] ≤ᵐ[P]
          P[fun ω' ↦ max (ρt (-V) ω' - U ω') 0 | mHt] := by
      refine condExp_mono (m := mHt) ((hρ_int hV.neg).sub hV).pos_part
        ((hρ_int hV.neg).sub hU).pos_part ?_
      filter_upwards [huv] with ω hω
      exact max_le_max_right 0 (by linarith)
    filter_upwards [hstep1, hce_mono] with ω h1 h2
    simp only [costOfCapitalUtility_apply]
    have hmul := mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
    linarith
  let Z : Ω → ℝ := fun ω ↦ |Y ω - X ω|
  have hZ_int : Integrable Z P := (hY.sub hX).abs
  have hZ_comm : ∀ ω, |X ω - Y ω| = Z ω := fun ω ↦ abs_sub_comm _ _
  have hceZ_meas : AEStronglyMeasurable[mHt] (P[Z | mHt]) P :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hceZ_int : Integrable (P[Z | mHt]) P := integrable_condExp
  have hceZ_nonneg : 0 ≤ᵐ[P] P[Z | mHt] :=
    condExp_nonneg (ae_of_all P fun ω ↦ abs_nonneg _)
  have hX_plus_Z : Integrable (X + Z) P := hX.add hZ_int
  have hX_minus_Z : Integrable (X - Z) P := hX.sub hZ_int
  have hR_plus_le : ρt (-(X + Z)) ≤ᵐ[P] fun ω ↦ ρt (-X) ω + K * P[Z | mHt] ω := by
    have hlip := hρ_lip hX_plus_Z.neg hX.neg
    have hce_eq : P[fun ω' ↦ |(-(X + Z)) ω' - (-X) ω'| | mHt] = P[Z | mHt] := by
      congr 1; ext ω'; simp [Z, abs_of_nonneg (abs_nonneg _)]
    rw [hce_eq] at hlip
    filter_upwards [hlip] with ω hω
    linarith [le_abs_self (ρt (-(X + Z)) ω - ρt (-X) ω)]
  have hR_minus_ge : (fun ω ↦ ρt (-X) ω - K * P[Z | mHt] ω) ≤ᵐ[P] ρt (-(X - Z)) := by
    have hlip := hρ_lip hX.neg hX_minus_Z.neg
    have hce_eq : P[fun ω' ↦ |(-X) ω' - (-(X - Z)) ω'| | mHt] = P[Z | mHt] := by
      congr 1; ext ω'
      simp only [Pi.neg_apply, Pi.sub_apply, Z]
      have hsub : -X ω' - -(X ω' - |Y ω' - X ω'|) = -|Y ω' - X ω'| := by ring
      rw [hsub, abs_neg, abs_abs]
    rw [hce_eq] at hlip
    filter_upwards [hlip] with ω hω
    linarith [le_abs_self (ρt (-X) ω - ρt (-(X - Z)) ω)]
  have hupper : costOfCapitalUtility P mHt ρt ηt (X + Z) ≤ᵐ[P]
      fun ω ↦ costOfCapitalUtility P mHt ρt ηt X ω + (2 * K) * P[Z | mHt] ω := by
    let R1 : Ω → ℝ := ρt (-(X + Z))
    let R2 : Ω → ℝ := fun ω ↦ ρt (-X) ω + K * P[Z | mHt] ω
    have hR2_meas : AEStronglyMeasurable[mHt] R2 P :=
      (hρ_meas hX.neg).add (hceZ_meas.const_mul K)
    have hR2_int : Integrable R2 P := (hρ_int hX.neg).add (hceZ_int.const_mul K)
    have hstep := monotone_costOfCapital_threshold hm hX_plus_Z
      (hρ_meas hX_plus_Z.neg) hR2_meas (hρ_int hX_plus_Z.neg) hR2_int hη hR_plus_le
    have hpos_split : (fun ω ↦ max (ρt (-X) ω - X ω) 0) ≤ᵐ[P]
        fun ω ↦ max (R2 ω - (X + Z) ω) 0 + Z ω := by
      filter_upwards [hceZ_nonneg] with ω hce0
      have hA_le : ρt (-X) ω - X ω ≤
          (R2 ω - (X + Z) ω) + (Z ω - K * P[Z | mHt] ω) := by
        simp only [R2, Pi.add_apply]
        linarith
      have hB_le : Z ω - K * P[Z | mHt] ω ≤ Z ω := by
        linarith [mul_nonneg hK_pos.le hce0]
      have hmax1 := le_max_left (R2 ω - (X + Z) ω) 0
      have hmax2 := le_max_left (Z ω - K * P[Z | mHt] ω) 0
      have hmax3 := le_max_right (R2 ω - (X + Z) ω) 0
      have hmax4 := le_max_right (Z ω - K * P[Z | mHt] ω) 0
      have hmax_sub : max (ρt (-X) ω - X ω) 0 ≤
          max (R2 ω - (X + Z) ω) 0 + max (Z ω - K * P[Z | mHt] ω) 0 := by
        exact max_le (by linarith) (by linarith)
      have hmax_B : max (Z ω - K * P[Z | mHt] ω) 0 ≤ Z ω :=
        max_le hB_le (abs_nonneg (Y ω - X ω))
      linarith
    have hce_pos := condExp_mono (m := mHt) ((hρ_int hX.neg).sub hX).pos_part
      ((hR2_int.sub hX_plus_Z).pos_part.add hZ_int) hpos_split
    have hce_add := condExp_add (hR2_int.sub hX_plus_Z).pos_part hZ_int mHt
    filter_upwards [hstep, hce_pos, hce_add, hceZ_nonneg] with ω h1 h2 h3 hce0
    have hE_bound : P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω ≤
        P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω + P[Z | mHt] ω := by
      have h3ω : P[(fun a ↦ max ((R2 - (X + Z)) a) 0) + Z | mHt] ω =
          P[fun a ↦ max ((R2 - (X + Z)) a) 0 | mHt] ω + P[Z | mHt] ω := h3
      dsimp only [Pi.sub_apply] at h2 h3ω
      linarith
    have hE_scaled : (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω ≤
        (1 / (1 + ηt)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω +
          K * P[Z | mHt] ω := by
      calc (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω
          ≤ (1 / (1 + ηt)) *
              (P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω + P[Z | mHt] ω) :=
            mul_le_mul_of_nonneg_left hE_bound hcoeff_nonneg
        _ = (1 / (1 + ηt)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω +
              (1 / (1 + ηt)) * P[Z | mHt] ω := by ring
        _ ≤ (1 / (1 + ηt)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω +
              1 * (K * P[Z | mHt] ω) := by
            have : (1 / (1 + ηt)) * P[Z | mHt] ω ≤ 1 * (K * P[Z | mHt] ω) :=
              mul_le_mul hcoeff_le_one (le_mul_of_one_le_left hce0 hK_ge_one) hce0 zero_le_one
            linarith
        _ = (1 / (1 + ηt)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | mHt] ω +
              K * P[Z | mHt] ω := by ring
    simp only [costOfCapitalUtility_apply, Pi.add_apply]
    dsimp [R1, R2] at h1 hE_scaled
    linarith
  have hlower : (fun ω ↦ costOfCapitalUtility P mHt ρt ηt X ω - (2 * K) * P[Z | mHt] ω) ≤ᵐ[P]
      costOfCapitalUtility P mHt ρt ηt (X - Z) := by
    let R1' : Ω → ℝ := fun ω ↦ ρt (-X) ω - K * P[Z | mHt] ω
    let R2' : Ω → ℝ := ρt (-(X - Z))
    have hR1'_meas : AEStronglyMeasurable[mHt] R1' P :=
      (hρ_meas hX.neg).sub (hceZ_meas.const_mul K)
    have hR1'_int : Integrable R1' P := (hρ_int hX.neg).sub (hceZ_int.const_mul K)
    have hstep := monotone_costOfCapital_threshold hm hX_minus_Z
      hR1'_meas (hρ_meas hX_minus_Z.neg) hR1'_int (hρ_int hX_minus_Z.neg) hη hR_minus_ge
    have hpos_split : (fun ω ↦ max (R1' ω - (X - Z) ω) 0) ≤ᵐ[P]
        fun ω ↦ max (ρt (-X) ω - X ω) 0 + Z ω := by
      filter_upwards [hceZ_nonneg] with ω hce0
      have hdiff_eq : R1' ω - (X - Z) ω =
          (ρt (-X) ω - X ω) + (Z ω - K * P[Z | mHt] ω) := by
        simp only [R1', Pi.sub_apply]
        linarith
      have hB_le : Z ω - K * P[Z | mHt] ω ≤ Z ω := by
        linarith [mul_nonneg hK_pos.le hce0]
      rw [hdiff_eq]
      refine max_le (by linarith [le_max_left (ρt (-X) ω - X ω) 0]) ?_
      linarith [le_max_right (ρt (-X) ω - X ω) 0, abs_nonneg (Y ω - X ω)]
    have hce_pos := condExp_mono (m := mHt) (hR1'_int.sub hX_minus_Z).pos_part
      (((hρ_int hX.neg).sub hX).pos_part.add hZ_int) hpos_split
    have hce_add := condExp_add ((hρ_int hX.neg).sub hX).pos_part hZ_int mHt
    filter_upwards [hstep, hce_pos, hce_add, hceZ_nonneg] with ω h1 h2 h3 hce0
    have hE_bound : P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | mHt] ω ≤
        P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω + P[Z | mHt] ω := by
      have h3ω : P[(fun a ↦ max ((ρt (-X) - X) a) 0) + Z | mHt] ω =
          P[fun a ↦ max ((ρt (-X) - X) a) 0 | mHt] ω + P[Z | mHt] ω := h3
      simp only [Pi.sub_apply] at h2 h3ω ⊢
      linarith
    have hE_scaled : (1 / (1 + ηt)) * P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | mHt] ω ≤
        (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω +
          K * P[Z | mHt] ω := by
      calc (1 / (1 + ηt)) * P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | mHt] ω
          ≤ (1 / (1 + ηt)) *
              (P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω + P[Z | mHt] ω) :=
            mul_le_mul_of_nonneg_left hE_bound hcoeff_nonneg
        _ = (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω +
              (1 / (1 + ηt)) * P[Z | mHt] ω := by ring
        _ ≤ (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω +
              1 * (K * P[Z | mHt] ω) := by
            have : (1 / (1 + ηt)) * P[Z | mHt] ω ≤ 1 * (K * P[Z | mHt] ω) :=
              mul_le_mul hcoeff_le_one (le_mul_of_one_le_left hce0 hK_ge_one) hce0 zero_le_one
            linarith
        _ = (1 / (1 + ηt)) * P[fun ω' ↦ max (ρt (-X) ω' - X ω') 0 | mHt] ω +
              K * P[Z | mHt] ω := by ring
    simp only [costOfCapitalUtility_apply, Pi.sub_apply]
    dsimp [R1', R2'] at h1 hE_scaled
    linarith
  have hY_le : costOfCapitalUtility P mHt ρt ηt Y ≤ᵐ[P]
      costOfCapitalUtility P mHt ρt ηt (X + Z) :=
    hmono_φ hY hX_plus_Z (ae_of_all P fun ω ↦ by
      simp only [Pi.add_apply, Z]; linarith [le_abs_self (Y ω - X ω)])
  have hY_ge : costOfCapitalUtility P mHt ρt ηt (X - Z) ≤ᵐ[P]
      costOfCapitalUtility P mHt ρt ηt Y :=
    hmono_φ hX_minus_Z hY (ae_of_all P fun ω ↦ by
      simp only [Pi.sub_apply, Z]; linarith [neg_abs_le (Y ω - X ω)])
  have hce_comm : P[fun ω' ↦ |X ω' - Y ω'| | mHt] = P[Z | mHt] := by
    congr 1; ext ω'; exact hZ_comm ω'
  rw [hce_comm]
  filter_upwards [hupper, hlower, hY_le, hY_ge] with ω hu hl hyl hyg
  rw [abs_le]
  constructor <;> linarith

/-- **Conditional $L^1$-Lipschitz preservation (Lemma 4, $L^2(\mathcal{H}_{t+1})$
domain form)**: directly under `IsDynamicMonetaryRiskMeasure P H ρ` (without extending `ρ_t`
outside $L^2(\mathcal{H}_{t+1})$), if `ρ_t` is conditional-$L^1$ `K`-Lipschitz on
$L^2(\mathcal{H}_{t+1})$, then `costOfCapitalUtility P (H t.castSucc) (ρ t) (η t)` is
conditional-$L^1$ `(2 * K)`-Lipschitz on $L^2(\mathcal{H}_{t+1})$. -/
theorem condL1Lipschitz_costOfCapitalUtility_of_riskMeasure {P : Measure Ω}
    [IsProbabilityMeasure P] {T : ℕ} {H : Fin (T + 1) → MeasurableSpace Ω}
    (hH : ∀ t, H t ≤ m0) {ρ : Fin T → (Ω → ℝ) → (Ω → ℝ)}
    (hρ : IsDynamicMonetaryRiskMeasure P H ρ) {η : Fin T → ℝ} (hη : ∀ t, 0 ≤ η t)
    (t : Fin T) {K : ℝ}
    (hρ_lip : ∀ {U V : Ω → ℝ}, InCondL2 P (H t.succ) U → InCondL2 P (H t.succ) V →
      (fun ω ↦ |ρ t U ω - ρ t V ω|) ≤ᵐ[P]
        fun ω ↦ K * P[fun ω' ↦ |U ω' - V ω'| | H t.castSucc] ω)
    {X Y : Ω → ℝ} (hX : InCondL2 P (H t.succ) X) (hY : InCondL2 P (H t.succ) Y) :
    (fun ω ↦ |costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) X ω -
      costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) Y ω|) ≤ᵐ[P]
      fun ω ↦ (2 * K) * P[fun ω' ↦ |X ω' - Y ω'| | H t.castSucc] ω := by
  have hm : H t.castSucc ≤ m0 := hH t.castSucc
  have hone_L2_t : InCondL2 P (H t.castSucc) (fun _ ↦ (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, memLp_const 1⟩
  have hone_L2_t1 : InCondL2 P (H t.succ) (fun _ ↦ (1 : ℝ)) :=
    ⟨aestronglyMeasurable_const, memLp_const 1⟩
  have hrho1 : ρ t (fun _ ↦ (1 : ℝ)) =ᵐ[P] fun _ ↦ (-1 : ℝ) := by
    have hadd : (fun _ : Ω ↦ (1 : ℝ)) = (0 : Ω → ℝ) + fun _ ↦ (1 : ℝ) := by ext; simp
    rw [hadd]
    filter_upwards [hρ.trans_invariant t (inCondL2_zero P (H t.succ)) hone_L2_t,
      hρ.map_zero t] with ω h1 h2
    rw [h1, Pi.sub_apply, h2]
    simp
  have hK_ge_one : 1 ≤ K := by
    have hlip10 := hρ_lip hone_L2_t1 (inCondL2_zero P (H t.succ))
    have hce1 : P[fun ω' ↦ |(1 : ℝ) - (0 : Ω → ℝ) ω'| | H t.castSucc] =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      have hc : (fun ω' : Ω ↦ |(1 : ℝ) - (0 : Ω → ℝ) ω'|) = fun _ ↦ (1 : ℝ) := by ext; simp
      rw [hc]
      exact EventuallyEq.of_eq (condExp_const hm (1 : ℝ))
    obtain ⟨ω, hω1, hω0, hω2, hω3⟩ := (hrho1.and ((hρ.map_zero t).and (hlip10.and hce1))).exists
    dsimp only at hω2
    rw [hω1, hω0, hω3] at hω2
    simp at hω2
    linarith
  have hK_pos : 0 < K := by linarith
  have hcoeff_nonneg : 0 ≤ 1 / (1 + η t) := by
    have : 0 < 1 + η t := by linarith [hη t]
    positivity
  have hcoeff_le_one : 1 / (1 + η t) ≤ 1 := by
    rw [div_le_one (by linarith [hη t])]
    linarith [hη t]
  have hmono_φ : ∀ {U V : Ω → ℝ}, InCondL2 P (H t.succ) U → InCondL2 P (H t.succ) V →
      U ≤ᵐ[P] V →
      costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) U ≤ᵐ[P]
        costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) V := by
    intro U V hU hV huv
    have hR1 := hρ.mem_range t hU.neg
    have hR2 := hρ.mem_range t hV.neg
    have hR_le : ρ t (-U) ≤ᵐ[P] ρ t (-V) :=
      hρ.antitone t hV.neg hU.neg (huv.mono fun _ hω ↦ neg_le_neg hω)
    have hstep1 := monotone_costOfCapital_threshold hm (hU.2.integrable one_le_two)
      hR1.1 hR2.1 (hR1.2.integrable one_le_two) (hR2.2.integrable one_le_two) (hη t) hR_le
    have hce_mono :
        P[fun ω' ↦ max (ρ t (-V) ω' - V ω') 0 | H t.castSucc] ≤ᵐ[P]
          P[fun ω' ↦ max (ρ t (-V) ω' - U ω') 0 | H t.castSucc] := by
      refine condExp_mono (m := H t.castSucc)
        ((hR2.2.sub hV.2).integrable one_le_two).pos_part
        ((hR2.2.sub hU.2).integrable one_le_two).pos_part ?_
      filter_upwards [huv] with ω hω
      exact max_le_max_right 0 (by linarith)
    filter_upwards [hstep1, hce_mono] with ω h1 h2
    simp only [costOfCapitalUtility_apply]
    have hmul := mul_le_mul_of_nonneg_left h2 hcoeff_nonneg
    linarith
  let Z : Ω → ℝ := fun ω ↦ |Y ω - X ω|
  have hZ_L2 : InCondL2 P (H t.succ) Z :=
    ⟨continuous_abs.comp_aestronglyMeasurable (hY.1.sub hX.1), (hY.2.sub hX.2).norm⟩
  have hZ_int : Integrable Z P := hZ_L2.2.integrable one_le_two
  have hZ_comm : ∀ ω, |X ω - Y ω| = Z ω := fun ω ↦ abs_sub_comm _ _
  have hceZ_meas : AEStronglyMeasurable[H t.castSucc] (P[Z | H t.castSucc]) P :=
    stronglyMeasurable_condExp.aestronglyMeasurable
  have hceZ_int : Integrable (P[Z | H t.castSucc]) P := integrable_condExp
  have hceZ_nonneg : 0 ≤ᵐ[P] P[Z | H t.castSucc] :=
    condExp_nonneg (ae_of_all P fun ω ↦ abs_nonneg _)
  have hX_plus_Z : InCondL2 P (H t.succ) (X + Z) := hX.add hZ_L2
  have hX_minus_Z : InCondL2 P (H t.succ) (X - Z) := hX.sub hZ_L2
  have hR_plus_le : ρ t (-(X + Z)) ≤ᵐ[P] fun ω ↦ ρ t (-X) ω + K * P[Z | H t.castSucc] ω := by
    have hlip := hρ_lip hX_plus_Z.neg hX.neg
    have hce_eq : P[fun ω' ↦ |(-(X + Z)) ω' - (-X) ω'| | H t.castSucc] = P[Z | H t.castSucc] := by
      congr 1; ext ω'; simp [Z, abs_of_nonneg (abs_nonneg _)]
    rw [hce_eq] at hlip
    filter_upwards [hlip] with ω hω
    linarith [le_abs_self (ρ t (-(X + Z)) ω - ρ t (-X) ω)]
  have hR_minus_ge : (fun ω ↦ ρ t (-X) ω - K * P[Z | H t.castSucc] ω) ≤ᵐ[P] ρ t (-(X - Z)) := by
    have hlip := hρ_lip hX.neg hX_minus_Z.neg
    have hce_eq : P[fun ω' ↦ |(-X) ω' - (-(X - Z)) ω'| | H t.castSucc] = P[Z | H t.castSucc] := by
      congr 1; ext ω'
      simp only [Pi.neg_apply, Pi.sub_apply, Z]
      have hsub : -X ω' - -(X ω' - |Y ω' - X ω'|) = -|Y ω' - X ω'| := by ring
      rw [hsub, abs_neg, abs_abs]
    rw [hce_eq] at hlip
    filter_upwards [hlip] with ω hω
    linarith [le_abs_self (ρ t (-X) ω - ρ t (-(X - Z)) ω)]
  have hRX_L2 := hρ.mem_range t hX.neg
  have hRXp_L2 := hρ.mem_range t hX_plus_Z.neg
  have hRXm_L2 := hρ.mem_range t hX_minus_Z.neg
  have hupper : costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) (X + Z) ≤ᵐ[P]
      fun ω ↦ costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) X ω +
        (2 * K) * P[Z | H t.castSucc] ω := by
    let R1 : Ω → ℝ := ρ t (-(X + Z))
    let R2 : Ω → ℝ := fun ω ↦ ρ t (-X) ω + K * P[Z | H t.castSucc] ω
    have hR2_meas : AEStronglyMeasurable[H t.castSucc] R2 P :=
      hRX_L2.1.add (hceZ_meas.const_mul K)
    have hR2_int : Integrable R2 P := (hRX_L2.2.integrable one_le_two).add (hceZ_int.const_mul K)
    have hstep := monotone_costOfCapital_threshold hm (hX_plus_Z.2.integrable one_le_two)
      hRXp_L2.1 hR2_meas (hRXp_L2.2.integrable one_le_two) hR2_int (hη t) hR_plus_le
    have hpos_split : (fun ω ↦ max (ρ t (-X) ω - X ω) 0) ≤ᵐ[P]
        fun ω ↦ max (R2 ω - (X + Z) ω) 0 + Z ω := by
      filter_upwards [hceZ_nonneg] with ω hce0
      have hA_le : ρ t (-X) ω - X ω ≤
          (R2 ω - (X + Z) ω) + (Z ω - K * P[Z | H t.castSucc] ω) := by
        simp only [R2, Pi.add_apply]; linarith
      have hB_le : Z ω - K * P[Z | H t.castSucc] ω ≤ Z ω := by
        linarith [mul_nonneg hK_pos.le hce0]
      have hmax_sub : max (ρ t (-X) ω - X ω) 0 ≤
          max (R2 ω - (X + Z) ω) 0 + max (Z ω - K * P[Z | H t.castSucc] ω) 0 :=
        max_le (by linarith [le_max_left (R2 ω - (X + Z) ω) 0,
          le_max_left (Z ω - K * P[Z | H t.castSucc] ω) 0])
          (by linarith [le_max_right (R2 ω - (X + Z) ω) 0,
            le_max_right (Z ω - K * P[Z | H t.castSucc] ω) 0])
      have hmax_B : max (Z ω - K * P[Z | H t.castSucc] ω) 0 ≤ Z ω :=
        max_le hB_le (abs_nonneg (Y ω - X ω))
      linarith
    have hX_int := hX.2.integrable one_le_two
    have hXpZ_int := hX_plus_Z.2.integrable one_le_two
    have hce_pos := condExp_mono (m :=
      H t.castSucc) ((hRX_L2.2.integrable one_le_two).sub hX_int).pos_part
      ((hR2_int.sub hXpZ_int).pos_part.add hZ_int) hpos_split
    have hce_add := condExp_add (hR2_int.sub hXpZ_int).pos_part hZ_int (H t.castSucc)
    filter_upwards [hstep, hce_pos, hce_add, hceZ_nonneg] with ω h1 h2 h3 hce0
    have hE_bound : P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω ≤
        P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω := by
      have h3ω : P[(fun a ↦ max ((R2 - (X + Z)) a) 0) + Z | H t.castSucc] ω =
          P[fun a ↦ max ((R2 - (X + Z)) a) 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω := h3
      dsimp only [Pi.sub_apply] at h2 h3ω
      linarith
    have hE_scaled : (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω ≤
        (1 / (1 + η t)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω +
          K * P[Z | H t.castSucc] ω := by
      calc (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω
          ≤ (1 / (1 + η t)) *
              (P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω) :=
            mul_le_mul_of_nonneg_left hE_bound hcoeff_nonneg
        _ = (1 / (1 + η t)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω +
              (1 / (1 + η t)) * P[Z | H t.castSucc] ω := by ring
        _ ≤ (1 / (1 + η t)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω +
              1 * (K * P[Z | H t.castSucc] ω) := by
            have : (1 / (1 + η t)) * P[Z | H t.castSucc] ω ≤ 1 * (K * P[Z | H t.castSucc] ω) :=
              mul_le_mul hcoeff_le_one (le_mul_of_one_le_left hce0 hK_ge_one) hce0 zero_le_one
            linarith
        _ = (1 / (1 + η t)) * P[fun ω' ↦ max (R2 ω' - (X + Z) ω') 0 | H t.castSucc] ω +
              K * P[Z | H t.castSucc] ω := by ring
    simp only [costOfCapitalUtility_apply, Pi.add_apply]
    dsimp [R1, R2] at h1 hE_scaled
    linarith
  have hlower : (fun ω ↦ costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) X ω -
      (2 * K) * P[Z | H t.castSucc] ω) ≤ᵐ[P]
      costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) (X - Z) := by
    let R1' : Ω → ℝ := fun ω ↦ ρ t (-X) ω - K * P[Z | H t.castSucc] ω
    let R2' : Ω → ℝ := ρ t (-(X - Z))
    have hR1'_meas : AEStronglyMeasurable[H t.castSucc] R1' P :=
      hRX_L2.1.sub (hceZ_meas.const_mul K)
    have hR1'_int : Integrable R1' P := (hRX_L2.2.integrable one_le_two).sub (hceZ_int.const_mul K)
    have hXmZ_int := hX_minus_Z.2.integrable one_le_two
    have hstep := monotone_costOfCapital_threshold hm hXmZ_int
      hR1'_meas hRXm_L2.1 hR1'_int (hRXm_L2.2.integrable one_le_two) (hη t) hR_minus_ge
    have hpos_split : (fun ω ↦ max (R1' ω - (X - Z) ω) 0) ≤ᵐ[P]
        fun ω ↦ max (ρ t (-X) ω - X ω) 0 + Z ω := by
      filter_upwards [hceZ_nonneg] with ω hce0
      have hdiff_eq : R1' ω - (X - Z) ω =
          (ρ t (-X) ω - X ω) + (Z ω - K * P[Z | H t.castSucc] ω) := by
        simp only [R1', Pi.sub_apply]; linarith
      have hB_le : Z ω - K * P[Z | H t.castSucc] ω ≤ Z ω := by
        linarith [mul_nonneg hK_pos.le hce0]
      rw [hdiff_eq]
      refine max_le (by linarith [le_max_left (ρ t (-X) ω - X ω) 0]) ?_
      linarith [le_max_right (ρ t (-X) ω - X ω) 0, abs_nonneg (Y ω - X ω)]
    have hX_int := hX.2.integrable one_le_two
    have hce_pos := condExp_mono (m := H t.castSucc) (hR1'_int.sub hXmZ_int).pos_part
      (((hRX_L2.2.integrable one_le_two).sub hX_int).pos_part.add hZ_int) hpos_split
    have hce_add := condExp_add ((hRX_L2.2.integrable one_le_two).sub hX_int).pos_part hZ_int
      (H t.castSucc)
    filter_upwards [hstep, hce_pos, hce_add, hceZ_nonneg] with ω h1 h2 h3 hce0
    have hE_bound : P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | H t.castSucc] ω ≤
        P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω := by
      have h3ω : P[(fun a ↦ max ((ρ t (-X) - X) a) 0) + Z | H t.castSucc] ω =
          P[fun a ↦ max ((ρ t (-X) - X) a) 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω := h3
      simp only [Pi.sub_apply] at h2 h3ω ⊢
      linarith
    have hE_scaled : (1 / (1 + η t)) * P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | H t.castSucc] ω ≤
        (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω +
          K * P[Z | H t.castSucc] ω := by
      calc (1 / (1 + η t)) * P[fun ω' ↦ max (R1' ω' - (X - Z) ω') 0 | H t.castSucc] ω
          ≤ (1 / (1 + η t)) *
              (P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω + P[Z | H t.castSucc] ω) :=
            mul_le_mul_of_nonneg_left hE_bound hcoeff_nonneg
        _ = (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω +
              (1 / (1 + η t)) * P[Z | H t.castSucc] ω := by ring
        _ ≤ (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω +
              1 * (K * P[Z | H t.castSucc] ω) := by
            have : (1 / (1 + η t)) * P[Z | H t.castSucc] ω ≤ 1 * (K * P[Z | H t.castSucc] ω) :=
              mul_le_mul hcoeff_le_one (le_mul_of_one_le_left hce0 hK_ge_one) hce0 zero_le_one
            linarith
        _ = (1 / (1 + η t)) * P[fun ω' ↦ max (ρ t (-X) ω' - X ω') 0 | H t.castSucc] ω +
              K * P[Z | H t.castSucc] ω := by ring
    simp only [costOfCapitalUtility_apply, Pi.sub_apply]
    dsimp [R1', R2'] at h1 hE_scaled
    linarith
  have hY_le : costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) Y ≤ᵐ[P]
      costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) (X + Z) :=
    hmono_φ hY hX_plus_Z (ae_of_all P fun ω ↦ by
      simp only [Pi.add_apply, Z]; linarith [le_abs_self (Y ω - X ω)])
  have hY_ge : costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) (X - Z) ≤ᵐ[P]
      costOfCapitalUtility P (H t.castSucc) (ρ t) (η t) Y :=
    hmono_φ hX_minus_Z hY (ae_of_all P fun ω ↦ by
      simp only [Pi.sub_apply, Z]; linarith [neg_abs_le (Y ω - X ω)])
  have hce_comm : P[fun ω' ↦ |X ω' - Y ω'| | H t.castSucc] = P[Z | H t.castSucc] := by
    congr 1; ext ω'; exact hZ_comm ω'
  rw [hce_comm]
  filter_upwards [hupper, hlower, hY_le, hY_ge] with ω hu hl hyl hyg
  rw [abs_le]
  constructor <;> linarith

end CostOfCapitalProperties

end Papers.arxiv_2101_10947
