module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "Optimal Portfolio with
   Power Utility of Absolute and Relative Wealth", arXiv:2105.08139 (v2),
   https://arxiv.org/abs/2105.08139. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Utility, Symmetric Matrix Square Root, and Continuous-Time Market Model

This module formalizes the power/logarithmic utility function and its constant relative risk
aversion identity, the continuous-functional-calculus symmetric matrix square root and uniform
ellipticity inverse bounds, and the continuous-time financial market model from
`arXiv:2105.08139v2` (Andrey Sarantsev, "Optimal Portfolio with Power Utility of Absolute and
Relative Wealth"), Section 1.1 and Section 2.1, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_08139.powerUtility`, `Papers.arxiv_2105_08139.crra_powerUtility`:
  power/logarithmic utility function and constant relative risk aversion identity.
* `Papers.arxiv_2105_08139.covSqrt`, `Papers.arxiv_2105_08139.measurable_covSqrt_comp`,
  `Papers.arxiv_2105_08139.posDef_of_uniformElliptic`,
  `Papers.arxiv_2105_08139.dotProduct_self_inv_mulVec_le`,
  `Papers.arxiv_2105_08139.exists_pos_mulVec_le_of_posDef`: symmetric matrix square root via
  continuous functional calculus and uniform ellipticity/inverse bounds.
* `Papers.arxiv_2105_08139.ContinuousMarket`,
  `Papers.arxiv_2105_08139.ContinuousMarket.cov`,
  `Papers.arxiv_2105_08139.ContinuousMarket.ofCov`: continuous-time market with bounded
  measurable coefficients and uniformly elliptic diffusion covariance.

## Source correspondence

* `main.tex` (`arXiv:2105.08139v2`):
  Section 1.1, Section 2.1, and Section 2.2 (Assumptions 2–3).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Finset
open scoped NNReal ENNReal Topology Matrix

namespace Papers.arxiv_2105_08139

/-! ### 1. Power Utility Function and Constant Relative Risk Aversion -/

section PowerUtility

/-- Power utility function $U_\gamma(x) = x^\gamma / \gamma$ for $\gamma \ne 0$ and
$U_0(x) = \ln x$ for $\gamma = 0$. -/
def powerUtility (γ x : ℝ) : ℝ :=
  if γ = 0 then Real.log x else x ^ γ / γ

/-- Definitional formula for `powerUtility`. -/
theorem powerUtility_def (γ x : ℝ) :
    powerUtility γ x = if γ = 0 then Real.log x else x ^ γ / γ := by rfl

/-- At $\gamma = 0$, `powerUtility 0` reduces to the natural logarithm. -/
@[simp]
theorem powerUtility_zero (x : ℝ) : powerUtility 0 x = Real.log x :=
  ite_eq_left rfl

/-- For $\gamma \ne 0$, `powerUtility γ x` equals $x^\gamma / \gamma$. -/
theorem powerUtility_of_ne_zero {γ : ℝ} (hγ : γ ≠ 0) (x : ℝ) :
    powerUtility γ x = x ^ γ / γ :=
  ite_eq_right hγ

/-- Constant relative risk aversion property of `powerUtility`: for any $x > 0$ and $\gamma$,
$-(x U_\gamma''(x)) / U_\gamma'(x) = 1 - \gamma$. -/
theorem crra_powerUtility {γ x : ℝ} (hx : 0 < x) :
    -(x * deriv (deriv (powerUtility γ)) x) / deriv (powerUtility γ) x = 1 - γ := by
  by_cases hγ : γ = 0
  · subst hγ
    have hfn : powerUtility 0 = Real.log := funext powerUtility_zero
    have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ), deriv Real.log y = y⁻¹ :=
      fun y hy ↦ (Real.hasDerivAt_log (ne_of_gt hy)).deriv
    have hev : deriv Real.log =ᶠ[𝓝 x] fun y : ℝ ↦ y⁻¹ :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hd1
    rw [hfn, hev.deriv_eq, hd1 x hx, (hasDerivAt_inv hx.ne').deriv]
    field_simp
    ring
  · have hfn : powerUtility γ = fun y : ℝ ↦ y ^ γ / γ := funext (powerUtility_of_ne_zero hγ)
    have hd1 : ∀ y ∈ Set.Ioi (0 : ℝ), deriv (fun z : ℝ ↦ z ^ γ / γ) y = y ^ (γ - 1) := by
      intro y hy
      have h := ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl (ne_of_gt hy))).div_const γ).deriv
      have hmul : γ * y ^ (γ - 1) / γ = y ^ (γ - 1) := by field_simp
      exact h.trans hmul
    have hev : deriv (fun z : ℝ ↦ z ^ γ / γ) =ᶠ[𝓝 x] fun y : ℝ ↦ y ^ (γ - 1) :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) hd1
    rw [hfn, hev.deriv_eq, hd1 x hx,
      (Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hx.ne')).deriv]
    have hpow_ne : x ^ (γ - 1) ≠ 0 := (Real.rpow_pos_of_pos hx (γ - 1)).ne'
    have hpow_mul : x * x ^ (γ - 1 - 1) = x ^ (γ - 1) := by
      calc x * x ^ (γ - 1 - 1)
          = x ^ (1 : ℝ) * x ^ (γ - 1 - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (γ - 1 - 1)) := (Real.rpow_add hx 1 (γ - 1 - 1)).symm
        _ = x ^ (γ - 1) := by ring_nf
    calc -(x * ((γ - 1) * x ^ (γ - 1 - 1))) / x ^ (γ - 1)
        = -((γ - 1) * (x * x ^ (γ - 1 - 1))) / x ^ (γ - 1) := by ring
      _ = -((γ - 1) * x ^ (γ - 1)) / x ^ (γ - 1) := by rw [hpow_mul]
      _ = 1 - γ := by field_simp; ring

end PowerUtility

/-! ### 2. Symmetric Matrix Square Root and Uniform Ellipticity Bounds -/

section MatrixHelpers

section L2OpHelpers

open scoped Matrix.Norms.L2Operator

/-- Symmetric positive-semidefinite matrix square root via the continuous functional calculus
for `Real.sqrt`. -/
def covSqrt {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  cfc (p := IsSelfAdjoint) Real.sqrt A

/-- Definitional formula for `covSqrt`. -/
theorem covSqrt_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    covSqrt A = cfc (p := IsSelfAdjoint) Real.sqrt A := by rfl

/-- `covSqrt A` is always symmetric. -/
@[simp]
theorem covSqrt_transpose {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    (covSqrt A)ᵀ = covSqrt A := by
  by_cases hA : IsSelfAdjoint A
  · have hsa : IsSelfAdjoint (covSqrt A) := cfc_predicate (p := IsSelfAdjoint) Real.sqrt A
    simpa [IsSelfAdjoint, Matrix.star_eq_conjTranspose] using hsa
  · rw [covSqrt_def, cfc_apply_of_not_predicate A hA, Matrix.transpose_zero]

/-- For a positive-semidefinite matrix `A`, `covSqrt A * covSqrt A = A`. -/
theorem covSqrt_mul_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) :
    covSqrt A * covSqrt A = A := by
  have hsa : IsSelfAdjoint A := hA.isHermitian
  have hmul : cfc (p := IsSelfAdjoint) (fun x ↦ Real.sqrt x * Real.sqrt x) A =
      cfc (p := IsSelfAdjoint) Real.sqrt A * cfc (p := IsSelfAdjoint) Real.sqrt A :=
    cfc_mul (R := ℝ) (p := IsSelfAdjoint) Real.sqrt Real.sqrt A
  have hcongr : cfc (p := IsSelfAdjoint) (fun x ↦ Real.sqrt x * Real.sqrt x) A =
      cfc (p := IsSelfAdjoint) (fun x : ℝ ↦ x) A := by
    refine cfc_congr (p := IsSelfAdjoint) fun x hx ↦ ?_
    obtain ⟨i, rfl⟩ := hA.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hid : cfc (p := IsSelfAdjoint) (fun x : ℝ ↦ x) A = A :=
    cfc_id (R := ℝ) (p := IsSelfAdjoint) A
  exact hmul.symm.trans (hcongr.trans hid)

/-- For a positive-semidefinite matrix `A`, `covSqrt A * (covSqrt A)ᵀ = A`. -/
theorem covSqrt_mul_transpose_self {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef) :
    covSqrt A * (covSqrt A)ᵀ = A := by
  rw [covSqrt_transpose, covSqrt_mul_self hA]

/-- Entrywise square bound `(covSqrt A i j)^2 ≤ A i i` for positive-semidefinite `A`. -/
theorem sq_covSqrt_entry_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    (i j : Fin N) : (covSqrt A i j) ^ 2 ≤ A i i := by
  have hdiag : (covSqrt A * (covSqrt A)ᵀ) i i = A i i := by rw [covSqrt_mul_transpose_self hA]
  rw [Matrix.mul_apply] at hdiag
  have hle : (covSqrt A i j) ^ 2 ≤ ∑ k : Fin N, covSqrt A i k * (covSqrt A)ᵀ k i := by
    have hsingle := Finset.single_le_sum
      (f := fun k : Fin N ↦ covSqrt A i k * (covSqrt A)ᵀ k i)
      (fun k _ ↦ by simp [mul_self_nonneg]) (Finset.mem_univ j)
    simpa [sq] using hsingle
  exact hle.trans_eq hdiag

/-- Entrywise absolute bound `|covSqrt A i j| ≤ √(A i i)` for positive-semidefinite `A`. -/
theorem abs_covSqrt_entry_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosSemidef)
    (i j : Fin N) : |covSqrt A i j| ≤ Real.sqrt (A i i) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sq_covSqrt_entry_le hA i j)

private lemma mem_Icc_zero_iff_forall_mem_Ioo {n : ℕ} {x : ℝ} :
    x ∈ Set.Icc (0 : ℝ) (n : ℝ) ↔
      ∀ m : ℕ, x ∈ Set.Ioo (-(1 / ((m : ℝ) + 1))) ((n : ℝ) + 1 / ((m : ℝ) + 1)) := by
  constructor
  · rintro ⟨hx0, hxn⟩ m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    exact ⟨by linarith, by linarith⟩
  · intro hm
    have hlim : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h0 : (0 : ℝ) ≤ x := by
      have hneg : Tendsto (fun m : ℕ ↦ -(1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
        simpa using hlim.neg
      exact le_of_tendsto hneg (.of_forall fun m ↦ (hm m).1.le)
    have hn : x ≤ (n : ℝ) := by
      have hadd : Tendsto (fun m : ℕ ↦ (n : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (n : ℝ)) := by
        simpa using tendsto_const_nhds.add hlim
      exact ge_of_tendsto hadd (.of_forall fun m ↦ (hm m).2.le)
    exact ⟨h0, hn⟩

private lemma measurable_covSqrt_comp_aux {N : ℕ} {A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : Measurable A) (hA_psd : ∀ t, (A t).PosSemidef) :
    Measurable (fun t ↦ covSqrt (A t)) := by
  have : CompleteSpace (Matrix (Fin N) (Fin N) ℝ) :=
    FiniteDimensional.completeSpace ℝ (Matrix (Fin N) (Fin N) ℝ)
  let toPi : Matrix (Fin N) (Fin N) ℝ →ₗ[ℝ] (Fin N → Fin N → ℝ) := LinearMap.id
  let ofPi : (Fin N → Fin N → ℝ) →ₗ[ℝ] Matrix (Fin N) (Fin N) ℝ := LinearMap.id
  have htoPi : Continuous toPi := LinearMap.continuous_of_finiteDimensional toPi
  have hofPi : Continuous ofPi := LinearMap.continuous_of_finiteDimensional ofPi
  let E (n : ℕ) : Set (Matrix (Fin N) (Fin N) ℝ) :=
    {M | IsSelfAdjoint M ∧ spectrum ℝ M ⊆ Set.Icc 0 (n : ℝ)}
  have hEn_meas (n : ℕ) : MeasurableSet (E n) := by
    have h1 : IsClosed {M : Matrix (Fin N) (Fin N) ℝ | IsSelfAdjoint M} :=
      isClosed_eq continuous_star continuous_id
    have h2 : {M : Matrix (Fin N) (Fin N) ℝ | spectrum ℝ M ⊆ Set.Icc 0 (n : ℝ)} =
        ⋂ m : ℕ, {M : Matrix (Fin N) (Fin N) ℝ |
          spectrum ℝ M ⊆ Set.Ioo (-(1 / ((m : ℝ) + 1))) ((n : ℝ) + 1 / ((m : ℝ) + 1))} := by
      ext M
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.subset_def]
      exact ⟨fun h m x hx ↦ mem_Icc_zero_iff_forall_mem_Ioo.mp (h x hx) m,
        fun h x hx ↦ mem_Icc_zero_iff_forall_mem_Ioo.mpr fun m ↦ h m x hx⟩
    have h1m : MeasurableSet {M : Matrix (Fin N) (Fin N) ℝ | IsSelfAdjoint M} :=
      (h1.preimage hofPi).measurableSet
    have h2m : MeasurableSet
        {M : Matrix (Fin N) (Fin N) ℝ | spectrum ℝ M ⊆ Set.Icc 0 (n : ℝ)} := by
      rw [h2]
      refine MeasurableSet.iInter fun m ↦ ?_
      have hopen : IsOpen {M : Matrix (Fin N) (Fin N) ℝ |
          spectrum ℝ M ⊆ Set.Ioo (-(1 / ((m : ℝ) + 1))) ((n : ℝ) + 1 / ((m : ℝ) + 1))} :=
        isOpen_iff_mem_nhds.mpr fun M hM ↦
          (upperHemicontinuous_spectrum ℝ (Matrix (Fin N) (Fin N) ℝ) M
            (Set.Ioo (-(1 / ((m : ℝ) + 1))) ((n : ℝ) + 1 / ((m : ℝ) + 1)))
            (isOpen_Ioo.mem_nhdsSet.mpr hM)).mono fun _ hx' ↦ subset_of_mem_nhdsSet hx'
      exact (hopen.preimage hofPi).measurableSet
    exact h1m.inter h2m
  have hEn_cont (n : ℕ) : ContinuousOn covSqrt (E n) :=
    continuousOn_cfc (p := IsSelfAdjoint) (Matrix (Fin N) (Fin N) ℝ)
      isCompact_Icc Real.sqrt Real.continuous_sqrt.continuousOn
  have hmem_E (M : Matrix (Fin N) (Fin N) ℝ) (hM : M.PosSemidef) :
      M ∈ E (Nat.ceil ‖M‖) := by
    refine ⟨hM.isHermitian, fun x hx ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hM.isHermitian.spectrum_real_eq_range_eigenvalues ▸ hx
    refine ⟨hM.eigenvalues_nonneg i, ?_⟩
    have h1_norm : ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
    have hle := spectrum.norm_le_norm_mul_of_mem (𝕜 := ℝ) hx
    rw [Real.norm_eq_abs] at hle
    have hle' : hM.isHermitian.eigenvalues i ≤ ‖M‖ :=
      (le_abs_self _).trans (hle.trans (mul_le_of_le_one_right (norm_nonneg M) h1_norm))
    exact hle'.trans (Nat.le_ceil ‖M‖)
  intro S hS
  have hpre : (fun t ↦ covSqrt (A t)) ⁻¹' S = ⋃ n : ℕ, A ⁻¹' (E n ∩ covSqrt ⁻¹' S) := by
    ext t
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun ht ↦ ⟨Nat.ceil ‖A t‖, hmem_E (A t) (hA_psd t), ht⟩, fun ⟨_, _, ht⟩ ↦ ht⟩
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ hA_meas ?_
  have hcont_sub : Continuous (toPi ∘ covSqrt ∘ (Subtype.val : E n → Matrix (Fin N) (Fin N) ℝ)) :=
    htoPi.comp ((hEn_cont n).comp_continuous continuous_subtype_val fun x ↦ x.2)
  have hmeas_sub : MeasurableSet
      ((covSqrt ∘ (Subtype.val : E n → Matrix (Fin N) (Fin N) ℝ)) ⁻¹' S) :=
    hcont_sub.measurable hS
  have himg : Subtype.val '' ((covSqrt ∘ (Subtype.val : E n → Matrix (Fin N) (Fin N) ℝ)) ⁻¹' S) =
      E n ∩ covSqrt ⁻¹' S := by
    ext M
    exact ⟨fun ⟨⟨a, ha⟩, haS, hM⟩ ↦ hM ▸ ⟨ha, haS⟩, fun ⟨hME, hMS⟩ ↦ ⟨⟨M, hME⟩, hMS, rfl⟩⟩
  rw [← himg]
  exact (MeasurableEmbedding.subtype_coe (hEn_meas n)).measurableSet_image.mpr hmeas_sub

end L2OpHelpers

/-- Measurability of `t ↦ covSqrt (A t)` for a measurable family of positive-semidefinite
matrices. -/
theorem measurable_covSqrt_comp {N : ℕ} {A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : Measurable A) (hA_psd : ∀ t, (A t).PosSemidef) :
    Measurable (fun t ↦ covSqrt (A t)) :=
  measurable_covSqrt_comp_aux hA_meas hA_psd

/-- A symmetric matrix satisfying the uniform ellipticity lower bound $\varepsilon \|x\|^2 \le
x \cdot A x$ with $\varepsilon > 0$ is positive definite. -/
theorem posDef_of_uniformElliptic {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ x : Fin N → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A.mulVec x)) : A.PosDef := by
  have hHerm : A.IsHermitian := hSymm
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hxx : 0 < x ⬝ᵥ x :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  simpa using (mul_pos hε hxx).trans_le (hEllip x)

/-- A positive-definite real matrix has a unit determinant. -/
theorem isUnit_det_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    IsUnit A.det :=
  hA.det_pos.ne'.isUnit

/-- The inverse of a positive-definite real matrix is positive definite. -/
theorem posDef_inv_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    A⁻¹.PosDef :=
  hA.inv

/-- Uniform ellipticity $\varepsilon \|x\|^2 \le x \cdot A x$ implies the inverse $\ell^2$ bound
$\|A^{-1} x\|^2 \le \varepsilon^{-2} \|x\|^2$. -/
theorem dotProduct_self_inv_mulVec_le {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hSymm : A.IsSymm) {ε : ℝ} (hε : 0 < ε)
    (hEllip : ∀ x : Fin N → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A.mulVec x)) (x : Fin N → ℝ) :
    (A⁻¹.mulVec x) ⬝ᵥ (A⁻¹.mulVec x) ≤ ε⁻¹ ^ 2 * (x ⬝ᵥ x) := by
  set y : Fin N → ℝ := A⁻¹.mulVec x
  have hA : A.PosDef := posDef_of_uniformElliptic hSymm hε hEllip
  have hAy : A.mulVec y = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A (isUnit_det_of_posDef hA), Matrix.one_mulVec]
  have hyy_nn : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hxx_nn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  by_cases hy0 : y ⬝ᵥ y = 0
  · rw [hy0]; exact mul_nonneg (sq_nonneg _) hxx_nn
  · have hy_pos : 0 < y ⬝ᵥ y := lt_of_le_of_ne hyy_nn (Ne.symm hy0)
    have h1 : ε * (y ⬝ᵥ y) ≤ y ⬝ᵥ x := by simpa only [hAy] using hEllip y
    have hcs : (y ⬝ᵥ x) ^ 2 ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := by
      simpa only [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ y x
    have hsq : ε ^ 2 * (y ⬝ᵥ y) ^ 2 ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := by
      calc ε ^ 2 * (y ⬝ᵥ y) ^ 2 = (ε * (y ⬝ᵥ y)) ^ 2 := by ring
        _ ≤ (y ⬝ᵥ x) ^ 2 := pow_le_pow_left₀ (mul_pos hε hy_pos).le h1 2
        _ ≤ (y ⬝ᵥ y) * (x ⬝ᵥ x) := hcs
    have hle : ε ^ 2 * (y ⬝ᵥ y) ≤ x ⬝ᵥ x := by nlinarith
    calc y ⬝ᵥ y = ε⁻¹ ^ 2 * (ε ^ 2 * (y ⬝ᵥ y)) := by field_simp
      _ ≤ ε⁻¹ ^ 2 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_left hle (sq_nonneg _)

/-- Measurability of $t \mapsto A(t)^{-1}$ for a measurable family of positive-definite
matrices. -/
theorem measurable_inv_of_posDef {N : ℕ} {A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ}
    (hA_meas : Measurable A) (hA_pd : ∀ t, (A t).PosDef) :
    Measurable (fun t ↦ (A t)⁻¹) := by
  have heq : (fun t ↦ (A t)⁻¹) = fun t ↦ (A t).det⁻¹ • (A t).adjugate := by
    ext t
    have hu := isUnit_det_of_posDef (hA_pd t)
    rw [Matrix.nonsing_inv_apply (A t) hu]
    simp
  rw [heq]
  exact (continuous_id.matrix_det.measurable.comp hA_meas).inv.smul
    (continuous_id.matrix_adjugate.measurable.comp hA_meas)

/-- Every positive-definite real matrix admits a positive uniform ellipticity constant
$\varepsilon > 0$ such that $\varepsilon \|x\|^2 \le x \cdot A x$ for all $x$. -/
theorem exists_pos_mulVec_le_of_posDef {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.PosDef) :
    ∃ ε > 0, ∀ x : Fin N → ℝ, ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A.mulVec x) := by
  rcases isEmpty_or_nonempty (Fin N) with hEmpty | hNonempty
  · exact ⟨1, zero_lt_one, fun x ↦ by simp [dotProduct]⟩
  · set ε : ℝ := Finset.univ.inf' Finset.univ_nonempty hA.1.eigenvalues
    have hε : 0 < ε := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hA.eigenvalues_pos i
    refine ⟨ε, hε, fun x ↦ ?_⟩
    let U : Matrix (Fin N) (Fin N) ℝ := hA.1.eigenvectorUnitary
    let y : Fin N → ℝ := Uᵀ.mulVec x
    have hUU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
    have hyy : y ⬝ᵥ y = x ⬝ᵥ x := by
      calc y ⬝ᵥ y = (Uᵀ.mulVec x) ⬝ᵥ y := rfl
        _ = (x ᵥ* U) ⬝ᵥ y := by rw [Matrix.mulVec_transpose]
        _ = x ⬝ᵥ (U.mulVec y) := (Matrix.dotProduct_mulVec x U y).symm
        _ = x ⬝ᵥ ((U * Uᵀ).mulVec x) := by rw [Matrix.mulVec_mulVec]
        _ = x ⬝ᵥ x := by rw [hUU, Matrix.one_mulVec]
    have hxAx : x ⬝ᵥ A.mulVec x = ∑ i : Fin N, hA.1.eigenvalues i * (y i) ^ 2 := by
      have hspec : A = U * Matrix.diagonal hA.1.eigenvalues * Uᵀ := by
        simpa [U, Matrix.star_eq_conjTranspose] using hA.1.spectral_theorem
      conv_lhs => rw [hspec]
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec (v := x),
        ← Matrix.mulVec_mulVec (v := x),
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      simp only [y, Matrix.mulVec_diagonal, dotProduct, sq]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [← hyy, hxAx]
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle_i : ε ≤ hA.1.eigenvalues i := Finset.inf'_le hA.1.eigenvalues (Finset.mem_univ i)
    rw [sq]
    exact mul_le_mul_of_nonneg_right hle_i (mul_self_nonneg (y i))

end MatrixHelpers

/-! ### 3. Continuous-Time Financial Market Model -/

section MarketModel

/-- Continuous-time financial market with `N` risky assets and `M` independent Brownian motions,
having bounded measurable drift `drift`, short rate `rate`, and volatility `vol` whose diffusion
covariance `vol(t) * vol(t)ᵀ` is uniformly elliptic. -/
structure ContinuousMarket (N M : ℕ) where
  /-- Instantaneous mean return vector $g(t) \in \mathbb{R}^N$. -/
  drift : ℝ≥0 → Fin N → ℝ
  /-- Risk-free short interest rate $r(t) \in \mathbb{R}$. -/
  rate : ℝ≥0 → ℝ
  /-- Instantaneous volatility matrix $\Sigma(t) \in \mathbb{R}^{N \times M}$. -/
  vol : ℝ≥0 → Matrix (Fin N) (Fin M) ℝ
  /-- Borel measurability of the drift vector. -/
  measurable_drift : Measurable drift
  /-- Borel measurability of the risk-free rate. -/
  measurable_rate : Measurable rate
  /-- Borel measurability of the volatility matrix. -/
  measurable_vol : Measurable vol
  /-- Uniform bound on the drift entries. -/
  bounded_drift : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |drift t i| ≤ C
  /-- Uniform bound on the risk-free rate. -/
  bounded_rate : ∃ C : ℝ, ∀ t : ℝ≥0, |rate t| ≤ C
  /-- Uniform bound on the volatility entries. -/
  bounded_vol : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N) (j : Fin M), |vol t i j| ≤ C
  /-- Uniform ellipticity constant $\varepsilon > 0$. -/
  ellipticityConst : ℝ
  /-- Positivity of the uniform ellipticity constant. -/
  ellipticityConst_pos : 0 < ellipticityConst
  /-- Uniform ellipticity of $\Sigma(t) \Sigma(t)^\top$. -/
  uniformElliptic : ∀ (t : ℝ≥0) (x : Fin N → ℝ),
    ellipticityConst * (x ⬝ᵥ x) ≤ x ⬝ᵥ (((vol t) * (vol t)ᵀ).mulVec x)

namespace ContinuousMarket

/-- Instantaneous asset covariance matrix $A(t) = \Sigma(t)\Sigma(t)^\top$. -/
def cov {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) : Matrix (Fin N) (Fin N) ℝ :=
  mkt.vol t * (mkt.vol t)ᵀ

/-- Definitional formula for `ContinuousMarket.cov`. -/
theorem cov_def {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    mkt.cov t = mkt.vol t * (mkt.vol t)ᵀ := by rfl

/-- Entrywise expansion of the instantaneous covariance matrix. -/
@[simp]
theorem cov_apply {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) (i j : Fin N) :
    mkt.cov t i j = ∑ k : Fin M, mkt.vol t i k * mkt.vol t j k := by
  simp [mkt.cov_def, Matrix.mul_apply]

/-- The instantaneous covariance matrix `mkt.cov t` is symmetric. -/
theorem cov_isSymm {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    (mkt.cov t).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, mkt.cov_apply, mul_comm]

/-- The instantaneous covariance matrix `mkt.cov t` is positive semidefinite. -/
theorem cov_posSemidef {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    (mkt.cov t).PosSemidef := by
  simpa [cov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (mkt.vol t)

/-- The instantaneous covariance matrix `mkt.cov t` is positive definite. -/
theorem cov_posDef {N M : ℕ} (mkt : ContinuousMarket N M) (t : ℝ≥0) :
    (mkt.cov t).PosDef :=
  posDef_of_uniformElliptic (mkt.cov_isSymm t) mkt.ellipticityConst_pos (mkt.uniformElliptic t)

/-- Measurability of `mkt.cov`. -/
theorem measurable_cov {N M : ℕ} (mkt : ContinuousMarket N M) : Measurable mkt.cov := by
  change Measurable (fun t (i : Fin N) (j : Fin N) ↦ mkt.cov t i j)
  rw [measurable_pi_iff]; intro i
  rw [measurable_pi_iff]; intro j
  simp_rw [cov_apply]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp mkt.measurable_vol)).mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp mkt.measurable_vol))

/-- Uniform entrywise bound on `mkt.cov`. -/
theorem bounded_cov {N M : ℕ} (mkt : ContinuousMarket N M) :
    ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |mkt.cov t i j| ≤ C := by
  obtain ⟨C, hC⟩ := mkt.bounded_vol
  refine ⟨(M : ℝ) * (max 0 C) ^ 2, fun t i j ↦ ?_⟩
  rw [cov_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k : Fin M, |mkt.vol t i k * mkt.vol t j k|
      ≤ ∑ _k : Fin M, (max 0 C) ^ 2 := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, sq]
        exact mul_le_mul ((hC t i k).trans (le_max_right 0 C))
          ((hC t j k).trans (le_max_right 0 C)) (abs_nonneg _) (le_max_left 0 C)
    _ = (M : ℝ) * (max 0 C) ^ 2 := by simp

/-- Construct a `ContinuousMarket N N` from a drift vector `g`, short rate `r`, and a bounded
measurable symmetric uniformly elliptic covariance matrix function `A` by taking `vol t :=
covSqrt (A t)`. -/
def ofCov {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ)
    (hg_meas : Measurable g) (hr_meas : Measurable r) (hA_meas : Measurable A)
    (hg_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |g t i| ≤ C)
    (hr_bdd : ∃ C : ℝ, ∀ t : ℝ≥0, |r t| ≤ C)
    (hA_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |A t i j| ≤ C)
    (hA_symm : ∀ t : ℝ≥0, (A t).IsSymm)
    (ε : ℝ) (hε : 0 < ε)
    (hA_ellip : ∀ (t : ℝ≥0) (x : Fin N → ℝ), ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A t).mulVec x)) :
    ContinuousMarket N N where
  drift := g
  rate := r
  vol := fun t ↦ covSqrt (A t)
  measurable_drift := hg_meas
  measurable_rate := hr_meas
  measurable_vol := by
    exact measurable_covSqrt_comp hA_meas fun t ↦
      (posDef_of_uniformElliptic (hA_symm t) hε (hA_ellip t)).posSemidef
  bounded_drift := hg_bdd
  bounded_rate := hr_bdd
  bounded_vol := by
    obtain ⟨C, hC⟩ := hA_bdd
    refine ⟨Real.sqrt (max 0 C), fun t i j ↦ ?_⟩
    have hpsd : (A t).PosSemidef :=
      (posDef_of_uniformElliptic (hA_symm t) hε (hA_ellip t)).posSemidef
    exact (abs_covSqrt_entry_le hpsd i j).trans
      (Real.sqrt_le_sqrt ((le_abs_self _).trans ((hC t i i).trans (le_max_right 0 C))))
  ellipticityConst := ε
  ellipticityConst_pos := hε
  uniformElliptic := by
    intro t x
    have hpsd : (A t).PosSemidef :=
      (posDef_of_uniformElliptic (hA_symm t) hε (hA_ellip t)).posSemidef
    rw [covSqrt_mul_transpose_self hpsd]
    exact hA_ellip t x

/-- The instantaneous covariance of `ContinuousMarket.ofCov` recovers `A`. -/
@[simp]
theorem cov_ofCov {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ)
    (hg_meas : Measurable g) (hr_meas : Measurable r) (hA_meas : Measurable A)
    (hg_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |g t i| ≤ C)
    (hr_bdd : ∃ C : ℝ, ∀ t : ℝ≥0, |r t| ≤ C)
    (hA_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |A t i j| ≤ C)
    (hA_symm : ∀ t : ℝ≥0, (A t).IsSymm)
    (ε : ℝ) (hε : 0 < ε)
    (hA_ellip : ∀ (t : ℝ≥0) (x : Fin N → ℝ), ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A t).mulVec x)) :
    (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
      hA_symm ε hε hA_ellip).cov = A := by
  ext t i j
  have hpsd : (A t).PosSemidef :=
    (posDef_of_uniformElliptic (hA_symm t) hε (hA_ellip t)).posSemidef
  change (covSqrt (A t) * (covSqrt (A t))ᵀ) i j = A t i j
  rw [covSqrt_mul_transpose_self hpsd]

/-- The instantaneous drift vector of `ContinuousMarket.ofCov` recovers `g`. -/
@[simp]
theorem drift_ofCov {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ)
    (hg_meas : Measurable g) (hr_meas : Measurable r) (hA_meas : Measurable A)
    (hg_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |g t i| ≤ C)
    (hr_bdd : ∃ C : ℝ, ∀ t : ℝ≥0, |r t| ≤ C)
    (hA_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |A t i j| ≤ C)
    (hA_symm : ∀ t : ℝ≥0, (A t).IsSymm)
    (ε : ℝ) (hε : 0 < ε)
    (hA_ellip : ∀ (t : ℝ≥0) (x : Fin N → ℝ), ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A t).mulVec x)) :
    (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
      hA_symm ε hε hA_ellip).drift = g := by rfl

/-- The instantaneous short rate of `ContinuousMarket.ofCov` recovers `r`. -/
@[simp]
theorem rate_ofCov {N : ℕ} (g : ℝ≥0 → Fin N → ℝ) (r : ℝ≥0 → ℝ)
    (A : ℝ≥0 → Matrix (Fin N) (Fin N) ℝ)
    (hg_meas : Measurable g) (hr_meas : Measurable r) (hA_meas : Measurable A)
    (hg_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i : Fin N), |g t i| ≤ C)
    (hr_bdd : ∃ C : ℝ, ∀ t : ℝ≥0, |r t| ≤ C)
    (hA_bdd : ∃ C : ℝ, ∀ (t : ℝ≥0) (i j : Fin N), |A t i j| ≤ C)
    (hA_symm : ∀ t : ℝ≥0, (A t).IsSymm)
    (ε : ℝ) (hε : 0 < ε)
    (hA_ellip : ∀ (t : ℝ≥0) (x : Fin N → ℝ), ε * (x ⬝ᵥ x) ≤ x ⬝ᵥ ((A t).mulVec x)) :
    (ContinuousMarket.ofCov g r A hg_meas hr_meas hA_meas hg_bdd hr_bdd hA_bdd
      hA_symm ε hε hA_ellip).rate = r := by rfl

end ContinuousMarket

end MarketModel

end Papers.arxiv_2105_08139

end
