module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Abadias, Edgardo Alvarez, Stiven
   Díaz, "Subordination principle, Wright functions and large-time behaviour for the discrete in
   time fractional diffusion equation", arXiv:2102.10105v2, https://arxiv.org/abs/2102.10105.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convolution
public import Papers.arxiv_2102_10105.FundamentalSolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.PDE.HeatKernel.Bounds

/-!
# Fractional Discrete-in-Time Diffusion Cauchy Problem: Well-Posedness and Conservation Laws

This module proves `L^p(E)` (`1 ≤ p ≤ ∞`) contraction, distributional existence, distributional
uniqueness, and conservation of total mass and first moment for the discrete-in-time fractional
diffusion equation `_{C}δ^α u(n h, ·) = Δ u(n h, ·)`, `u(0, ·) = f` on a finite-dimensional real
inner product space `E`, under standard Lean axioms.

## Main Declarations

* `Papers.«arxiv-2102.10105».eLpNorm_fracHeatSol_le` and
  `Papers.«arxiv-2102.10105».memLp_fracHeatSol`: `L^p(E)` contraction and membership for
  `fracHeatSol h α f n`.
* `Papers.«arxiv-2102.10105».isDistributionalFracHeatSol_fracHeatSol`: existence of an `L^p(E)`
  distributional solution for `0 < α < 1` and `0 < h < 2 ^ ((1 - α)⁻¹)`.
* `Papers.«arxiv-2102.10105».ae_eq_zero_of_distributional_frac_heat` and
  `Papers.«arxiv-2102.10105».fracHeatSol_unique_ae`: homogeneous and general `L^p(E)`
  distributional uniqueness.
* `Papers.«arxiv-2102.10105».integrable_fracHeatSol`,
  `Papers.«arxiv-2102.10105».integral_fracHeatSol`,
  `Papers.«arxiv-2102.10105».integrable_norm_mul_fundamentalSol`,
  `Papers.«arxiv-2102.10105».integrable_smul_id_fundamentalSol`,
  `Papers.«arxiv-2102.10105».integral_smul_id_fundamentalSol`,
  `Papers.«arxiv-2102.10105».integrable_fracHeatSol_smul_id`, and
  `Papers.«arxiv-2102.10105».integral_fracHeatSol_smul_id`: `L^1` mass and first-moment
  conservation laws.

## Source Correspondence

* Theorem 5.1 (`main.tex`, lines 903–969):
  `eLpNorm_fracHeatSol_le`, `memLp_fracHeatSol`, `isDistributionalFracHeatSol_fracHeatSol`,
  `ae_eq_zero_of_distributional_frac_heat`, and `fracHeatSol_unique_ae`.
* Remark 5.5 (`main.tex`, lines 1135–1147):
  `integrable_fracHeatSol`, `integral_fracHeatSol`, `integrable_norm_mul_fundamentalSol`,
  `integrable_smul_id_fundamentalSol`, `integral_smul_id_fundamentalSol`,
  `integrable_fracHeatSol_smul_id`, and `integral_fracHeatSol_smul_id`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2102_10105

open Filter InnerProductSpace Laplacian MeasureTheory Real Set Topology
open scoped RealInnerProductSpace Convolution ContDiff ENNReal NNReal

section FracHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### `L^p` Contraction and Membership -/

/-- `L^p(E)` contraction bound for `fracHeatSol` with `1 ≤ p ≤ ∞`, `0 < α < 1`, and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem eLpNorm_fracHeatSol_le {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p volume) (n : ℕ) :
    eLpNorm (fracHeatSol h α f n) p volume ≤ eLpNorm f p volume := by
  cases n with
  | zero => simp
  | succ m =>
    rw [fracHeatSol_succ]
    have hK := integrable_fundamentalSol (E := E) hh hα0 hα1 hh2 (m + 1)
    have hL : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ₑ ≤ 1 := by
      rw [← ENNReal.ofReal_one, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ContinuousLinearMap.opNorm_lsmul_le
    exact (MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
      hK.aestronglyMeasurable hf.aestronglyMeasurable hp).trans
      ((by gcongr; exact (eLpNorm_one_fundamentalSol hh hα0 hα1 hh2 (Nat.succ_pos m)).le :
        _ ≤ 1 * 1 * eLpNorm f p volume).trans_eq (by simp))

/-- Preservation of `MemLp f p volume` (`1 ≤ p ≤ ∞`) under `fracHeatSol` for `0 < α < 1` and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem memLp_fracHeatSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p volume) (n : ℕ) :
    MemLp (fracHeatSol h α f n) p volume :=
  memLp_iff.mpr ((eLpNorm_fracHeatSol_le hh hα0 hα1 hh2 hp hf n).trans_lt hf.eLpNorm_lt_top)

/-! ### Duality and Fractional Calculus Helpers -/

private lemma holderConjugate_of_one_le {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p ((1 - p⁻¹)⁻¹) :=
  ENNReal.holderConjugate_iff.mpr
    (by rw [inv_inv, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hp)])

private lemma integrable_mul_of_memLp_hasCompactSupport {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f ψ : E → ℝ} (hf : MemLp f p volume) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun x : E => f x * ψ x) volume := by
  let _ := holderConjugate_of_one_le hp
  exact memLp_one_iff_integrable.mp (hf.mul (q := (1 - p⁻¹)⁻¹) (hψ.memLp_of_hasCompactSupport hψc))

private lemma integral_convolution_mul_eq_of_even {K f ψ : E → ℝ}
    (hKm : Measurable K) (hK : Integrable K volume) (heven : ∀ z : E, K (-z) = K z)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume)
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    Integrable (fun y : E => f y * (K ⋆ ψ) y) volume ∧
      ∫ x : E, (K ⋆ f) x * ψ x = ∫ y : E, f y * (K ⋆ ψ) y := by
  set q := (1 - p⁻¹)⁻¹
  let _ : ENNReal.HolderConjugate p q := holderConjugate_of_one_le hp
  have hq : 1 ≤ q := (holderConjugate_of_one_le hp).symm.one_le
  let Φ : E × E → ℝ := fun z => K (z.1 - z.2) * f z.2 * ψ z.1
  have hΦm : AEStronglyMeasurable Φ (volume.prod volume) :=
    (((hKm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).mul
      hf.aestronglyMeasurable.comp_snd).mul
      (hψ.measurable.comp measurable_fst).aestronglyMeasurable
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    rw [integrable_prod_iff' hΦm]
    have hψq : MemLp (fun x : E => ‖ψ x‖) q volume :=
      hψ.norm.memLp_of_hasCompactSupport hψc.norm
    have hconv_q : MemLp ((fun z : E => ‖K z‖) ⋆ fun z : E => ‖ψ z‖) q volume :=
      memLp_iff.mpr ((MeasureTheory.eLpNorm_convolution_le (L := ContinuousLinearMap.lsmul ℝ ℝ)
        hK.norm.aestronglyMeasurable hψq.aestronglyMeasurable hq).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top
          (memLp_one_iff_integrable.mpr hK.norm).eLpNorm_lt_top) hψq.eLpNorm_lt_top))
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · rw [show (fun x : E => Φ (x, y)) = fun x : E => f y * (K (y - x) * ψ x) by
        ext x; dsimp only [Φ]; rw [← neg_sub y x, heven]; ring]
      exact (integrable_mul_of_memLp_hasCompactSupport le_rfl
        (memLp_one_iff_integrable.mpr (hK.comp_sub_left y)) hψ hψc).const_mul (f y)
    · rw [show (fun y : E => ∫ x : E, ‖Φ (x, y)‖) =
          fun y : E => ‖f y‖ * ((fun z : E => ‖K z‖) ⋆ fun z : E => ‖ψ z‖) y by
        ext y
        rw [show (fun x : E => ‖Φ (x, y)‖) = fun x : E => ‖f y‖ * (‖K (y - x)‖ * ‖ψ x‖) by
          ext x; dsimp only [Φ]; rw [norm_mul, norm_mul, ← neg_sub y x, heven]; ring,
          integral_const_mul]
        congr 1; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
        rw [← integral_sub_left_eq_self (fun t => ‖K t‖ * ‖ψ (y - t)‖) volume y]; simp]
      exact memLp_one_iff_integrable.mp (hf.norm.mul (q := q) hconv_q)
  have hL : (∫ x : E, (K ⋆ f) x * ψ x) = ∫ x : E, ∫ y : E, Φ (x, y) := by
    congr 1; ext x; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_mul_const,
      ← integral_sub_left_eq_self (fun a => K a * f (x - a) * ψ x) volume x]
    simp only [Φ, sub_sub_cancel]
  have hR_fn : (fun y : E => f y * (K ⋆ ψ) y) = fun y : E => ∫ x : E, Φ (x, y) := by
    ext y; simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_const_mul]; simp only [Φ]
    rw [← integral_sub_left_eq_self (fun x => f y * (K x * ψ (y - x))) volume y]
    congr 1; ext x; rw [← neg_sub y x, heven, sub_sub_cancel]; ring
  exact ⟨hR_fn ▸ hΦ_int.integral_prod_right,
    by rw [hL, hR_fn, integral_integral_swap (f := fun x y => Φ (x, y)) hΦ_int]⟩

private lemma integral_backwardDiff_mul (h : ℝ) {u : ℕ → E → ℝ} {ψ : E → ℝ}
    (hu : ∀ k : ℕ, Integrable (fun x : E => u k x * ψ x) volume) (n : ℕ) :
    Integrable (fun x : E => backwardDiff h u n x * ψ x) volume ∧
      ∫ x : E, backwardDiff h u n x * ψ x =
        backwardDiff h (fun k => ∫ x : E, u k x * ψ x) n := by
  have heq : (fun x : E => backwardDiff h u n x * ψ x) =
      fun x : E => h⁻¹ * (u n x * ψ x - u (n - 1) x * ψ x) := by
    ext x
    rw [backwardDiff_def, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  refine ⟨heq ▸ ((hu n).sub (hu (n - 1))).const_mul h⁻¹, ?_⟩
  rw [heq, integral_const_mul, integral_sub (hu n) (hu (n - 1)), backwardDiff_def, smul_eq_mul]

private lemma integral_fracSum_mul (h β : ℝ) {g : ℕ → E → ℝ} {ψ : E → ℝ}
    (hg : ∀ k : ℕ, Integrable (fun x : E => g k x * ψ x) volume) (n : ℕ) :
    Integrable (fun x : E => fracSum h β g n x * ψ x) volume ∧
      ∫ x : E, fracSum h β g n x * ψ x = fracSum h β (fun k => ∫ x : E, g k x * ψ x) n := by
  have heq : (fun x : E => fracSum h β g n x * ψ x) =
      fun x : E =>
        h ^ β * ∑ j ∈ Finset.Icc 1 n, cesaroNumberReal β (n - j) * (g j x * ψ x) := by
    ext x
    simp only [fracSum_def, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  have hsum_int : ∀ j ∈ Finset.Icc 1 n,
      Integrable (fun x : E => cesaroNumberReal β (n - j) * (g j x * ψ x)) volume := fun j _ =>
    (hg j).const_mul _
  refine ⟨heq ▸ (integrable_finsetSum _ hsum_int).const_mul _, ?_⟩
  rw [heq, integral_const_mul, integral_finsetSum _ hsum_int, fracSum_def, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, smul_eq_mul]

private lemma integral_caputoFracDiff_mul (h α : ℝ) {u : ℕ → E → ℝ} {ψ : E → ℝ}
    (hu : ∀ k : ℕ, Integrable (fun x : E => u k x * ψ x) volume) (n : ℕ) :
    Integrable (fun x : E => caputoFracDiff h α u n x * ψ x) volume ∧
      ∫ x : E, caputoFracDiff h α u n x * ψ x =
        caputoFracDiff h α (fun k => ∫ x : E, u k x * ψ x) n := by
  have hbd : ∀ k : ℕ, Integrable (fun x : E => backwardDiff h u k x * ψ x) volume := fun k =>
    (integral_backwardDiff_mul h hu k).1
  have hfs := integral_fracSum_mul h (1 - α) hbd n
  refine ⟨by simpa only [caputoFracDiff_def] using hfs.1, ?_⟩
  rw [caputoFracDiff_def, hfs.2, caputoFracDiff_def]
  congr 1; ext k
  exact (integral_backwardDiff_mul h hu k).2

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma caputoFracDiff_apply (h α : ℝ) (u : ℕ → E → ℝ) (n : ℕ) (y : E) :
    caputoFracDiff h α u n y = caputoFracDiff h α (fun k => u k y) n := by
  simp only [caputoFracDiff_def, fracSum_def, backwardDiff_def, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] in
private lemma caputoFracDiff_sub (h α : ℝ) (u w : ℕ → E → ℝ) (n : ℕ) (x : E) :
    caputoFracDiff h α (fun k => u k - w k) n x =
      caputoFracDiff h α u n x - caputoFracDiff h α w n x := by
  simp only [caputoFracDiff_def, fracSum_def, backwardDiff_def, Pi.smul_apply, Pi.sub_apply,
    Finset.sum_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  simp_rw [mul_left_comm _ h⁻¹]
  ring

private lemma rlFracDiff_fracSum {h : ℝ} (hh : 0 < h) (α : ℝ) (g : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    rlFracDiff h α (fracSum h α g) n = g n := by
  rw [rlFracDiff_def]
  have hsemi : fracSum h (1 - α) (fracSum h α g) = fracSum h 1 g := by
    ext k
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [fracSum_fracSum hh (1 - α) α g (Nat.one_le_iff_ne_zero.mpr hk0), sub_add_cancel]
  rw [hsemi]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [backwardDiff_def, Nat.succ_sub_one, fracSum_def, fracSum_def, Real.rpow_one]
  simp_rw [cesaroNumberReal_one_left, one_smul, smul_eq_mul]
  have hdisj : Disjoint (Finset.Icc 1 m) ({m + 1} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hunion : Finset.Icc 1 m ∪ ({m + 1} : Finset ℕ) = Finset.Icc 1 (m + 1) := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
  rw [← hunion, Finset.sum_union hdisj, Finset.sum_singleton, mul_add, add_sub_cancel_left,
    ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul]

/-! ### Existence of `L^p(E)` Distributional Solutions -/

private lemma norm_discreteGaussian_convolution_le {n : ℕ} (hn : 1 ≤ n) {h : ℝ} (hh : 0 < h)
    {ψ : E → ℝ} (hψ : Continuous ψ) {M : ℝ} (hM : ∀ x : E, ‖ψ x‖ ≤ M) (y : E) :
    ‖(discreteGaussian n h ⋆ ψ) y‖ ≤ M := by
  rw [convolution_def]
  have hint : Integrable (fun x : E => discreteGaussian n h x * ψ (y - x)) volume := by
    rw [show (fun x : E => discreteGaussian n h x * ψ (y - x)) =
        fun x => ψ (y - x) * discreteGaussian n h x by ext x; ring]
    exact (integrable_discreteGaussian hn hh).bdd_mul
      (hψ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hM (y - x))
  calc ‖∫ x : E, (ContinuousLinearMap.lsmul ℝ ℝ (discreteGaussian n h x)) (ψ (y - x))‖
      ≤ ∫ x : E, ‖discreteGaussian n h x * ψ (y - x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : E, discreteGaussian n h x * M := by
        refine integral_mono hint.norm ((integrable_discreteGaussian hn hh).mul_const M) fun x => ?_
        rw [norm_mul, Real.norm_of_nonneg (discreteGaussian_nonneg n hh.le x)]
        exact mul_le_mul_of_nonneg_left (hM (y - x)) (discreteGaussian_nonneg n hh.le x)
    _ = M := by rw [integral_mul_const, integral_discreteGaussian hn hh, one_mul]

private lemma ae_summable_fundamentalSol_series {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (w : ℕ) :
    ∀ᵐ x : E ∂volume, Summable fun j : ℕ =>
      discreteScaledWright h α (1 - α) (w - 1) j * discreteGaussian (j + 1) h x := by
  by_cases hN : Module.finrank ℝ E = 0
  · refine Filter.Eventually.of_forall fun x => Summable.of_norm ?_
    simpa only [Real.norm_eq_abs] using
      summable_abs_discreteScaledWright_mul_discreteGaussian_of_finrank_le_one
        hh hα0 hα1 hh2 w (by omega) x
  · have : Nontrivial E := Module.finrank_pos_iff.mp (Nat.pos_of_ne_zero hN)
    have hae : ∀ᵐ x : E ∂volume, x ≠ 0 := by
      rw [ae_iff, show {x : E | ¬ x ≠ 0} = {(0 : E)} by ext x; simp]
      exact measure_singleton (0 : E)
    filter_upwards [hae] with x hx
    refine Summable.of_norm ?_
    simpa only [Real.norm_eq_abs] using
      summable_abs_discreteScaledWright_mul_discreteGaussian hh hα0 hα1 hh2 w hx

private lemma fundamentalSol_convolution_eq_tsum {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {ψ : E → ℝ} (hψ : Continuous ψ)
    {M : ℝ} (hM : ∀ x : E, ‖ψ x‖ ≤ M) (w : ℕ) (y : E) :
    (fundamentalSol h α w ⋆ ψ) y = ∑' j : ℕ,
      discreteScaledWright h α (1 - α) (w - 1) j * (discreteGaussian (j + 1) h ⋆ ψ) y := by
  let F : ℕ → E → ℝ := fun j x =>
    discreteScaledWright h α (1 - α) (w - 1) j * discreteGaussian (j + 1) h x * ψ (y - x)
  have hF_int : ∀ j : ℕ, Integrable (F j) volume := fun j => by
    rw [show F j = fun x : E => ψ (y - x) *
        (discreteScaledWright h α (1 - α) (w - 1) j * discreteGaussian (j + 1) h x) by
      ext x; dsimp [F]; ring]
    exact ((integrable_discreteGaussian (Nat.succ_pos j) hh).const_mul _).bdd_mul
      (hψ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hM (y - x))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hF_sum : Summable fun j : ℕ => ∫ x : E, ‖F j x‖ := by
    refine ((summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (w - 1)).mul_right
      M).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun j => ?_
    calc ∫ x : E, ‖F j x‖
        ≤ ∫ x : E, |discreteScaledWright h α (1 - α) (w - 1) j| * M *
            discreteGaussian (j + 1) h x := by
          refine integral_mono (hF_int j).norm
            ((integrable_discreteGaussian (Nat.succ_pos j) hh).const_mul _) fun x => ?_
          dsimp only [F]
          rw [norm_mul, norm_mul, Real.norm_eq_abs,
            Real.norm_of_nonneg (discreteGaussian_nonneg (j + 1) hh.le x), Real.norm_eq_abs]
          calc |discreteScaledWright h α (1 - α) (w - 1) j| *
                discreteGaussian (j + 1) h x * |ψ (y - x)|
              ≤ |discreteScaledWright h α (1 - α) (w - 1) j| *
                  discreteGaussian (j + 1) h x * M :=
                mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.trans_le (hM (y - x)))
                  (mul_nonneg (abs_nonneg _) (discreteGaussian_nonneg (j + 1) hh.le x))
            _ = |discreteScaledWright h α (1 - α) (w - 1) j| * M *
                  discreteGaussian (j + 1) h x := by ring
      _ = |discreteScaledWright h α (1 - α) (w - 1) j| * M := by
          rw [integral_const_mul, integral_discreteGaussian (Nat.succ_pos j) hh, mul_one]
  have hhs := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∑' j : ℕ, ∫ x : E, F j x) = ∑' j : ℕ,
      discreteScaledWright h α (1 - α) (w - 1) j * (discreteGaussian (j + 1) h ⋆ ψ) y := by
    refine tsum_congr fun j => ?_
    simp only [F, mul_assoc, integral_const_mul, convolution_def,
      ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hrhs : (∫ x : E, ∑' j : ℕ, F j x) = (fundamentalSol h α w ⋆ ψ) y := by
    rw [convolution_def]
    refine integral_congr_ae ?_
    filter_upwards [ae_summable_fundamentalSol_series hh hα0 hα1 hh2 w] with x hx
    simp only [F, fundamentalSol_apply, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    exact hx.tsum_mul_right (ψ (y - x))
  rw [← hlhs, hhs.tsum_eq, hrhs]

private lemma fundamentalSol_convolution_laplacian_eq {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (w : ℕ) (y : E) :
    (fundamentalSol h α w ⋆ Δ φ) y =
      (∑' j : ℕ, discreteScaledWright h α (1 - 2 * α) (w - 1) j *
          (discreteGaussian (j + 1) h ⋆ φ) y) -
        h ^ (-α) * cesaroNumberReal (1 - α) (w - 1) * φ y := by
  obtain ⟨Cφ, hCφ0, hCφ⟩ := hφc.exists_bound_iteratedFDeriv_of_contDiff hφ
  have hφ_bd : ∀ z : E, ‖φ z‖ ≤ Cφ := fun z => by
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hCφ 0 (by omega) z
  have hΔφ_bd : ∀ z : E, ‖Δ φ z‖ ≤ ‖laplacianTraceCLM E‖ * Cφ := fun z => by
    rw [laplacian_eq_laplacianTraceCLM]
    exact ((laplacianTraceCLM E).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hCφ 2 le_rfl z) (norm_nonneg _))
  rw [fundamentalSol_convolution_eq_tsum hh hα0 hα1 hh2 hφ.continuous_laplacian hΔφ_bd w y]
  let a : ℕ → ℝ := fun j => discreteScaledWright h α (1 - α) (w - 1) j
  let G : ℕ → ℝ := fun j => discreteHeatSol h φ j y
  have hG_bd : ∀ j : ℕ, ‖G j‖ ≤ Cφ := fun j => by
    cases j with
    | zero => simpa [G] using hφ_bd y
    | succ m =>
      simpa [G] using norm_discreteGaussian_convolution_le (Nat.succ_pos m) hh hφ.continuous hφ_bd y
  have hterm : ∀ j : ℕ, a j * (discreteGaussian (j + 1) h ⋆ Δ φ) y =
      h⁻¹ * (a j * G (j + 1)) - h⁻¹ * (a j * G j) := fun j => by
    have hlap : (discreteGaussian (j + 1) h ⋆ Δ φ) y =
        backwardDiff h (discreteHeatSol h φ) (j + 1) y := by
      have hconv_lap := congrFun (hφc.laplacian_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (integrable_discreteGaussian (Nat.succ_pos j) hh).locallyIntegrable hφ) y
      rw [← hconv_lap, ← discreteHeatSol_succ h φ j,
        ← backwardDiff_discreteHeatSol_eq_laplacian hh hφ (fun k hk => ⟨Cφ, hCφ k hk⟩)
          (Nat.succ_pos j) y]
    rw [hlap, backwardDiff_def, Pi.smul_apply, Pi.sub_apply, Nat.add_sub_cancel, smul_eq_mul]
    dsimp only [G]; ring
  have hs_a : Summable fun j : ℕ => |a j| :=
    summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - α) (w - 1)
  have hs1 : Summable fun j : ℕ => h⁻¹ * (a j * G (j + 1)) := by
    refine ((hs_a.mul_left (|h⁻¹| * Cφ))).of_norm_bounded fun j => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |h⁻¹| * (|a j| * ‖G (j + 1)‖)
        ≤ |h⁻¹| * (|a j| * Cφ) := by gcongr; exact hG_bd (j + 1)
      _ = |h⁻¹| * Cφ * |a j| := by ring
  have hs2 : Summable fun j : ℕ => h⁻¹ * (a j * G j) := by
    refine ((hs_a.mul_left (|h⁻¹| * Cφ))).of_norm_bounded fun j => ?_
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |h⁻¹| * (|a j| * ‖G j‖)
        ≤ |h⁻¹| * (|a j| * Cφ) := by gcongr; exact hG_bd j
      _ = |h⁻¹| * Cφ * |a j| := by ring
  have hs2_shift : Summable fun j : ℕ => h⁻¹ * (a (j + 1) * G (j + 1)) :=
    (summable_nat_add_iff 1).mpr hs2
  have ha0 : h⁻¹ * (a 0 * G 0) = h ^ (-α) * cesaroNumberReal (1 - α) (w - 1) * φ y := by
    dsimp only [a, G]
    rw [discreteScaledWright_zero_right hh α (1 - α) (w - 1), discreteHeatSol_zero]
    have hhpow : h⁻¹ * h ^ (1 - α) = h ^ (-α) := by
      rw [← Real.rpow_neg_one h, ← Real.rpow_add hh]; congr 1; ring
    linear_combination (cesaroNumberReal (1 - α) (w - 1) * φ y) * hhpow
  have hdiff : ∀ j : ℕ, h⁻¹ * (a j * G (j + 1)) - h⁻¹ * (a (j + 1) * G (j + 1)) =
      discreteScaledWright h α (1 - 2 * α) (w - 1) j * (discreteGaussian (j + 1) h ⋆ φ) y := by
    intro j
    have hsub := discreteScaledWright_sub_succ hh α (1 - α) (w - 1) j
    have hinv : h⁻¹ * (a j - a (j + 1)) = discreteScaledWright h α (1 - 2 * α) (w - 1) j := by
      dsimp only [a]
      rw [hsub, ← mul_assoc, inv_mul_cancel₀ hh.ne', one_mul, show (1 - α) - α = 1 - 2 * α by ring]
    calc h⁻¹ * (a j * G (j + 1)) - h⁻¹ * (a (j + 1) * G (j + 1))
        = (h⁻¹ * (a j - a (j + 1))) * G (j + 1) := by ring
      _ = discreteScaledWright h α (1 - 2 * α) (w - 1) j * (discreteGaussian (j + 1) h ⋆ φ) y := by
          rw [hinv]; dsimp only [G]; rw [discreteHeatSol_succ]
  rw [tsum_congr hterm, hs1.tsum_sub hs2, hs2.tsum_eq_zero_add,
    show (∑' j : ℕ, h⁻¹ * (a j * G (j + 1))) -
        (h⁻¹ * (a 0 * G 0) + ∑' j : ℕ, h⁻¹ * (a (j + 1) * G (j + 1))) =
      ((∑' j : ℕ, h⁻¹ * (a j * G (j + 1))) - ∑' j : ℕ, h⁻¹ * (a (j + 1) * G (j + 1))) -
        h⁻¹ * (a 0 * G 0) by ring,
    ← hs1.tsum_sub hs2_shift, ha0, tsum_congr hdiff]

private lemma fracSum_fundamentalSol_convolution_laplacian {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (n : ℕ) (y : E) :
    fracSum h α (fun w => (fundamentalSol h α w ⋆ Δ φ) y) n = fracHeatSol h α φ n y - φ y := by
  cases n with
  | zero => simp
  | succ m =>
    obtain ⟨Cφ, hCφ0, hCφ⟩ := hφc.exists_bound_iteratedFDeriv_of_contDiff hφ
    have hφ_bd : ∀ z : E, ‖φ z‖ ≤ Cφ := fun z => by
      rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]; exact hCφ 0 (by omega) z
    let G : ℕ → ℝ := fun j => (discreteGaussian (j + 1) h ⋆ φ) y
    have hG_bd : ∀ j : ℕ, ‖G j‖ ≤ Cφ := fun j =>
      norm_discreteGaussian_convolution_le (Nat.succ_pos j) hh hφ.continuous hφ_bd y
    have hs_term : ∀ p : ℕ, Summable fun j : ℕ =>
        cesaroNumberReal α (m - p) * (discreteScaledWright h α (1 - 2 * α) p j * G j) := fun p => by
      have hs := (summable_abs_discreteScaledWright_right hh hα0 hα1 hh2 (1 - 2 * α) p).mul_left
        (|cesaroNumberReal α (m - p)| * Cφ)
      refine hs.of_norm_bounded fun j => ?_
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |cesaroNumberReal α (m - p)| * (|discreteScaledWright h α (1 - 2 * α) p j| * ‖G j‖)
          ≤ |cesaroNumberReal α (m - p)| * (|discreteScaledWright h α (1 - 2 * α) p j| * Cφ) := by
            gcongr; exact hG_bd j
        _ = |cesaroNumberReal α (m - p)| * Cφ * |discreteScaledWright h α (1 - 2 * α) p j| := by
            ring
    rw [fracSum_def, smul_eq_mul]
    simp_rw [smul_eq_mul]
    have hreindex : ∑ w ∈ Finset.Icc 1 (m + 1),
        cesaroNumberReal α (m + 1 - w) * (fundamentalSol h α w ⋆ Δ φ) y =
        ∑ p ∈ Finset.range (m + 1),
          cesaroNumberReal α (m - p) * (fundamentalSol h α (p + 1) ⋆ Δ φ) y := by
      refine Finset.sum_nbij' (fun w => w - 1) (fun p => p + 1) ?_ ?_ ?_ ?_ ?_
      · intro w hw; rw [Finset.mem_Icc] at hw; rw [Finset.mem_range]; omega
      · intro p hp; rw [Finset.mem_range] at hp; rw [Finset.mem_Icc]; omega
      · intro w hw; rw [Finset.mem_Icc] at hw; omega
      · intro p _; omega
      · intro w hw
        rw [Finset.mem_Icc] at hw
        rw [show m + 1 - w = m - (w - 1) by omega, show w - 1 + 1 = w by omega]
    rw [hreindex]
    simp_rw [fundamentalSol_convolution_laplacian_eq hh hα0 hα1 hh2 hφ hφc _ y, Nat.add_sub_cancel,
      mul_sub, Finset.sum_sub_distrib, mul_sub]
    have hmain : h ^ α * ∑ p ∈ Finset.range (m + 1), cesaroNumberReal α (m - p) *
        ∑' j : ℕ, discreteScaledWright h α (1 - 2 * α) p j * G j =
        fracHeatSol h α φ (m + 1) y := by
      have hpull : ∑ p ∈ Finset.range (m + 1), cesaroNumberReal α (m - p) *
          ∑' j : ℕ, discreteScaledWright h α (1 - 2 * α) p j * G j =
          ∑' j : ℕ, ∑ p ∈ Finset.range (m + 1),
            cesaroNumberReal α (m - p) * (discreteScaledWright h α (1 - 2 * α) p j * G j) := by
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum (fun p _ => hs_term p)).symm
      rw [hpull, ← tsum_mul_left, fracHeatSol_succ,
        fundamentalSol_convolution_eq_tsum hh hα0 hα1 hh2 hφ.continuous hφ_bd (m + 1) y,
        Nat.add_sub_cancel]
      refine tsum_congr fun j => ?_
      have hadd := discreteScaledWright_add hh α α (1 - 2 * α) m j
      rw [show α + (1 - 2 * α) = 1 - α by ring] at hadd
      calc h ^ α * ∑ p ∈ Finset.range (m + 1),
            cesaroNumberReal α (m - p) * (discreteScaledWright h α (1 - 2 * α) p j * G j)
          = h ^ α * ∑ p ∈ Finset.range (m + 1),
              (cesaroNumberReal α (m - p) * discreteScaledWright h α (1 - 2 * α) p j) * G j := by
            congr 1; exact Finset.sum_congr rfl fun p _ => by ring
        _ = (h ^ α * ∑ p ∈ Finset.range (m + 1),
              cesaroNumberReal α (m - p) * discreteScaledWright h α (1 - 2 * α) p j) * G j := by
            rw [← Finset.sum_mul, mul_assoc]
        _ = discreteScaledWright h α (1 - α) m j * G j := by rw [← hadd]
    have hrem : h ^ α * ∑ p ∈ Finset.range (m + 1), cesaroNumberReal α (m - p) *
        (h ^ (-α) * cesaroNumberReal (1 - α) p * φ y) = φ y := by
      have hces := cesaroNumberReal_add α (1 - α) m
      rw [add_sub_cancel, cesaroNumberReal_one_left] at hces
      calc h ^ α * ∑ p ∈ Finset.range (m + 1),
            cesaroNumberReal α (m - p) * (h ^ (-α) * cesaroNumberReal (1 - α) p * φ y)
          = (h ^ α * h ^ (-α)) * (∑ p ∈ Finset.range (m + 1),
              cesaroNumberReal α (m - p) * cesaroNumberReal (1 - α) p) * φ y := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p _ => by ring
        _ = φ y := by
            rw [← Real.rpow_add hh, add_neg_cancel, Real.rpow_zero, one_mul, hces, one_mul]
    rw [hmain, hrem]

private lemma caputoFracDiff_fracHeatSol_eq_convolution_laplacian {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {φ : E → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) {n : ℕ} (hn : 1 ≤ n) (y : E) :
    caputoFracDiff h α (fun w => fracHeatSol h α φ w y) n = (fundamentalSol h α n ⋆ Δ φ) y := by
  have hfs : (fun k => fracSum h α (fun w => (fundamentalSol h α w ⋆ Δ φ) y) k) =
      fun k => fracHeatSol h α φ k y - fracHeatSol h α φ 0 y := by
    ext k
    rw [fracHeatSol_zero]
    exact fracSum_fundamentalSol_convolution_laplacian hh hα0 hα1 hh2 hφ hφc k y
  rw [caputoFracDiff_eq_rlFracDiff_sub hh α (fun w => fracHeatSol h α φ w y) hn, ← hfs,
    rlFracDiff_fracSum hh α (fun w => (fundamentalSol h α w ⋆ Δ φ) y) hn]

/-- For `f ∈ L^p(E)` (`1 ≤ p ≤ ∞`), `0 < α < 1`, and `0 < h < 2 ^ ((1 - α)⁻¹)`,
`fracHeatSol h α f` is a distributional solution of the discrete-in-time fractional diffusion
equation. -/
theorem isDistributionalFracHeatSol_fracHeatSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p volume) :
    IsDistributionalFracHeatSol h α f (fracHeatSol h α f) := by
  rw [isDistributionalFracHeatSol_iff]
  refine ⟨by rw [fracHeatSol_zero], fun n hn φ hφ hφc => ?_⟩
  have huφ : ∀ k : ℕ, Integrable (fun x : E => fracHeatSol h α f k x * φ x) volume := fun k =>
    integrable_mul_of_memLp_hasCompactSupport hp (memLp_fracHeatSol hh hα0 hα1 hh2 hp hf k)
      hφ.continuous hφc
  have hdual : ∀ k : ℕ, Integrable (fun y : E => fracHeatSol h α φ k y * f y) volume ∧
      ∫ x : E, fracHeatSol h α f k x * φ x = ∫ y : E, fracHeatSol h α φ k y * f y := fun k => by
    cases k with
    | zero =>
      refine ⟨?_, by simp_rw [fracHeatSol_zero, mul_comm]⟩
      simpa only [fracHeatSol_zero, mul_comm] using
        integrable_mul_of_memLp_hasCompactSupport hp hf hφ.continuous hφc
    | succ m =>
      have hadj := integral_convolution_mul_eq_of_even (measurable_fundamentalSol hh α (m + 1))
        (integrable_fundamentalSol hh hα0 hα1 hh2 (m + 1)) (fundamentalSol_neg h α (m + 1))
        hp hf hφ.continuous hφc
      refine ⟨?_, ?_⟩
      · simpa only [fracHeatSol_succ, mul_comm] using hadj.1
      · simpa only [fracHeatSol_succ, mul_comm] using hadj.2
  have hadj_Δ := integral_convolution_mul_eq_of_even (measurable_fundamentalSol hh α n)
    (integrable_fundamentalSol hh hα0 hα1 hh2 n) (fundamentalSol_neg h α n) hp hf
    hφ.continuous_laplacian hφc.laplacian
  rw [(integral_caputoFracDiff_mul h α huφ n).2,
    show (fun k => ∫ x : E, fracHeatSol h α f k x * φ x) =
      fun k => ∫ y : E, fracHeatSol h α φ k y * f y from funext fun k => (hdual k).2,
    ← (integral_caputoFracDiff_mul h α (fun k => (hdual k).1) n).2]
  have hleft : ∫ y : E, caputoFracDiff h α (fun k => fracHeatSol h α φ k) n y * f y =
      ∫ y : E, f y * (fundamentalSol h α n ⋆ Δ φ) y := by
    congr 1; ext y
    rw [caputoFracDiff_apply,
      caputoFracDiff_fracHeatSol_eq_convolution_laplacian hh hα0 hα1 hh2 hφ hφc hn y, mul_comm]
  rw [hleft, ← hadj_Δ.2, fracHeatSol_of_one_le h α f hn]

/-! ### Uniqueness of `L^p(E)` Distributional Solutions -/

/-- Homogeneous uniqueness: any `L^p(E)` (`1 ≤ p ≤ ∞`) distributional solution of the
discrete-in-time fractional diffusion problem with `v 0 =ᵐ[volume] 0` vanishes almost everywhere
at every time step `n`. -/
theorem ae_eq_zero_of_distributional_frac_heat {h α : ℝ} (hh : 0 < h) {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : ℕ → E → ℝ} (hsol : IsDistributionalFracHeatSol h α 0 v)
    (hv : ∀ n : ℕ, MemLp (v n) p volume) : ∀ n : ℕ, v n =ᵐ[volume] 0 := by
  obtain ⟨hsol0, hsol_pde⟩ := (isDistributionalFracHeatSol_iff _ _ _ _).mp hsol
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => exact hsol0
    | succ m =>
      have hn : 1 ≤ m + 1 := Nat.succ_pos m
      refine ae_eq_zero_of_integral_sub_laplacian_eq_zero (Real.rpow_pos_of_pos hh α) hp
        (hv (m + 1)) fun φ hφ hφc => ?_
      let G : ℕ → ℝ := fun k => ∫ x : E, v k x * φ x
      have hvφ : ∀ k : ℕ, Integrable (fun x : E => v k x * φ x) volume := fun k =>
        integrable_mul_of_memLp_hasCompactSupport hp (hv k) hφ.continuous hφc
      have hG0 : G 0 = 0 := by
        dsimp only [G]
        rw [integral_congr_ae (g := fun _ : E => (0 : ℝ))
          (by filter_upwards [hsol0] with x hx; rw [hx, Pi.zero_apply, zero_mul]), integral_zero]
      have hinv : fracSum h α (caputoFracDiff h α G) (m + 1) = G (m + 1) := by
        rw [fracSum_caputoFracDiff hh α G hn, hG0, sub_zero]
      have hsum : fracSum h α (caputoFracDiff h α G) (m + 1) =
          h ^ α * ∫ x : E, v (m + 1) x * Δ φ x := by
        rw [fracSum_def, smul_eq_mul]
        simp_rw [smul_eq_mul]
        congr 1
        have hterm : ∀ j ∈ Finset.Icc 1 (m + 1),
            cesaroNumberReal α (m + 1 - j) * caputoFracDiff h α G j =
              cesaroNumberReal α (m + 1 - j) * ∫ x : E, v j x * Δ φ x := fun j hj => by
          rw [← (integral_caputoFracDiff_mul h α hvφ j).2,
            hsol_pde (Finset.mem_Icc.mp hj).1 φ hφ hφc]
        rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single (m + 1)]
        · rw [Nat.sub_self, cesaroNumberReal_zero_right, one_mul]
        · intro j hj hjn
          have hjlt : j < m + 1 := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjn
          have hj0 : ∫ x : E, v j x * Δ φ x = 0 := by
            rw [integral_congr_ae (g := fun _ : E => (0 : ℝ))
              (by filter_upwards [ih j hjlt] with x hx; rw [hx, Pi.zero_apply, zero_mul]),
              integral_zero]
          rw [hj0, mul_zero]
        · intro hmem
          exact (hmem (Finset.right_mem_Icc.mpr hn)).elim
      have hmul : ∫ x : E, v (m + 1) x * φ x = h ^ α * ∫ x : E, v (m + 1) x * Δ φ x :=
        hinv.symm.trans hsum
      rw [show (fun y : E => v (m + 1) y * (φ y - h ^ α * Δ φ y)) =
          fun y : E => v (m + 1) y * φ y - (v (m + 1) y * Δ φ y) * h ^ α by ext y; ring,
        integral_sub (hvφ (m + 1)) ((integrable_mul_of_memLp_hasCompactSupport hp (hv (m + 1))
          hφ.continuous_laplacian hφc.laplacian).mul_const (h ^ α)),
        integral_mul_const, hmul]
      ring

/-- Uniqueness in `L^p(E)` (`1 ≤ p ≤ ∞`) for the discrete-in-time fractional diffusion problem
when `0 < α < 1` and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem fracHeatSol_unique_ae {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {p : ℝ≥0∞} (hp : 1 ≤ p) {f : E → ℝ}
    (hf : MemLp f p volume) {u : ℕ → E → ℝ} (hu_lp : ∀ n : ℕ, MemLp (u n) p volume)
    (hu_sol : IsDistributionalFracHeatSol h α f u) (n : ℕ) :
    u n =ᵐ[volume] fracHeatSol h α f n := by
  let v : ℕ → E → ℝ := fun k => u k - fracHeatSol h α f k
  have hv_lp : ∀ k : ℕ, MemLp (v k) p volume := fun k =>
    (hu_lp k).sub (memLp_fracHeatSol hh hα0 hα1 hh2 hp hf k)
  obtain ⟨hu_sol0, hu_sol_pde⟩ := (isDistributionalFracHeatSol_iff _ _ _ _).mp hu_sol
  obtain ⟨hu0_0, hu0_pde⟩ := (isDistributionalFracHeatSol_iff _ _ _ _).mp
    (isDistributionalFracHeatSol_fracHeatSol hh hα0 hα1 hh2 hp hf)
  have hv_sol : IsDistributionalFracHeatSol h α 0 v := by
    rw [isDistributionalFracHeatSol_iff]
    refine ⟨?_, fun k hk φ hφ hφc => ?_⟩
    · filter_upwards [hu_sol0, hu0_0] with x hx1 hx2
      simp [v, hx1, hx2]
    · have hu_int := (integral_caputoFracDiff_mul h α (fun j =>
        integrable_mul_of_memLp_hasCompactSupport hp (hu_lp j) hφ.continuous hφc) k).1
      have h0_int := (integral_caputoFracDiff_mul h α (fun j =>
        integrable_mul_of_memLp_hasCompactSupport hp (memLp_fracHeatSol hh hα0 hα1 hh2 hp hf j)
          hφ.continuous hφc) k).1
      rw [show (fun x : E => caputoFracDiff h α v k x * φ x) =
            fun x : E => caputoFracDiff h α u k x * φ x -
              caputoFracDiff h α (fracHeatSol h α f) k x * φ x by
            ext x; simp only [v, caputoFracDiff_sub]; ring,
        integral_sub hu_int h0_int, hu_sol_pde hk φ hφ hφc, hu0_pde hk φ hφ hφc,
        show (fun x : E => v k x * Δ φ x) =
            fun x : E => u k x * Δ φ x - fracHeatSol h α f k x * Δ φ x by
          ext x; simp [v, sub_mul],
        integral_sub (integrable_mul_of_memLp_hasCompactSupport hp (hu_lp k)
          hφ.continuous_laplacian hφc.laplacian) (integrable_mul_of_memLp_hasCompactSupport hp
            (memLp_fracHeatSol hh hα0 hα1 hh2 hp hf k) hφ.continuous_laplacian hφc.laplacian)]
  filter_upwards [ae_eq_zero_of_distributional_frac_heat hh hp hv_sol hv_lp n] with x hx
  simpa [v, sub_eq_zero] using hx

/-! ### `L^1` Mass and First-Moment Conservation -/

/-- Preservation of `L^1(E)` integrability under `fracHeatSol` for `0 < α < 1` and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integrable_fracHeatSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {f : E → ℝ} (hf : Integrable f volume) (n : ℕ) :
    Integrable (fracHeatSol h α f n) volume :=
  memLp_one_iff_integrable.mp
    (memLp_fracHeatSol hh hα0 hα1 hh2 le_rfl (memLp_one_iff_integrable.mpr hf) n)

/-- Conservation of total spatial mass `∫_E u(n h, x) dx = ∫_E f(x) dx` for `f ∈ L^1(E)`,
`0 < α < 1`, and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integral_fracHeatSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {f : E → ℝ} (hf : Integrable f volume) (n : ℕ) :
    ∫ x : E, fracHeatSol h α f n x = ∫ x : E, f x := by
  cases n with
  | zero => rw [fracHeatSol_zero]
  | succ m =>
    rw [fracHeatSol_succ]
    refine (MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (integrable_fundamentalSol hh hα0 hα1 hh2 (m + 1)) hf).trans ?_
    rw [ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      integral_fundamentalSol hh hα0 hα1 hh2 (m + 1), one_mul]

private lemma integrable_norm_sq_mul_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Integrable (fun x : E => ‖x‖ ^ 2 * fundamentalSol h α n x) volume := by
  refine ⟨((continuous_norm.pow 2).measurable.mul
    (measurable_fundamentalSol hh α n)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : (fun x : E => ‖‖x‖ ^ 2 * fundamentalSol h α n x‖ₑ) ≤ fun x : E =>
      ∑' j : ℕ, ‖discreteScaledWright h α (1 - α) (n - 1) j *
        (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖ₑ := fun x => by
    dsimp only
    rw [eNorm_mul, fundamentalSol_apply]
    calc ‖‖x‖ ^ 2‖ₑ * ‖∑' j : ℕ, discreteScaledWright h α (1 - α) (n - 1) j *
            discreteGaussian (j + 1) h x‖ₑ
        ≤ ‖‖x‖ ^ 2‖ₑ * ∑' j : ℕ, ‖discreteScaledWright h α (1 - α) (n - 1) j *
            discreteGaussian (j + 1) h x‖ₑ := by
          gcongr; exact eNorm_tsum_le_tsum_eNorm
      _ = ∑' j : ℕ, ‖discreteScaledWright h α (1 - α) (n - 1) j *
            (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖ₑ := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun j => ?_
          rw [← eNorm_mul]
          congr 1; ring
  have hterm_meas : ∀ j : ℕ, Measurable fun x : E =>
      ‖discreteScaledWright h α (1 - α) (n - 1) j *
        (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖ₑ := fun j =>
    (measurable_const.mul ((continuous_norm.pow 2).measurable.mul
      (measurable_discreteGaussian (Nat.succ_pos j) hh))).eNorm
  have hterm_int : ∀ j : ℕ,
      (∫⁻ x : E, ‖discreteScaledWright h α (1 - α) (n - 1) j *
          (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖ₑ) =
        ENNReal.ofReal (|discreteScaledWright h α (1 - α) (n - 1) j| *
          (2 * (Module.finrank ℝ E : ℝ) * ((j + 1 : ℕ) : ℝ) * h)) := fun j => by
    have hsq := integral_norm_sq_mul_discreteGaussian (E := E) (Nat.succ_pos j) hh
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (hsq.1.const_mul _)]
    congr 1
    rw [show (fun x : E => ‖discreteScaledWright h α (1 - α) (n - 1) j *
          (‖x‖ ^ 2 * discreteGaussian (j + 1) h x)‖) =
        fun x : E => |discreteScaledWright h α (1 - α) (n - 1) j| *
          (‖x‖ ^ 2 * discreteGaussian (j + 1) h x) by
      ext x
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (sq_nonneg ‖x‖) (discreteGaussian_nonneg (j + 1) hh.le x))],
      integral_const_mul, hsq.2]
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbd⟩ :=
    exists_abs_discreteScaledWright_le_geom hh hα0 hα1 hh2 (1 - α) (n - 1)
  have hsum_jq : Summable fun j : ℕ => ((j + 1 : ℕ) : ℝ) * q ^ j := by
    have h1 := summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := q)
      (by rw [Real.norm_of_nonneg hq0.le]; exact hq1)
    have h0 := summable_geometric_of_lt_one hq0.le hq1
    exact (h1.add h0).congr fun j => by push_cast; rw [pow_one]; ring
  have hsum_bd : Summable fun j : ℕ =>
      |discreteScaledWright h α (1 - α) (n - 1) j| *
        (2 * (Module.finrank ℝ E : ℝ) * ((j + 1 : ℕ) : ℝ) * h) := by
    refine (hsum_jq.mul_left (C * (2 * (Module.finrank ℝ E : ℝ) * h))).of_nonneg_of_le
      (fun j => by positivity) fun j => ?_
    calc |discreteScaledWright h α (1 - α) (n - 1) j| *
          (2 * (Module.finrank ℝ E : ℝ) * ((j + 1 : ℕ) : ℝ) * h)
        ≤ (C * q ^ j) * (2 * (Module.finrank ℝ E : ℝ) * ((j + 1 : ℕ) : ℝ) * h) := by
          gcongr; exact hbd j
      _ = C * (2 * (Module.finrank ℝ E : ℝ) * h) * (((j + 1 : ℕ) : ℝ) * q ^ j) := by ring
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_tsum (fun j => (hterm_meas j).aemeasurable)]
  simp_rw [hterm_int]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum_bd]
  exact ENNReal.ofReal_lt_top

/-- First-moment `L^1(E)` integrability of `x ↦ ‖x‖ * fundamentalSol h α n x` for `0 < α < 1` and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integrable_norm_mul_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Integrable (fun x : E => ‖x‖ * fundamentalSol h α n x) volume := by
  refine ((integrable_fundamentalSol (E := E) hh hα0 hα1 hh2 n).norm.add
    (integrable_norm_sq_mul_fundamentalSol (E := E) hh hα0 hα1 hh2 n).norm).mono'
    (continuous_norm.aestronglyMeasurable.mul
      (measurable_fundamentalSol hh α n).aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_mul, Real.norm_of_nonneg (norm_nonneg x), Pi.add_apply, norm_mul,
    Real.norm_of_nonneg (sq_nonneg ‖x‖)]
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  calc ‖x‖ * ‖fundamentalSol h α n x‖
      ≤ (1 + ‖x‖ ^ 2) * ‖fundamentalSol h α n x‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = ‖fundamentalSol h α n x‖ + ‖x‖ ^ 2 * ‖fundamentalSol h α n x‖ := by ring

/-- Vector-valued first-moment integrability of `x ↦ fundamentalSol h α n x • x` for `0 < α < 1`
and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integrable_smul_id_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Integrable (fun x : E => fundamentalSol h α n x • x) volume := by
  refine (integrable_norm_mul_fundamentalSol (E := E) hh hα0 hα1 hh2 n).norm.mono'
    ((measurable_fundamentalSol hh α n).aestronglyMeasurable.smul
      continuous_id.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_smul, norm_mul, Real.norm_of_nonneg (norm_nonneg x), mul_comm]

/-- Vanishing first moment `∫_E \mathcal{G}^α_{n,h}(x) • x dx = 0` for `0 < α < 1` and
`0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integral_smul_id_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    ∫ x : E, fundamentalSol h α n x • x = 0 := by
  let f : E → E := fun x => fundamentalSol h α n x • x
  have hint : Integrable f volume := integrable_smul_id_fundamentalSol (E := E) hh hα0 hα1 hh2 n
  have hneg : ∀ x : E, f (-x) = -f x := fun x => by
    simp only [f, fundamentalSol_neg, smul_neg]
  have hint_neg : Integrable (fun x : E => f (-x)) volume := by
    simpa only [show (fun x : E => f (-x)) = -f from funext hneg] using hint.neg
  have hadd := integral_add hint hint_neg
  have hsum0 : (fun x : E => f x + f (-x)) = fun _ => 0 := funext fun x => by
    rw [hneg, add_neg_cancel]
  rw [hsum0, integral_zero, integral_neg_eq_self f volume, ← two_smul ℝ] at hadd
  exact (smul_eq_zero.mp hadd.symm).resolve_left two_ne_zero

private lemma integrable_convolution_smul_id_and_integral {K f : E → ℝ}
    (hKm : Measurable K) (hK : Integrable K volume)
    (hxK : Integrable (fun z : E => ‖z‖ * ‖K z‖) volume) (hK1 : ∫ z : E, K z = 1)
    (hK_smul_int : Integrable (fun z : E => K z • z) volume)
    (hK_smul : ∫ z : E, K z • z = 0) (hf : Integrable f volume)
    (hxf : Integrable (fun y : E => ‖y‖ * ‖f y‖) volume) :
    Integrable (fun x : E => (K ⋆ f) x • x) volume ∧
      ∫ x : E, (K ⋆ f) x • x = ∫ y : E, f y • y := by
  let Φ : E × E → E := fun p => (f p.2 * K (p.1 - p.2)) • p.1
  have hΦm : AEStronglyMeasurable Φ (volume.prod volume) :=
    ((hf.aestronglyMeasurable.comp_snd.mul
      (hKm.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable).smul
      continuous_fst.aestronglyMeasurable)
  have hΦ_shift : ∀ y x : E,
      Φ (x, y) = (fun z : E => f y • (K z • z) + K z • (f y • y)) (x - y) := fun y x => by
    dsimp only [Φ]
    rw [smul_smul, smul_smul, mul_comm (K (x - y)) (f y), ← smul_add, sub_add_cancel]
  have hΦ_int : Integrable Φ (volume.prod volume) := by
    rw [integrable_prod_iff' hΦm]
    refine ⟨Filter.Eventually.of_forall fun y => ?_, ?_⟩
    · rw [show (fun x : E => Φ (x, y)) =
          fun x : E => (fun z : E => f y • (K z • z) + K z • (f y • y)) (x - y) from
        funext (hΦ_shift y)]
      exact ((hK_smul_int.smul (f y)).add (hK.smul_const (f y • y))).comp_sub_right y
    · have hbd : (fun y : E => ∫ x : E, ‖Φ (x, y)‖) ≤
          fun y : E => (∫ z : E, ‖z‖ * ‖K z‖) * ‖f y‖ +
            (∫ z : E, ‖K z‖) * (‖y‖ * ‖f y‖) := fun y => by
        have hdom_y : Integrable (fun x : E =>
            ‖f y‖ * (‖x - y‖ * ‖K (x - y)‖) + (‖y‖ * ‖f y‖) * ‖K (x - y)‖) volume :=
          ((hxK.comp_sub_right y).const_mul _).add ((hK.norm.comp_sub_right y).const_mul _)
        have hphi_y : Integrable (fun x : E => ‖Φ (x, y)‖) volume := by
          simp_rw [hΦ_shift y]
          exact (((hK_smul_int.smul (f y)).add (hK.smul_const (f y • y))).comp_sub_right y).norm
        calc ∫ x : E, ‖Φ (x, y)‖
            ≤ ∫ x : E, ‖f y‖ * (‖x - y‖ * ‖K (x - y)‖) +
                (‖y‖ * ‖f y‖) * ‖K (x - y)‖ := by
              refine integral_mono hphi_y hdom_y fun x => ?_
              dsimp only [Φ]
              rw [norm_smul, norm_mul]
              have htri : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
                simpa only [sub_add_cancel] using norm_add_le (x - y) y
              calc (‖f y‖ * ‖K (x - y)‖) * ‖x‖
                  ≤ (‖f y‖ * ‖K (x - y)‖) * (‖x - y‖ + ‖y‖) :=
                    mul_le_mul_of_nonneg_left htri (by positivity)
                _ = ‖f y‖ * (‖x - y‖ * ‖K (x - y)‖) + (‖y‖ * ‖f y‖) * ‖K (x - y)‖ := by ring
          _ = ‖f y‖ * (∫ z : E, ‖z‖ * ‖K z‖) + (‖y‖ * ‖f y‖) * (∫ z : E, ‖K z‖) := by
              rw [integral_add ((hxK.comp_sub_right y).const_mul _)
                  ((hK.norm.comp_sub_right y).const_mul _),
                integral_const_mul, integral_const_mul,
                integral_sub_right_eq_self (fun z => ‖z‖ * ‖K z‖) y,
                integral_sub_right_eq_self (fun z => ‖K z‖) y]
          _ = (∫ z : E, ‖z‖ * ‖K z‖) * ‖f y‖ + (∫ z : E, ‖K z‖) * (‖y‖ * ‖f y‖) := by ring
      have hint_dom : Integrable (fun y : E =>
          (∫ z : E, ‖z‖ * ‖K z‖) * ‖f y‖ + (∫ z : E, ‖K z‖) * (‖y‖ * ‖f y‖)) volume :=
        (hf.norm.const_mul _).add (hxf.const_mul _)
      refine hint_dom.mono' ?_ (Filter.Eventually.of_forall fun y => ?_)
      · exact hΦm.norm.prod_swap.integral_prod_right'
      · rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
        exact hbd y
  have hconv_eq : (fun x : E => (K ⋆ f) x • x) = fun x : E => ∫ y : E, Φ (x, y) := by
    ext x
    simp only [convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun z => K z * f (x - z)) volume x]
    simp_rw [sub_sub_cancel, mul_comm (K (x - _)) (f _)]
    exact (integral_smul_const (fun y => f y * K (x - y)) x).symm
  refine ⟨hconv_eq ▸ hΦ_int.integral_prod_left, ?_⟩
  rw [hconv_eq, integral_integral_swap hΦ_int]
  have hinner : ∀ y : E, ∫ x : E, Φ (x, y) = f y • y := fun y => by
    have h1 : Integrable (fun z : E => f y • (K z • z)) volume := hK_smul_int.smul (f y)
    have h2 : Integrable (fun z : E => K z • (f y • y)) volume := hK.smul_const (f y • y)
    rw [show (fun x : E => Φ (x, y)) =
        fun x : E => (fun z : E => f y • (K z • z) + K z • (f y • y)) (x - y) from
        funext (hΦ_shift y),
      integral_sub_right_eq_self (fun z => f y • (K z • z) + K z • (f y • y)) y,
      integral_add h1 h2, integral_smul, hK_smul, smul_zero, zero_add,
      integral_smul_const, hK1, one_smul]
  simp_rw [hinner]

private lemma integrable_norm_mul_norm_fundamentalSol {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α)
    (hα1 : α < 1) (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) (n : ℕ) :
    Integrable (fun z : E => ‖z‖ * ‖fundamentalSol h α n z‖) volume := by
  refine (integrable_norm_mul_fundamentalSol (E := E) hh hα0 hα1 hh2 n).norm.congr ?_
  refine Filter.Eventually.of_forall fun z => ?_
  dsimp only
  rw [norm_mul, Real.norm_of_nonneg (norm_nonneg z)]

/-- First-moment integrability of `fracHeatSol h α f n` when `f ∈ L^1(E)` and
`x ↦ ‖x‖ * ‖f x‖ ∈ L^1(E)`, for `0 < α < 1` and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integrable_fracHeatSol_smul_id {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) (n : ℕ) :
    Integrable (fun x : E => fracHeatSol h α f n x • x) volume := by
  cases n with
  | zero =>
    simp_rw [fracHeatSol_zero]
    refine hxf.mono' (hf.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_smul, mul_comm]
  | succ m =>
    rw [fracHeatSol_succ]
    exact (integrable_convolution_smul_id_and_integral (measurable_fundamentalSol hh α (m + 1))
      (integrable_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integrable_norm_mul_norm_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integral_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integrable_smul_id_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integral_smul_id_fundamentalSol hh hα0 hα1 hh2 (m + 1)) hf hxf).1

/-- Conservation of the vector-valued first spatial moment
`∫_E u(n h, x) • x dx = ∫_E f(x) • x dx` for `f ∈ L^1(E)` with `x ↦ ‖x‖ * ‖f x‖ ∈ L^1(E)`,
`0 < α < 1`, and `0 < h < 2 ^ ((1 - α)⁻¹)`. -/
theorem integral_fracHeatSol_smul_id {h α : ℝ} (hh : 0 < h) (hα0 : 0 < α) (hα1 : α < 1)
    (hh2 : h < (2 : ℝ) ^ ((1 - α)⁻¹)) {f : E → ℝ} (hf : Integrable f volume)
    (hxf : Integrable (fun x : E => ‖x‖ * ‖f x‖) volume) (n : ℕ) :
    ∫ x : E, fracHeatSol h α f n x • x = ∫ x : E, f x • x := by
  cases n with
  | zero => rw [fracHeatSol_zero]
  | succ m =>
    rw [fracHeatSol_succ]
    exact (integrable_convolution_smul_id_and_integral (measurable_fundamentalSol hh α (m + 1))
      (integrable_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integrable_norm_mul_norm_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integral_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integrable_smul_id_fundamentalSol hh hα0 hα1 hh2 (m + 1))
      (integral_smul_id_fundamentalSol hh hα0 hα1 hh2 (m + 1)) hf hxf).2

end FracHeatEquation

end Papers.arxiv_2102_10105

end
