module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jae Gil Choi, "Cameron-Storvick theorem
   associated with Gaussian paths on function space", arXiv:2104.06542,
   https://arxiv.org/abs/2104.06542. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2104_06542.GaussianPaths

import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Process.Filtration
import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import TauCeti.Probability.Martingale.MaximalInequality.L2
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Unconditional Paley--Wiener--Zygmund Composition Law on `C_{a,b}[0, T]`

This module removes the conditional existence hypothesis from the Paley--Wiener--Zygmund (PWZ)
composition law `\eqref{eq:Z-bsic-p}` in Section 2 (`main.tex`, lines 438--446) of Jae Gil Choi,
*Cameron--Storvick theorem associated with Gaussian paths on function space*
(`arXiv:2104.06542v2`): for every `w ∈ C'_{a,b}[0, T]` and `k ∈ C^*_{a,b}[0, T]`, the PWZ
stochastic integral `(w, \mathcal{Z}_k(x, ·))^~` exists and equals `(w ⊙ k, x)^~` for
`μ`-almost every `x ∈ C_{a,b}[0, T]`.

The main public theorems are `ae_hasPWZIntegral_gaussianPath`, `pwzIntegral_gaussianPath_ae`,
and `ae_tendsto_pwzPartialSum_gaussianPath`, proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2104.06542v2`), Section 2
  (`\eqref{eq:Z-bsic-p}`, lines 438--446).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2104_06542

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace

namespace GBMPParams

variable (P : GBMPParams)

private noncomputable abbrev μT (P : GBMPParams) := timeMeasure P.bEndNNReal
private noncomputable abbrev μW := canonicalWienerMeasure
private noncomputable abbrev L2T (P : GBMPParams) := Lp ℝ 2 (timeMeasure P.bEndNNReal)
private noncomputable abbrev L2W := Lp ℝ 2 canonicalWienerMeasure
private noncomputable abbrev IW (P : GBMPParams) :=
  isPreBrownianReal_wienerCoord.wienerIntegralL2 P.bEndNNReal
private noncomputable abbrev pSup (X : ℕ → L2W) (N : ℕ) := partialSups (fun n ↦ |X n|) N

/-! ### 1. Haar projection, pointwise multipliers, and Hadamard time-space representation -/

/-- Orthogonal projection onto the first `n` dyadic Haar basis vectors in
`Lp ℝ 2 (timeMeasure P.bEndNNReal)`. -/
noncomputable def haarProj (n : ℕ) (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
  ∑ j ∈ Finset.range n, ⟪f, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j

theorem haarProj_def (n : ℕ) (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj n f = ∑ j ∈ Finset.range n, ⟪f, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by rfl

theorem haarProj_zero (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj 0 f = 0 := by simp [haarProj_def]

theorem haarProj_add (n : ℕ) (f g : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj n (f + g) = P.haarProj n f + P.haarProj n g := by
  simp only [haarProj_def, inner_add_left, add_smul, Finset.sum_add_distrib]

theorem haarProj_sub (n : ℕ) (f g : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj n (f - g) = P.haarProj n f - P.haarProj n g := by
  simp only [haarProj_def, inner_sub_left, sub_smul, Finset.sum_sub_distrib]

theorem haarProj_smul (n : ℕ) (c : ℝ) (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj n (c • f) = c • P.haarProj n f := by
  simp only [haarProj_def, inner_smul_left, RCLike.conj_to_real, smul_smul, Finset.smul_sum]

private theorem inner_haarProj_haarTimeLp (k j : ℕ) (f : P.L2T) :
    ⟪P.haarProj k f, P.haarTimeLp j⟫_ℝ =
      if j ∈ Finset.range k then ⟪f, P.haarTimeLp j⟫_ℝ else 0 := by
  rw [haarProj_def, sum_inner]; simp only [inner_smul_left, RCLike.conj_to_real, mul_ite,
    mul_one, mul_zero, orthonormal_iff_ite.mp P.orthonormal_haarTimeLp, Finset.sum_ite_eq']

theorem haarProj_haarProj_of_le {k n : ℕ} (hkn : k ≤ n)
    (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    P.haarProj n (P.haarProj k f) = P.haarProj k f := by
  nth_rw 1 [haarProj_def]; simp_rw [P.inner_haarProj_haarTimeLp]
  rw [← Finset.sum_subset (Finset.range_mono hkn) (fun j _ hj ↦ by simp [hj]), haarProj_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

private theorem pairwise_inner_haarTimeLp_smul (a : ℕ → ℝ) :
    Pairwise fun i j ↦ ⟪a i • P.haarTimeLp i, a j • P.haarTimeLp j⟫_ℝ = 0 := fun i j hij ↦ by
  simp [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp P.orthonormal_haarTimeLp, hij]

private theorem norm_sq_orthogonal_sum {ι : Type*} (s : Finset ι) (v : ι → P.L2T)
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) :
    ‖∑ i ∈ s, v i‖ ^ 2 = ∑ i ∈ s, ‖v i‖ ^ 2 := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h0 : ⟪v a, ∑ i ∈ s, v i⟫_ℝ = 0 := by
      rw [inner_sum]; exact Finset.sum_eq_zero fun i hi ↦ hv (fun e ↦ ha (e ▸ hi))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih, norm_add_sq_real, h0, mul_zero,
      add_zero, add_comm]

theorem norm_haarProj_le (n : ℕ) (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    ‖P.haarProj n f‖ ≤ ‖f‖ := by
  have horth : ⟪f - P.haarProj n f, P.haarProj n f⟫_ℝ = 0 := by
    nth_rw 2 [haarProj_def]; rw [inner_sum]; exact Finset.sum_eq_zero fun j hj ↦ by
      simp [inner_smul_right, inner_sub_left, P.inner_haarProj_haarTimeLp, hj]
  have hpyth : ‖f‖ ^ 2 = ‖f - P.haarProj n f‖ ^ 2 + ‖P.haarProj n f‖ ^ 2 := by
    simpa [horth] using norm_add_sq_real (f - P.haarProj n f) (P.haarProj n f)
  nlinarith [norm_nonneg (P.haarProj n f), norm_nonneg f, sq_nonneg ‖f - P.haarProj n f‖]

private theorem ae_timeMeasure_mem_Ioc : ∀ᵐ u : ℝ≥0 ∂P.μT, u ∈ Ioc (0 : ℝ≥0) P.bEndNNReal := by
  dsimp only [μT]; rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc

private theorem ae_timeMeasure_notMem_of_null {M : Set ℝ} (hm : MeasurableSet M)
    (hM : (volume : Measure ℝ) M = 0) : ∀ᵐ u : ℝ≥0 ∂P.μT, (u : ℝ) ∉ M := by
  rw [ae_iff, show {u : ℝ≥0 | ¬ (u : ℝ) ∉ M} = ((↑) : ℝ≥0 → ℝ) ⁻¹' M by ext; simp,
    ← Measure.map_apply NNReal.continuous_coe.measurable hm, P.map_coe_timeMeasure_bEnd]
  exact le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans hM.le)

private theorem ae_timeMeasure_comp_bInv {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Icc 0 P.T)] g) :
    (fun u : ℝ≥0 ↦ f (P.bInv (u : ℝ))) =ᵐ[P.μT] fun u : ℝ≥0 ↦ g (P.bInv (u : ℝ)) := by
  let N := toMeasurable (volume : Measure ℝ) {t ∈ Icc 0 P.T | f t ≠ g t}
  have hN : (volume : Measure ℝ) N = 0 := by
    rw [measure_toMeasurable, show {t ∈ Icc 0 P.T | f t ≠ g t} =
      {t | ¬ (t ∈ Icc 0 P.T → f t = g t)} by ext t; simp [not_imp, and_assoc], ← ae_iff]
    exact (ae_restrict_iff' measurableSet_Icc).mp h
  let M := toMeasurable (volume : Measure ℝ) (P.b '' (N ∩ Icc 0 P.T))
  have hM : (volume : Measure ℝ) M = 0 := (measure_toMeasurable _).trans <|
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      ((P.hb_c1.differentiableOn one_ne_zero).mono inter_subset_right)
      (measure_mono_null inter_subset_left hN)
  filter_upwards [P.ae_timeMeasure_mem_Ioc,
    P.ae_timeMeasure_notMem_of_null (measurableSet_toMeasurable _ _) hM] with u hu hu_not
  by_contra hne; have hicc : (u : ℝ) ∈ Icc 0 (P.b P.T) :=
    ⟨u.coe_nonneg, P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr hu.2⟩
  exact hu_not (subset_toMeasurable _ _ ⟨P.bInv (u : ℝ),
    ⟨subset_toMeasurable _ _ ⟨P.bInv_mem_Icc hicc, hne⟩, P.bInv_mem_Icc hicc⟩, P.b_bInv hicc⟩)

private theorem ae_abs_le_eLpNorm_top {φ : ℝ → ℝ}
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT) :
    ∀ᵐ u : ℝ≥0 ∂P.μT, |φ (u : ℝ)| ≤ (eLpNorm (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (f := fun u : ℝ≥0 ↦ φ (u : ℝ)) (μ := P.μT)] with u hu
  rw [← eLpNorm_exponent_top hφ.aestronglyMeasurable] at hu
  simpa [eNorm_eq_nnNorm, Real.norm_eq_abs] using ENNReal.toReal_mono hφ.eLpNorm_lt_top.ne hu

private lemma memLp_mulTime_of_memLp_top {φ : ℝ → ℝ}
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT) (f : P.L2T) :
    MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ) * f u) 2 P.μT :=
  ((Lp.memLp f).norm.const_mul (eLpNorm (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT).toReal).mono'
    (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)) <| by
    filter_upwards [P.ae_abs_le_eLpNorm_top hφ] with u hu
    exact (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_right hu (abs_nonneg _))

/-- Bounded pointwise multiplication operator `f ↦ (u ↦ φ(u) * f(u))` on
`Lp ℝ 2 (timeMeasure P.bEndNNReal)`. Returns `0` outside `L^∞(timeMeasure P.bEndNNReal)`. -/
noncomputable def mulTimeLp (φ : ℝ → ℝ) :
    Lp ℝ 2 (timeMeasure P.bEndNNReal) →L[ℝ] Lp ℝ 2 (timeMeasure P.bEndNNReal) :=
  let := Classical.propDecidable (MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT)
  if h : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT then
    let T (f : P.L2T) := (P.memLp_mulTime_of_memLp_top h f).toLp (fun u : ℝ≥0 ↦ φ (u : ℝ) * f u)
    LinearMap.mkContinuous
      { toFun := T
        map_add' := fun f g ↦ Lp.ext <| by
          filter_upwards [(P.memLp_mulTime_of_memLp_top h (f + g)).coeFn_toLp,
            (P.memLp_mulTime_of_memLp_top h f).coeFn_toLp,
            (P.memLp_mulTime_of_memLp_top h g).coeFn_toLp,
            Lp.coeFn_add f g, Lp.coeFn_add (T f) (T g)] with u hfg hf hg h1 h2
          rw [hfg, h2, Pi.add_apply, hf, hg, h1, Pi.add_apply, mul_add]
        map_smul' := fun c f ↦ Lp.ext <| by
          filter_upwards [(P.memLp_mulTime_of_memLp_top h (c • f)).coeFn_toLp,
            (P.memLp_mulTime_of_memLp_top h f).coeFn_toLp,
            Lp.coeFn_smul c f, Lp.coeFn_smul c (T f)] with u hcf hf h1 h2
          rw [hcf, RingHom.id_apply, h2, Pi.smul_apply, smul_eq_mul, hf, h1, Pi.smul_apply,
            smul_eq_mul]; ring }
      (eLpNorm (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ P.μT).toReal
      (fun f ↦ Lp.norm_le_mul_norm_of_ae_le_mul <| by
        filter_upwards [(P.memLp_mulTime_of_memLp_top h f).coeFn_toLp,
          P.ae_abs_le_eLpNorm_top h] with u h1 h2
        change ‖(T f) u‖ ≤ _; rw [h1, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  else 0

theorem coeFn_mulTimeLp (φ : ℝ → ℝ)
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    ⇑(P.mulTimeLp φ f) =ᵐ[timeMeasure P.bEndNNReal] fun u : ℝ≥0 ↦ φ (u : ℝ) * f u := by
  simp only [mulTimeLp, hφ, ↓reduceDIte]; exact (P.memLp_mulTime_of_memLp_top hφ f).coeFn_toLp

theorem mulTimeLp_congr {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemLp (fun u : ℝ≥0 ↦ φ₁ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (hφ₂ : MemLp (fun u : ℝ≥0 ↦ φ₂ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (hae : (fun u : ℝ≥0 ↦ φ₁ (u : ℝ)) =ᵐ[timeMeasure P.bEndNNReal] fun u : ℝ≥0 ↦ φ₂ (u : ℝ)) :
    P.mulTimeLp φ₁ = P.mulTimeLp φ₂ := ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
  filter_upwards [P.coeFn_mulTimeLp φ₁ hφ₁ f, P.coeFn_mulTimeLp φ₂ hφ₂ f, hae] with u h1 h2 h3
  rw [h1, h2, h3]

theorem mulTimeLp_add {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemLp (fun u : ℝ≥0 ↦ φ₁ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (hφ₂ : MemLp (fun u : ℝ≥0 ↦ φ₂ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal)) :
    P.mulTimeLp (fun u ↦ φ₁ u + φ₂ u) = P.mulTimeLp φ₁ + P.mulTimeLp φ₂ :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [P.coeFn_mulTimeLp (fun u ↦ φ₁ u + φ₂ u) (hφ₁.add hφ₂) f,
      P.coeFn_mulTimeLp φ₁ hφ₁ f, P.coeFn_mulTimeLp φ₂ hφ₂ f,
      Lp.coeFn_add (P.mulTimeLp φ₁ f) (P.mulTimeLp φ₂ f)] with u hs h1 h2 ha
    rw [hs, add_apply, ha, Pi.add_apply, h1, h2, add_mul]

theorem mulTimeLp_smul (c : ℝ) {φ : ℝ → ℝ}
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal)) :
    P.mulTimeLp (fun u ↦ c * φ u) = c • P.mulTimeLp φ :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [P.coeFn_mulTimeLp (fun u ↦ c * φ u) (hφ.const_mul c) f,
      P.coeFn_mulTimeLp φ hφ f, Lp.coeFn_smul c (P.mulTimeLp φ f)] with u h1 h2 hsm
    rw [h1, smul_apply, hsm, Pi.smul_apply, smul_eq_mul, h2]; ring

theorem mulTimeLp_sub {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : MemLp (fun u : ℝ≥0 ↦ φ₁ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (hφ₂ : MemLp (fun u : ℝ≥0 ↦ φ₂ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal)) :
    P.mulTimeLp (fun u ↦ φ₁ u - φ₂ u) = P.mulTimeLp φ₁ - P.mulTimeLp φ₂ := by
  rw [show (fun u ↦ φ₁ u - φ₂ u) = fun u ↦ φ₁ u + (-1 : ℝ) * φ₂ u by ext; ring,
    P.mulTimeLp_add hφ₁ (hφ₂.const_mul (-1)), P.mulTimeLp_smul (-1) hφ₂, neg_one_smul,
    sub_eq_add_neg]

theorem mulTimeLp_const (c : ℝ) :
    P.mulTimeLp (fun _ ↦ c) = c • ContinuousLinearMap.id ℝ _ :=
  ContinuousLinearMap.ext fun f ↦ Lp.ext <| by
    filter_upwards [P.coeFn_mulTimeLp (fun _ ↦ c) (memLp_const c) f,
      Lp.coeFn_smul c f] with u h1 h2
    rw [h1, smul_apply, ContinuousLinearMap.id_apply, h2, Pi.smul_apply, smul_eq_mul]

private lemma memLp_top_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ s, MemLp (fun u : ℝ≥0 ↦ φ i (u : ℝ)) ∞ P.μT) :
    MemLp (fun u : ℝ≥0 ↦ ∑ i ∈ s, φ i (u : ℝ)) ∞ P.μT := by classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [show (fun u : ℝ≥0 ↦ ∑ i ∈ insert a s, φ i (u : ℝ)) =
      (fun u : ℝ≥0 ↦ φ a (u : ℝ)) + (fun u : ℝ≥0 ↦ ∑ i ∈ s, φ i (u : ℝ)) by
        ext u; simp [Finset.sum_insert ha]]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi))

theorem mulTimeLp_finset_sum {ι : Type*} (s : Finset ι) (φ : ι → ℝ → ℝ)
    (hφ : ∀ i ∈ s, MemLp (fun u : ℝ≥0 ↦ φ i (u : ℝ)) ∞ (timeMeasure P.bEndNNReal)) :
    P.mulTimeLp (fun u ↦ ∑ i ∈ s, φ i u) = ∑ i ∈ s, P.mulTimeLp (φ i) := by classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, P.mulTimeLp_const]; exact zero_smul ℝ _
  | insert a s ha ih =>
    have hs := fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi); simp only [Finset.sum_insert ha]
    rw [P.mulTimeLp_add (hφ a (Finset.mem_insert_self a s)) (P.memLp_top_finset_sum s φ hs),
      ih hs]

theorem norm_mulTimeLp_le {φ : ℝ → ℝ}
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    {M : ℝ} (hM : ∀ᵐ u : ℝ≥0 ∂timeMeasure P.bEndNNReal, |φ (u : ℝ)| ≤ M)
    (f : Lp ℝ 2 (timeMeasure P.bEndNNReal)) : ‖P.mulTimeLp φ f‖ ≤ M * ‖f‖ :=
  Lp.norm_le_mul_norm_of_ae_le_mul <| by
    filter_upwards [P.coeFn_mulTimeLp φ hφ f, hM] with u h1 h2
    rw [h1, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

theorem inner_mulTimeLp_left {φ : ℝ → ℝ}
    (hφ : MemLp (fun u : ℝ≥0 ↦ φ (u : ℝ)) ∞ (timeMeasure P.bEndNNReal))
    (f g : Lp ℝ 2 (timeMeasure P.bEndNNReal)) :
    ⟪P.mulTimeLp φ f, g⟫_ℝ = ⟪f, P.mulTimeLp φ g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [P.coeFn_mulTimeLp φ hφ f, P.coeFn_mulTimeLp φ hφ g] with u h1 h2
  rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]; ring

private theorem memLp_top_dk_comp_bInv (k : P.CameronMartinStar) :
    MemLp (fun u : ℝ≥0 ↦ k.dk (P.bInv (u : ℝ))) ∞ P.μT := by
  obtain ⟨M, _, hM⟩ := P.exists_bound_of_isPiecewiseContBVOn k.hdk
  refine memLp_top_of_bound ((Lp.aestronglyMeasurable (P.toTimeLp k.toCM)).congr
    ((P.ae_timeMeasure_comp_bInv k.dk_ae_eq_derivOp).trans
      (P.coeFn_toTimeLp k.toCM).symm).symm) M <| P.ae_timeMeasure_mem_Ioc.mono fun u hu ↦
    Real.norm_eq_abs _ ▸
      hM _ (P.bInv_mem_Icc ⟨u.coe_nonneg, P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr hu.2⟩)

/-- Almost-everywhere evaluation of `P.toTimeLp (P.hadamardProd w k)` at `u : ℝ≥0` equals
`w.derivOp (P.bInv u) * k.dk (P.bInv u)`. -/
theorem coeFn_toTimeLp_hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    ⇑(P.toTimeLp (P.hadamardProd w k)) =ᵐ[timeMeasure P.bEndNNReal]
      fun u : ℝ≥0 ↦ w.derivOp (P.bInv (u : ℝ)) * k.dk (P.bInv (u : ℝ)) :=
  (P.coeFn_toTimeLp (P.hadamardProd w k)).trans
    (P.ae_timeMeasure_comp_bInv (P.derivOp_hadamardProd_ae_eq w k))

/-- Time-space representation `toTimeLp (w ⊙ k) = mulTimeLp (Dk ∘ b⁻¹) (toTimeLp w)`. -/
theorem toTimeLp_hadamardProd (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    P.toTimeLp (P.hadamardProd w k) = P.mulTimeLp (fun u ↦ k.dk (P.bInv u)) (P.toTimeLp w) := by
  apply Lp.ext
  filter_upwards [P.coeFn_toTimeLp_hadamardProd w k, P.coeFn_mulTimeLp
    (fun u ↦ k.dk (P.bInv u)) (P.memLp_top_dk_comp_bInv k) (P.toTimeLp w),
    P.coeFn_toTimeLp w] with u h1 h2 h3
  rw [h1, h2, h3, mul_comm]

/-! ### 2. Maximal-norm calculus and orthogonal-increment martingale bound -/

private theorem coeFn_partialSups_abs (X : ℕ → L2W) (N : ℕ) :
    ⇑(pSup X N) =ᵐ[μW] fun ω ↦ partialSups (fun n ω ↦ |(X n) ω|) N ω := by
  induction N with
  | zero => simpa only [partialSups_zero] using Lp.coeFn_abs (X 0)
  | succ N ih =>
    dsimp only [pSup]; rw [show N + 1 = Order.succ N from rfl, partialSups_succ, partialSups_succ]
    simp only [Order.succ_eq_add_one]
    filter_upwards [Lp.coeFn_sup (pSup X N) |X (N + 1)|, ih, Lp.coeFn_abs (X (N + 1))]
      with ω h1 h2 h3; rw [h1, Pi.sup_apply, h2, h3, Pi.sup_apply]

private theorem norm_sq_partialSups_abs (X : ℕ → L2W) (N : ℕ) :
    ‖pSup X N‖ ^ 2 = ∫ ω, (partialSups (fun n ω ↦ |(X n) ω|) N ω) ^ 2 ∂μW := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_partialSups_abs X N] with ω hω
  rw [hω, RCLike.inner_apply, conj_trivial, sq]

private theorem partialSups_abs_norm_le {N : ℕ} (X : ℕ → L2W) (g : L2W)
    (hle : ∀ᵐ ω ∂μW, ∀ n ≤ N, |(X n) ω| ≤ |g ω|) : ‖pSup X N‖ ≤ ‖g‖ :=
  Lp.norm_le_norm_of_ae_le <| by
    filter_upwards [coeFn_partialSups_abs X N, hle] with ω hx hω
    have hn : 0 ≤ partialSups (fun n ↦ |(X n) ω|) N :=
      (abs_nonneg _).trans (le_partialSups_of_le (fun n ↦ |(X n) ω|) (Nat.zero_le N))
    rw [Real.norm_eq_abs, hx, Real.norm_eq_abs, Pi.partialSups_apply, abs_of_nonneg hn,
      partialSups_le_iff]; exact hω

private theorem norm_partialSups_abs_le_of_map {N M : ℕ} (X Y : ℕ → L2W)
    (hmap : ∀ n ≤ N, ∃ r ≤ M, X n = Y r) : ‖pSup X N‖ ≤ ‖pSup Y M‖ :=
  partialSups_abs_norm_le X (pSup Y M) <| by
    filter_upwards [coeFn_partialSups_abs Y M] with ω hy n hn
    obtain ⟨r, hr, heq⟩ := hmap n hn; rw [heq, hy, Pi.partialSups_apply]
    exact (le_partialSups_of_le (fun k ↦ |(Y k) ω|) hr).trans (le_abs_self _)

private theorem norm_partialSups_abs_le_of_eq_on {N : ℕ} (X Y : ℕ → L2W)
    (heq : ∀ n ≤ N, X n = Y n) : ‖pSup X N‖ ≤ ‖pSup Y N‖ :=
  norm_partialSups_abs_le_of_map X Y fun n hn ↦ ⟨n, hn, heq n hn⟩

private theorem norm_partialSups_abs_add_le (X Y : ℕ → L2W) (N : ℕ) :
    ‖pSup (fun n ↦ X n + Y n) N‖ ≤ ‖pSup X N‖ + ‖pSup Y N‖ :=
  (partialSups_abs_norm_le (fun n ↦ X n + Y n) (pSup X N + pSup Y N) <| by
    filter_upwards [coeFn_partialSups_abs X N, coeFn_partialSups_abs Y N,
      eventually_all_finset (Finset.range (N + 1)) |>.mpr fun n _ ↦ Lp.coeFn_add (X n) (Y n),
      Lp.coeFn_add (pSup X N) (pSup Y N)] with ω hx hy hadd hsum n hn
    rw [hadd n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), Pi.add_apply, hsum, Pi.add_apply,
      hx, hy, Pi.partialSups_apply, Pi.partialSups_apply]
    exact ((abs_add_le _ _).trans (add_le_add (le_partialSups_of_le (fun k ↦ |(X k) ω|) hn)
      (le_partialSups_of_le (fun k ↦ |(Y k) ω|) hn))).trans (le_abs_self _)).trans
        (norm_add_le _ _)

private theorem norm_partialSups_abs_sum_le {ι : Type*} (s : Finset ι)
    (X : ι → ℕ → L2W) (N : ℕ) :
    ‖pSup (fun n ↦ ∑ i ∈ s, X i n) N‖ ≤ ∑ i ∈ s, ‖pSup (X i) N‖ := by classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]; refine (partialSups_abs_norm_le _ 0 ?_).trans (by simp)
    filter_upwards [Lp.coeFn_zero ℝ 2 μW] with ω _ _ _; simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (norm_partialSups_abs_add_le (X a) (fun n ↦ ∑ i ∈ s, X i n) N).trans
      (add_le_add le_rfl ih)

private theorem norm_partialSups_abs_smul_le (c : ℝ) (X : ℕ → L2W) (N : ℕ) :
    ‖pSup (fun n ↦ c • X n) N‖ ≤ |c| * ‖pSup X N‖ := by
  have h := partialSups_abs_norm_le (fun n ↦ c • X n) (|c| • pSup X N) <| by
    filter_upwards [coeFn_partialSups_abs X N,
      eventually_all_finset (Finset.range (N + 1)) |>.mpr fun n _ ↦ Lp.coeFn_smul c (X n),
      Lp.coeFn_smul |c| (pSup X N)] with ω hx hsm hs n hn
    rw [hsm n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), Pi.smul_apply, smul_eq_mul, abs_mul,
      hs, Pi.smul_apply, smul_eq_mul, hx, Pi.partialSups_apply]
    exact (mul_le_mul_of_nonneg_left (le_partialSups_of_le (fun k ↦ |(X k) ω|) hn)
      (abs_nonneg c)).trans (le_abs_self _)
  simpa [norm_smul, Real.norm_eq_abs] using h

private theorem norm_partialSups_abs_smul_fun_le (α : ℕ → ℝ) (g : L2W) (N : ℕ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ n ≤ N, |α n| ≤ B) : ‖pSup (fun n ↦ α n • g) N‖ ≤ B * ‖g‖ := by
  have h := partialSups_abs_norm_le (fun n ↦ α n • g) (B • g) <| by
    filter_upwards [(eventually_all_finset (Finset.range (N + 1))).mpr fun n _ ↦
      Lp.coeFn_smul (α n) g, Lp.coeFn_smul B g] with ω h1 h2 n hn
    rw [h1 n (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)), h2, Pi.smul_apply, smul_eq_mul,
      Pi.smul_apply, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg hB0]
    exact mul_le_mul_of_nonneg_right (hB n hn) (abs_nonneg _)
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB0] using h

private theorem norm_partialSups_abs_sq_le_sum (X : ℕ → L2W) (N : ℕ) :
    ‖pSup X N‖ ^ 2 ≤ ∑ n ∈ Finset.range (N + 1), ‖X n‖ ^ 2 := by
  rw [norm_sq_partialSups_abs]
  have hint1 : Integrable (fun ω ↦ (partialSups (fun n ω ↦ |(X n) ω|) N ω) ^ 2) μW :=
    (Lp.memLp _).integrable_sq.congr <| by
      filter_upwards [coeFn_partialSups_abs X N] with ω h; rw [h]
  have hint2 (n : ℕ) : Integrable (fun ω ↦ |(X n) ω| ^ 2) μW := by
    simpa only [sq_abs] using (Lp.memLp (X n)).integrable_sq
  refine (integral_mono hint1
    (integrable_finsetSum (Finset.range (N + 1)) fun n _ ↦ hint2 n) fun ω ↦ ?_).trans_eq ?_
  · rw [Pi.partialSups_apply, partialSups_eq_sup'_range]
    obtain ⟨n₀, hn₀, heq⟩ := Finset.exists_mem_eq_sup' Finset.nonempty_range_add_one
      (fun n ↦ |(X n) ω|)
    rw [heq]; exact Finset.single_le_sum (f := fun n ↦ |(X n) ω| ^ 2) (fun _ _ ↦ sq_nonneg _) hn₀
  · rw [integral_finsetSum (Finset.range (N + 1)) fun n _ ↦ hint2 n]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [sq])

private theorem iIndepFun_wienerIntegralL2_of_pairwise (v : ℕ → P.L2T)
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) :
    iIndepFun (fun n (ω : C(ℝ≥0, ℝ)) ↦ (P.IW (v n)) ω) μW := by
  let hB := isPreBrownianReal_wienerCoord; let Z (n : ℕ) (ω : C(ℝ≥0, ℝ)) := (P.IW (v n)) ω
  rw [iIndepFun_iff_finset]; intro S
  have hG : HasGaussianLaw (fun ω (i : S) ↦ Z i.1 ω) μW := by
    have hm : AEMeasurable (fun ω (i : S) ↦ Z i.1 ω) μW :=
      aemeasurable_pi_iff.mpr fun i ↦ (Lp.stronglyMeasurable _).aemeasurable
    refine ⟨hm, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let α (i : S) := L (Pi.single i 1); let f := ∑ i : S, α i • v i.1
    have hL_eq (x : S → ℝ) : L x = ∑ i : S, α i * x i := by
      have hx : x = ∑ i : S, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    refine ⟨0, ‖f‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hm]
    have hae : L ∘ (fun ω (i : S) ↦ Z i.1 ω) =ᵐ[μW] P.IW f := by
      rw [show P.IW f = ∑ i : S, α i • P.IW (v i.1) by simp [f, map_sum, map_smul]]
      filter_upwards [Lp.coeFn_finsetSum (s := (Finset.univ : Finset S))
        (fun i ↦ α i • P.IW (v i.1)), (eventually_all_finset (Finset.univ : Finset S)).mpr
          fun i _ ↦ Lp.coeFn_smul (α i) (P.IW (v i.1))] with ω hsum hterms
      simp only [Function.comp_apply, hL_eq]; rw [hsum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hterms i hi, Pi.smul_apply, smul_eq_mul]
    rw [Measure.map_congr hae, (hB.hasLaw_wienerIntegralL2 P.bEndNNReal f).map_eq]
  refine hG.iIndepFun_of_covariance_eq_zero fun i j hij ↦ ?_
  rw [hB.covariance_wienerIntegralL2, hv (Subtype.coe_ne_coe.mpr hij)]

private theorem norm_partialSups_abs_orthogonal_sum_le (v : ℕ → P.L2T)
    (hv : Pairwise fun i j ↦ ⟪v i, v j⟫_ℝ = 0) (N : ℕ) :
    ‖pSup (fun n ↦ P.IW (∑ j ∈ Finset.range n, v j)) N‖ ≤ 2 * ‖∑ j ∈ Finset.range N, v j‖ := by
  let hB := isPreBrownianReal_wienerCoord; let Z (j : ℕ) (ω : C(ℝ≥0, ℝ)) := (P.IW (v j)) ω
  have hZ_meas : ∀ k, StronglyMeasurable (Z k) := fun _ ↦ Lp.stronglyMeasurable _
  have hZ_indep := P.iIndepFun_wienerIntegralL2_of_pairwise v hv
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun n ↦ match n with | 0 => ⊥ | k + 1 => Filtration.natural Z hZ_meas k
      mono' := by rintro (_ | i) (_ | j) hij <;>
        [exact bot_le; exact bot_le; omega; exact (Filtration.natural Z hZ_meas).mono (by omega)]
      le' := by rintro (_ | k) <;> [exact bot_le; exact (Filtration.natural Z hZ_meas).le k] }
  let M (n : ℕ) (ω : C(ℝ≥0, ℝ)) := ∑ j ∈ Finset.range n, Z j ω
  have hM_adp : StronglyAdapted ℱ M := by
    rintro (_ | k); · simpa [M] using stronglyMeasurable_const
    · exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ ((comap_measurable _).mono
        (le_iSup₂ (f := fun m (_ : m ≤ k) ↦ MeasurableSpace.comap (Z m) Real.measurableSpace) j
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) le_rfl).stronglyMeasurable
  have hM_mart : Martingale M ℱ μW := by
    refine martingale_of_condExp_sub_eq_zero_nat hM_adp (fun n ↦ integrable_finsetSum _ fun j _ ↦
      (Lp.memLp (P.IW (v j))).integrable one_le_two) fun n ↦ ?_
    rw [show M (n + 1) - M n = Z n by ext ω; simp [M, Finset.sum_range_succ]]
    cases n with
    | zero =>
      change μW[Z 0 | ⊥] =ᵐ[μW] 0; rw [condExp_bot]
      exact Eventually.of_forall fun _ ↦ hB.integral_wienerIntegralL2_eq_zero P.bEndNNReal (v 0)
    | succ k =>
      change μW[Z (k + 1) | Filtration.natural Z hZ_meas k] =ᵐ[μW] 0
      filter_upwards [hZ_indep.condExp_natural_ae_eq_of_lt hZ_meas (Nat.lt_succ_self k)] with _ hω
      rw [hω, hB.integral_wienerIntegralL2_eq_zero P.bEndNNReal (v (k + 1))]; rfl
  have hM_ae (n : ℕ) : M n =ᵐ[μW] ⇑(P.IW (∑ j ∈ Finset.range n, v j)) := by
    rw [map_sum]; filter_upwards [Lp.coeFn_finsetSum (s := Finset.range n)
      (fun j ↦ P.IW (v j))] with ω hω; rw [hω, Finset.sum_apply]
  have hdoob := hM_mart.integral_sq_partialSups_norm_le N
    ((Lp.memLp (P.IW (∑ j ∈ Finset.range N, v j))).ae_eq (hM_ae N).symm)
  have hlhs_eq : ‖pSup (fun n ↦ P.IW (∑ j ∈ Finset.range n, v j)) N‖ ^ 2 =
      ∫ ω, (partialSups (fun k ω ↦ ‖M k ω‖) N ω) ^ 2 ∂μW := by
    rw [norm_sq_partialSups_abs]; refine integral_congr_ae ?_
    filter_upwards [(eventually_all_finset (Finset.range (N + 1))).mpr fun n _ ↦ hM_ae n]
      with ω hω
    simp only [Pi.partialSups_apply, partialSups_eq_sup'_range]
    exact congrArg (· ^ 2) (Finset.sup'_congr Finset.nonempty_range_add_one rfl fun n hn ↦ by
      rw [hω n hn, Real.norm_eq_abs])
  have hrhs_eq : ∫ ω, ‖M N ω‖ ^ 2 ∂μW = ‖∑ j ∈ Finset.range N, v j‖ ^ 2 := by
    rw [← hB.norm_wienerIntegralL2 P.bEndNNReal, ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hM_ae N] with ω hω
    rw [← hω, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial, sq]
  exact le_of_sq_le_sq (by
    rw [hlhs_eq, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← hrhs_eq]; exact hdoob)
    (mul_nonneg (by norm_num) (norm_nonneg _))

private theorem norm_partialSups_abs_const_le (c : ℝ) (f : P.L2T) (N : ℕ) :
    ‖pSup (fun n ↦ P.IW (P.mulTimeLp (fun _ ↦ c) (P.haarProj n f))) N‖ ≤ 2 * |c| * ‖f‖ := by
  simp_rw [P.mulTimeLp_const, smul_apply, ContinuousLinearMap.id_apply, map_smul]
  have hdoob := P.norm_partialSups_abs_orthogonal_sum_le
    (fun j ↦ ⟪f, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j) (P.pairwise_inner_haarTimeLp_smul _) N
  simp_rw [← P.haarProj_def] at hdoob
  exact (norm_partialSups_abs_smul_le c _ N).trans ((mul_le_mul_of_nonneg_left
    (hdoob.trans (mul_le_mul_of_nonneg_left (P.norm_haarProj_le N f) (by norm_num)))
    (abs_nonneg c)).trans_eq (by ring))

/-! ### 3. Universal `L²` maximal inequality for step-function multipliers -/

private lemma integrable_abs_lp (f : P.L2T) : Integrable (fun u : ℝ≥0 ↦ |f u|) P.μT := by
  simpa only [Real.norm_eq_abs] using ((Lp.memLp f).integrable one_le_two).norm

private lemma inv_sqrt2_pow_sq (d : ℕ) : ((Real.sqrt 2)⁻¹ ^ d) ^ 2 = (1 / 2 : ℝ) ^ d := by
  rw [← pow_mul, mul_comm d 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num), one_div]

private lemma sum_half_pow_le (n : ℕ) : ∑ d ∈ Finset.range n, (1 / 2 : ℝ) ^ d ≤ 2 := by
  have hgeo (m : ℕ) : ∑ d ∈ Finset.range m, (1 / 2 : ℝ) ^ d = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hgeo]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]

private noncomputable def stepFn (s : ℝ≥0) : ℝ → ℝ :=
  (Ioc (s : ℝ) (P.b P.T)).indicator (fun _ ↦ (1 : ℝ))

private theorem memLp_top_stepFn (s : ℝ≥0) : MemLp (fun u : ℝ≥0 ↦ P.stepFn s (u : ℝ)) ∞ P.μT :=
  memLp_top_of_bound ((measurable_const.indicator measurableSet_Ioc).comp
    NNReal.continuous_coe.measurable).aestronglyMeasurable 1 <| Eventually.of_forall fun u ↦ by
    by_cases hu : (u : ℝ) ∈ Ioc (s : ℝ) (P.b P.T) <;> simp [stepFn, hu]

private theorem abs_stepFn_le_one (s : ℝ≥0) (u : ℝ) : |P.stepFn s u| ≤ 1 := by
  by_cases hu : u ∈ Ioc (s : ℝ) (P.b P.T) <;> simp [stepFn, hu]

private noncomputable def haarLeftGrid (j : ℕ) : ℝ≥0 :=
  P.dyadicGrid (Nat.log 2 j) (j - 2 ^ Nat.log 2 j)

private noncomputable def haarRightGrid (j : ℕ) : ℝ≥0 :=
  P.dyadicGrid (Nat.log 2 j) (j - 2 ^ Nat.log 2 j + 1)

private theorem haarRightGrid_le_bEndNNReal {j : ℕ} (hj : j ≠ 0) :
    P.haarRightGrid j ≤ P.bEndNNReal := by
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j
  have hge := Nat.pow_log_le_self 2 hj; rw [pow_succ] at hlt
  rw [haarRightGrid, ← P.dyadicGrid_two_pow (Nat.log 2 j)]; exact P.dyadicGrid_mono _ (by omega)

private def isStraddle (s : ℝ≥0) (j : ℕ) : Prop :=
  1 ≤ j ∧ P.haarLeftGrid j < s ∧ s < P.haarRightGrid j

private def hasStraddleAt (s : ℝ≥0) (m : ℕ) : Prop :=
  ∃ k < 2 ^ m, P.dyadicGrid m k < s ∧ s < P.dyadicGrid m (k + 1)

private noncomputable def straddleIdx (s : ℝ≥0) (m : ℕ) : ℕ :=
  let := Classical.propDecidable (P.hasStraddleAt s m)
  if h : P.hasStraddleAt s m then 2 ^ m + h.choose else 0

private theorem log_straddleIdx {s : ℝ≥0} {m : ℕ} (h : P.hasStraddleAt s m) :
    Nat.log 2 (P.straddleIdx s m) = m := by classical
  simp only [straddleIdx, h, ↓reduceDIte]
  have := h.choose_spec.1; have := Nat.one_le_two_pow (n := m)
  exact (Nat.log_eq_iff (Or.inr ⟨by norm_num, by omega⟩)).mpr ⟨by omega, by rw [pow_succ]; omega⟩

private theorem straddleIdx_isStraddle {s : ℝ≥0} {m : ℕ} (h : P.hasStraddleAt s m) :
    P.isStraddle s (P.straddleIdx s m) := by classical
  have hspec := h.choose_spec.2; have hlog := P.log_straddleIdx h
  have hval : P.straddleIdx s m = 2 ^ m + h.choose := by simp [straddleIdx, h]
  refine ⟨by have := Nat.one_le_two_pow (n := m); omega, ?_, ?_⟩
  · rw [haarLeftGrid, hlog, hval, Nat.add_sub_cancel_left]; exact hspec.1
  · rw [haarRightGrid, hlog, hval, Nat.add_sub_cancel_left]; exact hspec.2

private theorem isStraddle_eq_straddleIdx {s : ℝ≥0} {j : ℕ} (hj : P.isStraddle s j) :
    P.hasStraddleAt s (Nat.log 2 j) ∧ j = P.straddleIdx s (Nat.log 2 j) := by classical
  have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) j
  have hge := Nat.pow_log_le_self 2 (Nat.pos_iff_ne_zero.mp hj.1)
  have hhas : P.hasStraddleAt s (Nat.log 2 j) :=
    ⟨j - 2 ^ Nat.log 2 j, by rw [pow_succ] at hlt; omega, hj.2.1, hj.2.2⟩
  refine ⟨hhas, ?_⟩; have hspec := hhas.choose_spec
  have heq : j - 2 ^ Nat.log 2 j = hhas.choose := by
    by_contra hne; rcases lt_or_gt_of_ne hne with h1 | h1
    · exact ((P.dyadicGrid_mono _ (Nat.add_one_le_iff.mpr h1)).trans_lt hspec.2.1).not_ge
        hj.2.2.le
    · exact ((P.dyadicGrid_mono _ (Nat.add_one_le_iff.mpr h1)).trans_lt hj.2.1).not_ge
        hspec.2.2.le
  simp [straddleIdx, hhas, ← heq, Nat.add_sub_cancel' hge]

private theorem hasStraddleAt_mono_down {s : ℝ≥0} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : P.hasStraddleAt s m₂) : P.hasStraddleAt s m₁ := by
  obtain ⟨k₂, hk₂, hl, hr⟩ := h; set d := m₂ - m₁; have hm₂ : m₂ = m₁ + d := by omega
  have hshift (r : ℕ) : P.dyadicGrid m₁ r = P.dyadicGrid m₂ (r * 2 ^ d) := by
    ext; simp only [coe_dyadicGrid, hm₂, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    have h2d : (2 : ℝ) ^ d ≠ 0 := by positivity
    field_simp
  refine ⟨k₂ / 2 ^ d, Nat.div_lt_of_lt_mul (by rwa [hm₂, pow_add, mul_comm (2 ^ m₁)] at hk₂),
    ?_, ?_⟩
  · rw [hshift]; exact (P.dyadicGrid_mono m₂ (Nat.div_mul_le_self k₂ _)).trans_lt hl
  · rw [hshift]; exact hr.trans_le (P.dyadicGrid_mono m₂
      (by rw [add_one_mul]; exact Nat.lt_div_mul_add (pow_pos (by norm_num) d)))

private theorem straddleIdx_strictMono {s : ℝ≥0} {m₁ m₂ : ℕ} (hm : m₁ < m₂)
    (h₁ : P.hasStraddleAt s m₁) (h₂ : P.hasStraddleAt s m₂) :
    P.straddleIdx s m₁ < P.straddleIdx s m₂ := by classical
  simp only [straddleIdx, h₁, h₂, ↓reduceDIte]; have := h₁.choose_spec.1
  have hpow : 2 ^ (m₁ + 1) ≤ 2 ^ m₂ := Nat.pow_le_pow_right (by norm_num) hm
  rw [pow_succ] at hpow; omega

private noncomputable def straddleBasis (s : ℝ≥0) (m : ℕ) : P.L2T :=
  let := Classical.propDecidable (P.hasStraddleAt s m)
  if P.hasStraddleAt s m then P.haarTimeLp (P.straddleIdx s m) else 0

private theorem straddleBasis_eq_haarTimeLp {s : ℝ≥0} {m : ℕ} (h : P.hasStraddleAt s m) :
    P.straddleBasis s m = P.haarTimeLp (P.straddleIdx s m) := by classical
  simp only [straddleBasis, h, ↓reduceIte]

private noncomputable def straddleClipped (s : ℝ≥0) (m : ℕ) : P.L2T :=
  P.mulTimeLp (P.stepFn s) (P.straddleBasis s m)

private theorem pairwise_inner_straddleBasis (s : ℝ≥0) :
    Pairwise fun m₁ m₂ ↦ ⟪P.straddleBasis s m₁, P.straddleBasis s m₂⟫_ℝ = 0 := by classical
  intro m₁ m₂ hm; simp only [straddleBasis]; split_ifs with h₁ h₂
  · rw [orthonormal_iff_ite.mp P.orthonormal_haarTimeLp]
    exact ite_eq_right_iff.mpr fun heq ↦
      False.elim (hm (by rw [← P.log_straddleIdx h₁, ← P.log_straddleIdx h₂, heq]))
  all_goals simp

private theorem norm_straddleBasis_le (s : ℝ≥0) (m : ℕ) : ‖P.straddleBasis s m‖ ≤ 1 := by
  classical
  simp only [straddleBasis]; split_ifs <;> simp [P.orthonormal_haarTimeLp.1]

private lemma sqrt_two_pow (m : ℕ) : Real.sqrt ((2 : ℝ) ^ m) = (Real.sqrt 2) ^ m := by
  induction m with
  | zero => simp | succ n ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

private theorem ae_abs_haarTimeLp_le_indicator {j : ℕ} (hj : j ≠ 0) :
    ∀ᵐ u : ℝ≥0 ∂P.μT, |(P.haarTimeLp j) u| ≤
      (Ioc (P.haarLeftGrid j) (P.haarRightGrid j)).indicator
        (fun _ ↦ Real.sqrt ((2 : ℝ) ^ Nat.log 2 j / P.b P.T)) u := by
  set m := Nat.log 2 j; set k := j - 2 ^ m; set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  let I (a b : ℕ) := indicatorConstLp (μ := P.μT) 2 (s := Ioc (P.dyadicGrid (m + 1) a)
    (P.dyadicGrid (m + 1) b)) measurableSet_Ioc (measure_ne_top _ _) c
  have hL : P.haarLeftGrid j = P.dyadicGrid (m + 1) (2 * k) :=
    (P.dyadicGrid_succ_two_mul _ _).symm
  have hR : P.haarRightGrid j = P.dyadicGrid (m + 1) (2 * k + 2) := by
    rw [haarRightGrid, show 2 * k + 2 = 2 * (k + 1) by ring, P.dyadicGrid_succ_two_mul]
  rw [P.haarTimeLp_ne_zero_eq hj]
  filter_upwards [Lp.coeFn_sub (I (2 * k) (2 * k + 1)) (I (2 * k + 1) (2 * k + 2)),
    indicatorConstLp_coeFn (μ := P.μT) (p := 2) (hs := measurableSet_Ioc)
      (hμs := measure_ne_top _ _) (c := c), indicatorConstLp_coeFn (μ := P.μT) (p := 2)
      (hs := measurableSet_Ioc) (hμs := measure_ne_top _ _) (c := c)] with u h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, hL, hR]
  by_cases h1m : u ∈ Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 1))
  · have h1n : u ∉ Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2)) :=
      fun h ↦ not_lt.mpr h1m.2 h.1
    have hm : u ∈ Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 2)) :=
      ⟨h1m.1, h1m.2.trans (P.dyadicGrid_mono _ (Nat.le_succ _))⟩
    rw [indicator_of_mem h1m, indicator_of_notMem h1n, sub_zero, indicator_of_mem hm,
      abs_of_nonneg hc0]
  · by_cases h2m : u ∈ Ioc (P.dyadicGrid (m + 1) (2 * k + 1)) (P.dyadicGrid (m + 1) (2 * k + 2))
    · have hm : u ∈ Ioc (P.dyadicGrid (m + 1) (2 * k)) (P.dyadicGrid (m + 1) (2 * k + 2)) :=
        ⟨(P.dyadicGrid_mono _ (Nat.le_succ _)).trans_lt h2m.1, h2m.2⟩
      rw [indicator_of_notMem h1m, indicator_of_mem h2m, zero_sub, abs_neg, indicator_of_mem hm,
        abs_of_nonneg hc0]
    · rw [indicator_of_notMem h1m, indicator_of_notMem h2m, sub_zero, abs_zero]
      exact indicator_nonneg (fun _ _ ↦ hc0) u

private theorem ae_haarTimeLp_eq_zero_of_notMem_Ioc {j : ℕ} (hj : j ≠ 0) : ∀ᵐ u : ℝ≥0 ∂P.μT,
    u ∉ Ioc (P.haarLeftGrid j) (P.haarRightGrid j) → (P.haarTimeLp j) u = 0 := by
  filter_upwards [P.ae_abs_haarTimeLp_le_indicator hj] with u hu hnot
  rw [indicator_of_notMem hnot] at hu; exact abs_nonpos_iff.mp hu

private theorem mulTimeLp_stepFn_haarTimeLp_of_le_left {s : ℝ≥0} {j : ℕ} (hj : j ≠ 0)
    (hs : s ≤ P.haarLeftGrid j) : P.mulTimeLp (P.stepFn s) (P.haarTimeLp j) = P.haarTimeLp j :=
  Lp.ext <| by
  filter_upwards [P.coeFn_mulTimeLp (P.stepFn s) (P.memLp_top_stepFn s) (P.haarTimeLp j),
    P.ae_haarTimeLp_eq_zero_of_notMem_Ioc hj] with u hu hzero
  rw [hu]; by_cases hm : u ∈ Ioc (P.haarLeftGrid j) (P.haarRightGrid j)
  · rw [stepFn, indicator_of_mem (s := Ioc (s : ℝ) (P.b P.T)) ⟨NNReal.coe_lt_coe.mpr
      (hs.trans_lt hm.1), P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr
        (hm.2.trans (P.haarRightGrid_le_bEndNNReal hj))⟩, one_mul]
  · rw [hzero hm, mul_zero]

private theorem mulTimeLp_stepFn_haarTimeLp_of_right_le {s : ℝ≥0} {j : ℕ} (hj : j ≠ 0)
    (hs : P.haarRightGrid j ≤ s) : P.mulTimeLp (P.stepFn s) (P.haarTimeLp j) = 0 := Lp.ext <| by
  filter_upwards [P.coeFn_mulTimeLp (P.stepFn s) (P.memLp_top_stepFn s) (P.haarTimeLp j),
    P.ae_haarTimeLp_eq_zero_of_notMem_Ioc hj, Lp.coeFn_zero ℝ 2 P.μT] with u hu hzero hz
  rw [hu, hz, Pi.zero_apply]; by_cases hm : u ∈ Ioc (P.haarLeftGrid j) (P.haarRightGrid j)
  · rw [stepFn, indicator_of_notMem (s := Ioc (s : ℝ) (P.b P.T))
      (fun h ↦ not_le.mpr (NNReal.coe_lt_coe.mp h.1) (hm.2.trans hs)), zero_mul]
  · rw [hzero hm, mul_zero]

private theorem ae_abs_haarTimeLp_zero_le :
    ∀ᵐ u : ℝ≥0 ∂P.μT, |(P.haarTimeLp 0) u| ≤ (Real.sqrt (P.b P.T))⁻¹ := by
  rw [P.haarTimeLp_zero_eq]
  filter_upwards [indicatorConstLp_coeFn (μ := P.μT) (p := 2) (hs := measurableSet_Ioc)
    (hμs := measure_ne_top _ _) (c := (Real.sqrt (P.b P.T))⁻¹)] with u hu
  rw [hu]; by_cases h : u ∈ Ioc (0 : ℝ≥0) P.bEndNNReal <;>
    simp [h, abs_of_nonneg, Real.sqrt_nonneg]

private theorem ae_abs_haarTimeLp_le {j : ℕ} (hj : j ≠ 0) :
    ∀ᵐ u : ℝ≥0 ∂P.μT, |(P.haarTimeLp j) u| ≤ Real.sqrt ((2 : ℝ) ^ Nat.log 2 j / P.b P.T) := by
  filter_upwards [P.ae_abs_haarTimeLp_le_indicator hj] with u hu
  refine hu.trans ?_; by_cases hm : u ∈ Ioc (P.haarLeftGrid j) (P.haarRightGrid j)
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm]; exact Real.sqrt_nonneg _

private theorem integral_abs_haarTimeLp_le {j : ℕ} (hj : j ≠ 0) :
    ∫ u : ℝ≥0, |(P.haarTimeLp j) u| ∂P.μT ≤
      Real.sqrt (P.b P.T) * (Real.sqrt 2)⁻¹ ^ Nat.log 2 j := by
  set m := Nat.log 2 j; set c := Real.sqrt ((2 : ℝ) ^ m / P.b P.T)
  have hle := integral_mono_ae (P.integrable_abs_lp (P.haarTimeLp j))
    ((integrable_const c).indicator measurableSet_Ioc) (P.ae_abs_haarTimeLp_le_indicator hj)
  have hdiff : (P.haarRightGrid j : ℝ) - (P.haarLeftGrid j : ℝ) = P.b P.T / (2 : ℝ) ^ m := by
    rw [haarLeftGrid, haarRightGrid, coe_dyadicGrid, coe_dyadicGrid, Nat.cast_add, Nat.cast_one]
    ring
  rw [integral_indicator_const c measurableSet_Ioc, smul_eq_mul, measureReal_def, timeMeasure_Ioc,
    min_eq_left (P.haarRightGrid_le_bEndNNReal hj), hdiff,
    ENNReal.toReal_ofReal (div_nonneg P.b_end_pos.le (by positivity))] at hle
  refine hle.trans_eq ?_; have hs2 : (Real.sqrt 2) ^ m ≠ 0 := by positivity
  have hsR : Real.sqrt (P.b P.T) ≠ 0 := (Real.sqrt_pos.mpr P.b_end_pos).ne'
  dsimp only [c]; rw [Real.sqrt_div (by positivity), sqrt_two_pow, inv_pow,
    show (2 : ℝ) ^ m = ((Real.sqrt 2) ^ m) ^ 2 by
      rw [← pow_mul, mul_comm m 2, pow_mul, Real.sq_sqrt (by norm_num)]]
  nth_rw 1 [(Real.sq_sqrt P.b_end_pos.le).symm]; field_simp

private theorem abs_inner_le_const_mul_integral_abs (u v : P.L2T) {C : ℝ}
    (hC : ∀ᵐ x : ℝ≥0 ∂P.μT, |u x| ≤ C) : |⟪u, v⟫_ℝ| ≤ C * ∫ x : ℝ≥0, |v x| ∂P.μT := by
  rw [L2.inner_def]; have hv := P.integrable_abs_lp v
  have hpt : ∀ᵐ x : ℝ≥0 ∂P.μT, ‖⟪u x, v x⟫_ℝ‖ ≤ C * |v x| := hC.mono fun x hx ↦ by
    simpa [Real.norm_eq_abs, abs_mul, mul_comm] using
      mul_le_mul_of_nonneg_right hx (abs_nonneg (v x))
  have huv : Integrable (fun x : ℝ≥0 ↦ ‖⟪u x, v x⟫_ℝ‖) P.μT :=
    (hv.const_mul C).mono' (((Lp.aestronglyMeasurable u).mul (Lp.aestronglyMeasurable v)).congr
      (Eventually.of_forall fun x ↦ by simp [RCLike.inner_apply, mul_comm])).norm
      (by simpa [Real.norm_eq_abs] using hpt)
  simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs.trans
    ((integral_mono_ae huv (hv.const_mul C) hpt).trans_eq (integral_const_mul C _))

private theorem ae_abs_straddleClipped_le (s : ℝ≥0) (m : ℕ) :
    ∀ᵐ u : ℝ≥0 ∂P.μT, |(P.straddleClipped s m) u| ≤ |(P.straddleBasis s m) u| :=
  (P.coeFn_mulTimeLp (P.stepFn s) (P.memLp_top_stepFn s) (P.straddleBasis s m)).mono fun u hu ↦
    by rw [straddleClipped, hu, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _)
        (P.abs_stepFn_le_one s (u : ℝ))

private theorem inner_straddleClipped_nonStraddle {s : ℝ≥0} (m : ℕ) {i : ℕ}
    (hi1 : 1 ≤ i) (hi_not : ¬ P.isStraddle s i) :
    ⟪P.straddleClipped s m, P.haarTimeLp i⟫_ℝ = 0 := by classical
  rw [straddleClipped, P.inner_mulTimeLp_left (P.memLp_top_stepFn s)]
  rcases show s ≤ P.haarLeftGrid i ∨ P.haarRightGrid i ≤ s by
      by_contra hc; push Not at hc; exact hi_not ⟨hi1, hc.1, hc.2⟩ with hL | hR
  · rw [P.mulTimeLp_stepFn_haarTimeLp_of_le_left (by omega) hL]; simp only [straddleBasis]
    split_ifs with hm
    · rw [orthonormal_iff_ite.mp P.orthonormal_haarTimeLp]
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (hi_not (h ▸ P.straddleIdx_isStraddle hm))
    · exact inner_zero_left _
  · rw [P.mulTimeLp_stepFn_haarTimeLp_of_right_le (by omega) hR, inner_zero_right]

private theorem abs_inner_straddleClipped_zero (s : ℝ≥0) (m : ℕ) :
    |⟪P.straddleClipped s m, P.haarTimeLp 0⟫_ℝ| ≤ (Real.sqrt 2)⁻¹ ^ m := by classical
  by_cases hm : P.hasStraddleAt s m
  · have hm_ne := Nat.pos_iff_ne_zero.mp (P.straddleIdx_isStraddle hm).1
    have hint_le : ∫ u : ℝ≥0, |(P.straddleClipped s m) u| ∂P.μT ≤
        Real.sqrt (P.b P.T) * (Real.sqrt 2)⁻¹ ^ m := by
      refine (integral_mono_ae (P.integrable_abs_lp _) (P.integrable_abs_lp _)
        (P.ae_abs_straddleClipped_le s m)).trans ?_
      rw [P.straddleBasis_eq_haarTimeLp hm]
      have hi := P.integral_abs_haarTimeLp_le hm_ne; rwa [P.log_straddleIdx hm] at hi
    rw [real_inner_comm]
    refine (P.abs_inner_le_const_mul_integral_abs _ _ P.ae_abs_haarTimeLp_zero_le).trans
      ((mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (Real.sqrt_nonneg _))).trans_eq ?_)
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr P.b_end_pos), one_mul]
  · simp [straddleClipped, straddleBasis, hm]

private theorem abs_inner_straddleClipped_straddleBasis_of_le (s : ℝ≥0) {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) :
    |⟪P.straddleClipped s m₁, P.straddleBasis s m₂⟫_ℝ| ≤ (Real.sqrt 2)⁻¹ ^ (m₂ - m₁) := by
  classical
  by_cases h1 : P.hasStraddleAt s m₁
  · by_cases h2 : P.hasStraddleAt s m₂
    · have h1_ne := Nat.pos_iff_ne_zero.mp (P.straddleIdx_isStraddle h1).1
      have h2_ne := Nat.pos_iff_ne_zero.mp (P.straddleIdx_isStraddle h2).1
      have hinf : ∀ᵐ u : ℝ≥0 ∂P.μT, |(P.straddleClipped s m₁) u| ≤
          Real.sqrt ((2 : ℝ) ^ m₁ / P.b P.T) := by
        filter_upwards [P.ae_abs_straddleClipped_le s m₁, P.ae_abs_haarTimeLp_le h1_ne]
          with u hc ha
        rw [P.straddleBasis_eq_haarTimeLp h1] at hc; rw [P.log_straddleIdx h1] at ha
        exact hc.trans ha
      have hint : ∫ u : ℝ≥0, |(P.straddleBasis s m₂) u| ∂P.μT ≤
          Real.sqrt (P.b P.T) * (Real.sqrt 2)⁻¹ ^ m₂ := by
        rw [P.straddleBasis_eq_haarTimeLp h2]
        have hi := P.integral_abs_haarTimeLp_le h2_ne; rwa [P.log_straddleIdx h2] at hi
      have hsR : Real.sqrt (P.b P.T) ≠ 0 := (Real.sqrt_pos.mpr P.b_end_pos).ne'
      have hs2 : (Real.sqrt 2) ^ m₁ ≠ 0 := by positivity
      refine (P.abs_inner_le_const_mul_integral_abs _ _ hinf).trans
        ((mul_le_mul_of_nonneg_left hint (Real.sqrt_nonneg _)).trans_eq ?_)
      rw [Real.sqrt_div (by positivity), sqrt_two_pow, (Nat.add_sub_cancel' hm).symm,
        pow_add, inv_pow, inv_pow, inv_pow]; field_simp; rw [Nat.add_sub_cancel_left]
    · simp [straddleBasis, h2]
  · simp [straddleClipped, straddleBasis, h1]

private theorem abs_inner_straddleClipped_straddleBasis (s : ℝ≥0) (m₁ m₂ : ℕ) :
    |⟪P.straddleClipped s m₁, P.straddleBasis s m₂⟫_ℝ| ≤
      (Real.sqrt 2)⁻¹ ^ (if m₁ ≤ m₂ then m₂ - m₁ else m₁ - m₂) := by
  by_cases hm : m₁ ≤ m₂
  · simp only [hm, ↓reduceIte]; exact P.abs_inner_straddleClipped_straddleBasis_of_le s hm
  · simp only [hm, ↓reduceIte]
    rw [straddleClipped, P.inner_mulTimeLp_left (P.memLp_top_stepFn s), real_inner_comm]
    exact P.abs_inner_straddleClipped_straddleBasis_of_le s (Nat.le_of_not_ge hm)

private theorem sum_filter_isStraddle {β : Type*} [AddCommMonoid β] (s : ℝ≥0)
    [DecidablePred (P.isStraddle s)] {n L : ℕ}
    [DecidablePred fun m ↦ P.hasStraddleAt s m ∧ P.straddleIdx s m < n]
    (hn : n ≤ 2 ^ L) (F : ℕ → β) :
    ∑ j ∈ (Finset.range n).filter (P.isStraddle s), F j =
      ∑ m ∈ (Finset.range L).filter (fun m ↦ P.hasStraddleAt s m ∧ P.straddleIdx s m < n),
        F (P.straddleIdx s m) :=
  Finset.sum_bij (fun j _ ↦ Nat.log 2 j)
    (fun j hj ↦ by
      obtain ⟨hr, hs⟩ := Finset.mem_filter.mp hj
      obtain ⟨hh, he⟩ := P.isStraddle_eq_straddleIdx hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Nat.log_lt_iff_lt_pow (by norm_num)
        (Nat.pos_iff_ne_zero.mp hs.1)).mpr ((Finset.mem_range.mp hr).trans_le hn)),
        hh, he ▸ Finset.mem_range.mp hr⟩)
    (fun j₁ hj₁ j₂ hj₂ hlog ↦ by rw [(P.isStraddle_eq_straddleIdx
      (Finset.mem_filter.mp hj₁).2).2, (P.isStraddle_eq_straddleIdx
      (Finset.mem_filter.mp hj₂).2).2, hlog])
    (fun m hm ↦ by obtain ⟨_, hh, hl⟩ := Finset.mem_filter.mp hm; exact ⟨P.straddleIdx s m,
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hl, P.straddleIdx_isStraddle hh⟩,
      P.log_straddleIdx hh⟩)
    (fun j hj ↦ congrArg F (P.isStraddle_eq_straddleIdx (Finset.mem_filter.mp hj).2).2)

private theorem norm_sq_sub_haarProj_two_pow_straddleClipped {s : ℝ≥0} {m K : ℕ} (hmK : m < K) :
    ‖P.straddleClipped s m - P.haarProj (2 ^ K) (P.straddleClipped s m)‖ ^ 2 ≤
      2 * (1 / 2 : ℝ) ^ (K - m) := by classical
  let u := P.straddleClipped s m
  have ht := P.tendsto_haarTimeProj u; simp_rw [← P.haarProj_def] at ht
  refine le_of_tendsto (((continuous_norm.pow 2).tendsto _).comp (ht.sub tendsto_const_nhds))
    (eventually_atTop.mpr ⟨2 ^ K, fun M hM ↦ ?_⟩)
  dsimp only [Function.comp_apply, Pi.pow_apply]
  change ‖P.haarProj M u - P.haarProj (2 ^ K) u‖ ^ 2 ≤ _
  have hdiff : P.haarProj M u - P.haarProj (2 ^ K) u =
      ∑ j ∈ Finset.Ico (2 ^ K) M, ⟪u, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j := by
    simp only [haarProj_def, ← Nat.Ico_zero_eq_range]
    rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le (2 ^ K)) hM, add_sub_cancel_left]
  let S' := (Finset.Ico (2 ^ K) M).filter (P.isStraddle s)
  have hinj : Set.InjOn (Nat.log 2) (S' : Set ℕ) := fun j₁ hj₁ j₂ hj₂ hlog ↦ by
    rw [(P.isStraddle_eq_straddleIdx (Finset.mem_filter.mp hj₁).2).2,
      (P.isStraddle_eq_straddleIdx (Finset.mem_filter.mp hj₂).2).2, hlog]
  rw [hdiff, P.norm_sq_orthogonal_sum _ _ (P.pairwise_inner_haarTimeLp_smul _),
    ← Finset.sum_filter_of_ne (p := P.isStraddle s) (fun j hj hne ↦ by
      by_contra hnot; exact hne (by rw [norm_smul, Real.norm_eq_abs, P.orthonormal_haarTimeLp.1,
        mul_one, P.inner_straddleClipped_nonStraddle m
          ((Nat.one_le_two_pow (n := K)).trans (Finset.mem_Ico.mp hj).1) hnot]; simp))]
  simp_rw [norm_smul, Real.norm_eq_abs, P.orthonormal_haarTimeLp.1, mul_one, sq_abs]
  calc ∑ j ∈ S', ⟪u, P.haarTimeLp j⟫_ℝ ^ 2
    _ ≤ ∑ j ∈ S', (1 / 2 : ℝ) ^ (Nat.log 2 j - m) := Finset.sum_le_sum fun j hj ↦ by
        obtain ⟨hj_ico, hj_st⟩ := Finset.mem_filter.mp hj
        obtain ⟨hhas, heq⟩ := P.isStraddle_eq_straddleIdx hj_st
        have hi := P.abs_inner_straddleClipped_straddleBasis_of_le s
          (hmK.le.trans (Nat.le_log_of_pow_le (by norm_num) (Finset.mem_Ico.mp hj_ico).1))
        rw [P.straddleBasis_eq_haarTimeLp hhas, ← heq] at hi
        rw [← sq_abs ⟪u, P.haarTimeLp j⟫_ℝ, ← inv_sqrt2_pow_sq (Nat.log 2 j - m)]
        exact pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = ∑ m' ∈ S'.image (Nat.log 2), (1 / 2 : ℝ) ^ (m' - m) :=
        (Finset.sum_image (f := fun m' ↦ (1 / 2 : ℝ) ^ (m' - m)) hinj).symm
    _ ≤ ∑ m' ∈ Finset.Ico K (Nat.log 2 M + 1), (1 / 2 : ℝ) ^ (m' - m) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun m' hm' ↦ by
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm'
          obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
          exact Finset.mem_Ico.mpr ⟨Nat.le_log_of_pow_le (by norm_num) hlo,
            Nat.lt_succ_of_le (Nat.log_mono_right hhi.le)⟩) (fun _ _ _ ↦ by positivity)
    _ = (1 / 2 : ℝ) ^ (K - m) * ∑ d ∈ Finset.range (Nat.log 2 M + 1 - K), (1 / 2 : ℝ) ^ d := by
        rw [Finset.mul_sum, Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr rfl fun d _ ↦ by
          rw [← pow_add, show K - m + d = K + d - m by omega]
    _ ≤ 2 * (1 / 2 : ℝ) ^ (K - m) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (sum_half_pow_le _) (by positivity)

private lemma filter_range_eq_range_card (S : Finset ℕ)
    (hdown : ∀ x y, x < y → y ∈ S → x ∈ S) : S = Finset.range S.card := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ Finset.mem_range.mpr ?_) (by simp)
  by_contra hle; push Not at hle
  have hcard := Finset.card_le_card (fun x hx ↦ by
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)) with rfl | hlt
    exacts [hy, hdown x y hlt hy] : Finset.range (y + 1) ⊆ S)
  rw [Finset.card_range] at hcard; omega

private theorem sum_sq_inner_straddleBasis_le (s : ℝ≥0) (f : P.L2T) (L : ℕ) :
    ∑ m ∈ Finset.range L, ⟪f, P.straddleBasis s m⟫_ℝ ^ 2 ≤ ‖f‖ ^ 2 := by classical
  let v := ∑ m ∈ Finset.range L, ⟪f, P.straddleBasis s m⟫_ℝ • P.straddleBasis s m
  have hsq : ‖v‖ ^ 2 = ∑ m ∈ Finset.range L, ⟪f, P.straddleBasis s m⟫_ℝ ^ 2 := by
    rw [P.norm_sq_orthogonal_sum (Finset.range L) _ (fun m₁ m₂ hm ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        P.pairwise_inner_straddleBasis s hm, mul_zero, mul_zero])]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [straddleBasis]; split_ifs <;> simp [norm_smul, P.orthonormal_haarTimeLp.1, sq_abs]
  have hinner : ⟪f, v⟫_ℝ = ‖v‖ ^ 2 := by
    rw [hsq, inner_sum]; exact Finset.sum_congr rfl fun m _ ↦ by rw [inner_smul_right, sq]
  have hle : ‖v‖ ≤ ‖f‖ := by
    by_cases hv : ‖v‖ = 0; · rw [hv]; exact norm_nonneg f
    nlinarith [hinner.symm.le.trans (real_inner_le_norm f v), norm_nonneg v, norm_nonneg f]
  rw [← hsq]; exact pow_le_pow_left₀ (norm_nonneg v) hle 2

private lemma inv_sqrt2_sum_range_le (n : ℕ) :
    ∑ d ∈ Finset.range n, (Real.sqrt 2)⁻¹ ^ d ≤ 7 / 2 := by
  have hr57 : (Real.sqrt 2)⁻¹ ≤ 5 / 7 :=
    le_of_sq_le_sq (by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num) (by norm_num)
  rw [geom_sum_eq (hr57.trans_lt (by norm_num)).ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  refine (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]; linarith

private lemma inv_sqrt2_sum_Ico_le (n : ℕ) :
    ∑ d ∈ Finset.Ico 1 n, (Real.sqrt 2)⁻¹ ^ d ≤ 5 / 2 := by
  rcases le_or_gt n 1 with hn | hn
  · rw [Finset.Ico_eq_empty_of_le hn, Finset.sum_empty]; positivity
  · have hsum : (Real.sqrt 2)⁻¹ ^ 0 + ∑ d ∈ Finset.Ico 1 n, (Real.sqrt 2)⁻¹ ^ d =
        ∑ d ∈ Finset.range n, (Real.sqrt 2)⁻¹ ^ d := by
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < n)]
    linarith [inv_sqrt2_sum_range_le n, show (Real.sqrt 2)⁻¹ ^ 0 = 1 from pow_zero _]

private theorem norm_partialSups_abs_straddle_offset_le (s : ℝ≥0) (f : P.L2T) (L : ℕ)
    (mask : ℕ → Prop) [DecidablePred mask] (idx : ℕ → ℕ)
    (hidx_inj : ∀ m₁ m₂, mask m₁ → mask m₂ → idx m₁ = idx m₂ → m₁ = m₂) (d : ℕ)
    (hd : ∀ m < L, mask m → |⟪P.straddleClipped s m, P.straddleBasis s (idx m)⟫_ℝ| ≤
      (Real.sqrt 2)⁻¹ ^ d) :
    ‖pSup (fun R ↦ P.IW (∑ m ∈ Finset.range R, if mask m then (⟪f, P.straddleBasis s m⟫_ℝ
      * ⟪P.straddleClipped s m, P.straddleBasis s (idx m)⟫_ℝ) • P.straddleBasis s (idx m)
      else 0)) L‖ ≤ 2 * (Real.sqrt 2)⁻¹ ^ d * ‖f‖ := by
  let v (m : ℕ) : P.L2T := if mask m then (⟪f, P.straddleBasis s m⟫_ℝ *
    ⟪P.straddleClipped s m, P.straddleBasis s (idx m)⟫_ℝ) • P.straddleBasis s (idx m) else 0
  have hv_orth : Pairwise fun m₁ m₂ ↦ ⟪v m₁, v m₂⟫_ℝ = 0 := fun m₁ m₂ hm ↦ by
    dsimp only [v]; split_ifs with h1 h2
    · simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      rw [P.pairwise_inner_straddleBasis s (fun heq ↦ hm (hidx_inj m₁ m₂ h1 h2 heq)),
        mul_zero, mul_zero]
    all_goals simp
  have hnorm_v : ‖∑ m ∈ Finset.range L, v m‖ ≤ (Real.sqrt 2)⁻¹ ^ d * ‖f‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [P.norm_sq_orthogonal_sum (Finset.range L) v hv_orth]
    refine (Finset.sum_le_sum (g := fun m ↦ ⟪f, P.straddleBasis s m⟫_ℝ ^ 2 *
        ((Real.sqrt 2)⁻¹ ^ d) ^ 2) fun m hm ↦ ?_).trans ?_
    · dsimp only [v]; split_ifs with hmask
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, mul_pow, mul_pow, sq_abs]
        have hb1 := pow_le_pow_left₀ (norm_nonneg _) (P.norm_straddleBasis_le s (idx m)) 2
        rw [one_pow] at hb1
        exact (mul_le_of_le_one_right (by positivity) hb1).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hd m (Finset.mem_range.mp hm) hmask) 2) (sq_nonneg _))
      · rw [norm_zero, zero_pow (by norm_num)]; positivity
    · rw [← Finset.sum_mul]; linarith [mul_le_mul_of_nonneg_right
        (P.sum_sq_inner_straddleBasis_le s f L) (sq_nonneg ((Real.sqrt 2)⁻¹ ^ d))]
  exact (P.norm_partialSups_abs_orthogonal_sum_le v hv_orth L).trans (by nlinarith [hnorm_v])

private lemma filter_Ico_isStraddle (s : ℝ≥0) (n : ℕ) [DecidablePred (P.isStraddle s)] :
    (Finset.Ico 1 n).filter (P.isStraddle s) = (Finset.range n).filter (P.isStraddle s) := by
  ext j; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.1, h.1⟩, h.2⟩⟩

private theorem straddleClipped_haarProj_two_pow (s : ℝ≥0) (m K : ℕ) :
    P.haarProj (2 ^ K) (P.straddleClipped s m) =
      ⟪P.straddleClipped s m, P.haarTimeLp 0⟫_ℝ • P.haarTimeLp 0 +
        ∑ m' ∈ Finset.range K,
          ⟪P.straddleClipped s m, P.straddleBasis s m'⟫_ℝ • P.straddleBasis s m' := by classical
  rw [haarProj_def, ← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.two_pow_pos K)]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := P.isStraddle s) fun j hj hne ↦ by
    by_contra hnot; exact hne (by rw [P.inner_straddleClipped_nonStraddle m
      (Finset.mem_Ico.mp hj).1 hnot, zero_smul])]
  rw [P.filter_Ico_isStraddle s (2 ^ K), P.sum_filter_isStraddle s (n := 2 ^ K) (L := K) le_rfl
      (fun j ↦ ⟪P.straddleClipped s m, P.haarTimeLp j⟫_ℝ • P.haarTimeLp j),
    ← Finset.sum_filter_of_ne (p := P.hasStraddleAt s) (s := Finset.range K)
      (fun m' _ hne ↦ by by_contra hnot; exact hne (by simp [straddleBasis, hnot])),
    Finset.filter_congr fun m' hm' ↦ ⟨fun h ↦ h.1, fun hhas ↦ ⟨hhas, by
      have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (P.straddleIdx s m')
      rw [P.log_straddleIdx hhas] at hlt
      exact hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hm'))⟩⟩]
  exact Finset.sum_congr rfl fun m' hm' ↦ by
    rw [P.straddleBasis_eq_haarTimeLp (Finset.mem_filter.mp hm').2]

private lemma finset_range_split_at (v : ℕ → P.L2T) {m K L : ℕ} (hmL : m < L) (hLK : L ≤ K) :
    ∑ m' ∈ Finset.range K, v m' =
      (∑ d ∈ Finset.range K, if m + d < K then v (m + d) else 0) +
        (∑ d ∈ Finset.Ico 1 L, if d ≤ m then v (m - d) else 0) := by
  have hpos : (∑ d ∈ Finset.range K, if m + d < K then v (m + d) else 0) =
      ∑ m' ∈ Finset.Ico m K, v m' := by
    rw [← Finset.sum_filter, show (Finset.range K).filter (fun d ↦ m + d < K) =
      Finset.range (K - m) by ext d; simp; omega, ← Finset.sum_Ico_eq_sum_range]
  have hneg : (∑ d ∈ Finset.Ico 1 L, if d ≤ m then v (m - d) else 0) =
      ∑ m' ∈ Finset.range m, v m' := by
    rw [← Finset.sum_filter, show (Finset.Ico 1 L).filter (fun d ↦ d ≤ m) = Finset.Ico 1 (m + 1)
      by ext d; simp; omega, Finset.sum_Ico_eq_sum_range (fun d ↦ v (m - d)) 1 (m + 1),
      Nat.add_sub_cancel, show (∑ j ∈ Finset.range m, v (m - (1 + j))) =
      ∑ j ∈ Finset.range m, v (m - 1 - j) from Finset.sum_congr rfl fun j _ ↦ congrArg v
        (by omega), Finset.sum_range_reflect]
  rw [hpos, hneg, add_comm, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
    Finset.sum_Ico_consecutive v (Nat.zero_le m) (hmL.le.trans hLK)]

private lemma nat_add_two_mul_le_two_pow (n : ℕ) : (n + 2) * (n + 1) * 2 ≤ 2 ^ (n + 5) := by
  induction n with | zero => norm_num | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · norm_num
    rw [show n + 1 + 5 = n + 5 + 1 by omega, pow_succ']; nlinarith [Nat.pos_of_ne_zero hn]

private theorem stepFn_haarTimeLp_split (s : ℝ≥0) {j : ℕ} (hj : j ≠ 0) (c : ℝ)
    [Decidable (P.isStraddle s j)] :
    c • P.mulTimeLp (P.stepFn s) (P.haarTimeLp j) =
      (if 1 ≤ j ∧ s ≤ P.haarLeftGrid j then c • P.haarTimeLp j else 0) +
        (if P.isStraddle s j then c • P.mulTimeLp (P.stepFn s) (P.haarTimeLp j) else 0) := by
  have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj
  by_cases hst : P.isStraddle s j
  · simp [hst, hst.2.1.not_ge]
  · rcases le_or_gt s (P.haarLeftGrid j) with hL | hL
    · simp [hst, hj1, hL, P.mulTimeLp_stepFn_haarTimeLp_of_le_left hj hL]
    · have hR : P.haarRightGrid j ≤ s := not_lt.mp fun hc ↦ hst ⟨hj1, hL, hc⟩
      simp [hst, hL.not_ge, P.mulTimeLp_stepFn_haarTimeLp_of_right_le hj hR]

private theorem norm_partialSups_abs_stepFn_le (s : ℝ≥0) (f : P.L2T) (N : ℕ) :
    ‖pSup (fun n ↦ P.IW (P.mulTimeLp (P.stepFn s) (P.haarProj n f))) N‖ ≤ 18 * ‖f‖ := by classical
  let hB := isPreBrownianReal_wienerCoord; let L := Nat.log 2 (max N 1) + 1; let K := L + N + 4
  have hL_le : L ≤ N + 1 := by
    dsimp only [L]; by_cases hN : N = 0; · subst hN; simp
    have := (Nat.log_lt_iff_lt_pow (by norm_num) hN).mpr Nat.lt_two_pow_self
    rw [max_eq_left (Nat.one_le_iff_ne_zero.mpr hN)]; omega
  let S (n : ℕ) := (Finset.range L).filter (fun m ↦ P.hasStraddleAt s m ∧ P.straddleIdx s m < n)
  let R (n : ℕ) : ℕ := (S n).card
  have hR_le (n : ℕ) : R n ≤ L :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range L)
  have hS_eq (n : ℕ) : S n = Finset.range (R n) :=
    filter_range_eq_range_card _ fun x y hxy hy ↦ by
      obtain ⟨hyL, hy_has, hy_lt⟩ := Finset.mem_filter.mp hy
      have hx := P.hasStraddleAt_mono_down hxy.le hy_has
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hxy.trans (Finset.mem_range.mp hyL)),
        hx, (P.straddleIdx_strictMono hxy hx hy_has).trans hy_lt⟩
  let sc := P.straddleClipped s; let sb := P.straddleBasis s; let Q := P.haarProj (2 ^ K)
  let ht := P.haarTimeLp; let M := P.mulTimeLp (P.stepFn s)
  let nsVec (j : ℕ) : P.L2T := if 1 ≤ j ∧ s ≤ P.haarLeftGrid j then ⟪f, ht j⟫_ℝ • ht j else 0
  let Y0 := P.IW (⟪f, ht 0⟫_ℝ • M (ht 0)); let X0 (n : ℕ) := if n = 0 then 0 else Y0
  let Xns (n : ℕ) := P.IW (∑ j ∈ Finset.range n, nsVec j)
  let Xstr (r : ℕ) := P.IW (∑ m ∈ Finset.range r, ⟪f, sb m⟫_ℝ • sc m)
  have hdecomp (n : ℕ) (hn : n ≤ N) : P.IW (M (P.haarProj n f)) = X0 n + Xns n + Xstr (R n) := by
    by_cases hn0 : n = 0
    · subst hn0; simp [haarProj_zero, X0, Xns, Xstr, show R 0 = 0 by simp [R, S]]
    · have hstr : ∑ j ∈ Finset.Ico 1 n, (if P.isStraddle s j then ⟪f, ht j⟫_ℝ • M (ht j) else 0) =
          ∑ m ∈ Finset.range (R n), ⟪f, sb m⟫_ℝ • sc m := by
        rw [← Finset.sum_filter, P.filter_Ico_isStraddle s n, P.sum_filter_isStraddle s
          (hn.trans ((le_max_left N 1).trans (Nat.lt_pow_succ_log_self (by norm_num) _).le)),
          show (Finset.range L).filter _ = S n from rfl, hS_eq n]
        exact Finset.sum_congr rfl fun m hm ↦ by
          dsimp only [ht, sb, sc, M]
          rw [← P.straddleBasis_eq_haarTimeLp (Finset.mem_filter.mp (hS_eq n ▸ hm)).2.1]; rfl
      have hns1 : ∑ j ∈ Finset.Ico 1 n, nsVec j = ∑ j ∈ Finset.range n, nsVec j := by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hn0)]
        simp [nsVec]
      rw [P.haarProj_def, map_sum]; simp_rw [map_smul]
      rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hn0),
        Nat.zero_add, Finset.sum_congr rfl (fun j hj ↦ P.stepFn_haarTimeLp_split s
          (by have := (Finset.mem_Ico.mp hj).1; omega) _), Finset.sum_add_distrib]
      change P.IW (⟪f, ht 0⟫_ℝ • M (ht 0) + (∑ j ∈ Finset.Ico 1 n, nsVec j +
        ∑ j ∈ Finset.Ico 1 n, if P.isStraddle s j then ⟪f, ht j⟫_ℝ • M (ht j) else 0)) = _
      rw [hns1, hstr, add_assoc, map_add, map_add]; simp [X0, Xns, Xstr, Y0, hn0]
  have hX0_le : ‖pSup X0 N‖ ≤ 1 * ‖f‖ := by
    have heq : ‖pSup X0 N‖ ≤ 1 * ‖Y0‖ := (norm_partialSups_abs_le_of_eq_on _ _ fun n _ ↦ by
      dsimp only [X0]; split_ifs <;> simp).trans (norm_partialSups_abs_smul_fun_le
        (fun n ↦ if n = 0 then 0 else 1) Y0 N zero_le_one fun n _ ↦ by split_ifs <;> norm_num)
    have hmul := P.norm_mulTimeLp_le (P.memLp_top_stepFn s)
      (Eventually.of_forall fun u ↦ P.abs_stepFn_le_one s (u : ℝ)) (ht 0)
    have hcoeff : |⟪f, ht 0⟫_ℝ| ≤ ‖f‖ := by
      simpa [ht, P.orthonormal_haarTimeLp.1] using abs_real_inner_le_norm f (ht 0)
    rw [hB.norm_wienerIntegralL2 P.bEndNNReal, norm_smul, Real.norm_eq_abs] at heq
    rw [P.orthonormal_haarTimeLp.1, mul_one] at hmul
    nlinarith [norm_nonneg (M (ht 0)), norm_nonneg f]
  have hXns_le : ‖pSup Xns N‖ ≤ 2 * ‖f‖ := by
    have hns_orth : Pairwise fun i j ↦ ⟪nsVec i, nsVec j⟫_ℝ = 0 := fun i j hij ↦ by
      dsimp only [nsVec]; split_ifs
      · exact P.pairwise_inner_haarTimeLp_smul (fun j ↦ ⟪f, ht j⟫_ℝ) hij
      all_goals simp
    refine (P.norm_partialSups_abs_orthogonal_sum_le nsVec hns_orth N).trans
      (mul_le_mul_of_nonneg_left (le_of_sq_le_sq ?_ (norm_nonneg f)) (by norm_num))
    rw [P.norm_sq_orthogonal_sum (Finset.range N) nsVec hns_orth]
    refine (Finset.sum_le_sum (g := fun j ↦ ‖⟪f, ht j⟫_ℝ • ht j‖ ^ 2) fun j _ ↦ by
      dsimp only [nsVec]; split_ifs <;> simp).trans ?_
    rw [← P.norm_sq_orthogonal_sum _ _ (P.pairwise_inner_haarTimeLp_smul _), ← haarProj_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.norm_haarProj_le N f) 2
  have hXstr_le : ‖pSup (fun n ↦ Xstr (R n)) N‖ ≤ 15 * ‖f‖ := by
    refine (norm_partialSups_abs_le_of_map (fun n ↦ Xstr (R n)) Xstr
      (fun n _ ↦ ⟨R n, hR_le n, rfl⟩)).trans ?_
    let c (m : ℕ) := ⟪f, sb m⟫_ℝ; let u0 (m : ℕ) := (c m * ⟪sc m, ht 0⟫_ℝ) • ht 0
    let utail (m : ℕ) := c m • (sc m - Q (sc m))
    let upos (d m : ℕ) := if m + d < K then (c m * ⟪sc m, sb (m + d)⟫_ℝ) • sb (m + d) else 0
    let uneg (d m : ℕ) := if d ≤ m then (c m * ⟪sc m, sb (m - d)⟫_ℝ) • sb (m - d) else 0
    let Y0' (r : ℕ) := P.IW (∑ m ∈ Finset.range r, u0 m)
    let Ytail (r : ℕ) := P.IW (∑ m ∈ Finset.range r, utail m)
    let Ypos (d r : ℕ) := P.IW (∑ m ∈ Finset.range r, upos d m)
    let Yneg (d r : ℕ) := P.IW (∑ m ∈ Finset.range r, uneg d m)
    have hcs : ∑ m ∈ Finset.range L, |c m| ^ 2 ≤ ‖f‖ ^ 2 := by
      simp_rw [sq_abs]; exact P.sum_sq_inner_straddleBasis_le s f L
    have hXstr_decomp (r : ℕ) (hr : r ≤ L) : Xstr r =
        Y0' r + Ytail r + ∑ d ∈ Finset.range K, Ypos d r + ∑ d ∈ Finset.Ico 1 L, Yneg d r := by
      have hm_decomp (m : ℕ) (hm : m < r) : c m • sc m = u0 m + utail m +
          (∑ d ∈ Finset.range K, upos d m) + (∑ d ∈ Finset.Ico 1 L, uneg d m) := by
        have hproj : Q (sc m) = ⟪sc m, ht 0⟫_ℝ • ht 0 +
            ((∑ d ∈ Finset.range K, if m + d < K then ⟪sc m, sb (m + d)⟫_ℝ • sb (m + d) else 0) +
            ∑ d ∈ Finset.Ico 1 L, if d ≤ m then ⟪sc m, sb (m - d)⟫_ℝ • sb (m - d) else 0) := by
          dsimp only [Q, sc, sb]; rw [P.straddleClipped_haarProj_two_pow s m K,
            finset_range_split_at P _ (hm.trans_le hr) (by dsimp only [K]; omega)]
        rw [← add_sub_cancel (Q (sc m)) (sc m), smul_add]; nth_rw 1 [hproj, smul_add, smul_add]
        simp only [Finset.smul_sum, smul_ite, smul_zero, smul_smul, u0, utail, upos, uneg]; abel
      dsimp only [Xstr, Y0', Ytail, Ypos, Yneg]
      rw [Finset.sum_congr rfl fun m hm ↦ hm_decomp m (Finset.mem_range.mp hm)]
      simp only [Finset.sum_add_distrib, Finset.sum_comm (s := Finset.range r)
        (t := Finset.range K), Finset.sum_comm (s := Finset.range r) (t := Finset.Ico 1 L),
        map_add, map_sum P.IW]
    have hu0_le : ‖pSup Y0' L‖ ≤ 2 * ‖f‖ := by
      let α (r : ℕ) := ∑ m ∈ Finset.range r, c m * ⟪sc m, ht 0⟫_ℝ
      have hB_le : ∑ m ∈ Finset.range L, |c m| * |⟪sc m, ht 0⟫_ℝ| ≤ 2 * ‖f‖ := le_of_sq_le_sq (by
        have h2 : ∑ m ∈ Finset.range L, |⟪sc m, ht 0⟫_ℝ| ^ 2 ≤ 2 := (Finset.sum_le_sum fun m _ ↦
          (pow_le_pow_left₀ (abs_nonneg _) (P.abs_inner_straddleClipped_zero s m) 2).trans_eq
            (inv_sqrt2_pow_sq m)).trans (sum_half_pow_le L)
        refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
          ((mul_le_mul hcs h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)).trans ?_)
        nlinarith [sq_nonneg ‖f‖]) (by positivity)
      refine ((norm_partialSups_abs_le_of_eq_on Y0' (fun r ↦ α r • P.IW (ht 0)) fun r _ ↦ by
        simp only [Y0', u0, α, ← Finset.sum_smul, map_smul]).trans
        ((norm_partialSups_abs_smul_fun_le α (P.IW (ht 0)) L (Finset.sum_nonneg fun _ _ ↦ by
          positivity) fun r hr ↦ (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
            fun m _ ↦ (abs_mul _ _).le).trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono hr) fun _ _ _ ↦ by positivity))).trans_eq ?_)).trans hB_le
      rw [hB.norm_wienerIntegralL2 P.bEndNNReal, P.orthonormal_haarTimeLp.1, mul_one]
    have hutail_le : ‖pSup Ytail L‖ ≤ 1 * ‖f‖ := by
      refine le_of_sq_le_sq ((norm_partialSups_abs_sq_le_sum _ L).trans ?_) (by positivity)
      have hsq2 : ∑ m ∈ Finset.range L, ‖sc m - Q (sc m)‖ ^ 2 ≤ L * (2 * (1 / 2 : ℝ) ^ (N + 5)) :=
        (Finset.sum_le_sum (g := fun _ ↦ 2 * (1 / 2 : ℝ) ^ (N + 5)) fun m hm ↦
          (P.norm_sq_sub_haarProj_two_pow_straddleClipped
            (by have := Finset.mem_range.mp hm; dsimp only [K]; omega)).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
              (by have := Finset.mem_range.mp hm; dsimp only [K]; omega)) (by norm_num))).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
      have hcomb : ((L + 1 : ℕ) : ℝ) * (L * (2 * (1 / 2 : ℝ) ^ (N + 5))) ≤ 1 := by
        rw [show ((L + 1 : ℕ) : ℝ) * (L * (2 * (1 / 2 : ℝ) ^ (N + 5))) =
          (((L + 1 : ℕ) : ℝ) * L * 2) / (2 : ℝ) ^ (N + 5) by rw [one_div, inv_pow]; ring]
        exact (div_le_one (by positivity)).mpr <| by
          exact_mod_cast (Nat.mul_le_mul_right 2 (Nat.mul_le_mul (by omega) hL_le)).trans
            (nat_add_two_mul_le_two_pow N)
      refine ((Finset.sum_le_sum (g := fun _ ↦ ‖f‖ ^ 2 * (L * (2 * (1 / 2 : ℝ) ^ (N + 5))))
        fun r hr ↦ ?_).trans_eq (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_left_comm])).trans (by nlinarith [mul_le_mul_of_nonneg_left hcomb (sq_nonneg ‖f‖)])
      dsimp only [Ytail]; rw [hB.norm_wienerIntegralL2 P.bEndNNReal]
      have hns : ‖∑ m ∈ Finset.range r, utail m‖ ≤
          ∑ m ∈ Finset.range L, |c m| * ‖sc m - Q (sc m)‖ := (norm_sum_le _ _).trans <|
        (Finset.sum_le_sum fun m _ ↦ by rw [norm_smul, Real.norm_eq_abs]).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp hr))) (fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (norm_nonneg _)))
      exact (pow_le_pow_left₀ (norm_nonneg _) hns 2).trans ((Finset.sum_mul_sq_le_sq_mul_sq
        _ _ _).trans (mul_le_mul hcs hsq2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (sq_nonneg _)))
    have hpos_sum : ∑ d ∈ Finset.range K, ‖pSup (Ypos d) L‖ ≤ 7 * ‖f‖ :=
      (Finset.sum_le_sum fun d _ ↦ P.norm_partialSups_abs_straddle_offset_le s f L
        (fun m ↦ m + d < K) (fun m ↦ m + d) (fun _ _ _ _ heq ↦ by omega) d fun m _ _ ↦ by
          simpa using P.abs_inner_straddleClipped_straddleBasis_of_le s
            (Nat.le_add_right m d)).trans <| by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_sqrt2_sum_range_le K) (by norm_num : (0 : ℝ) ≤ 2))
          (norm_nonneg f)]
    have hneg_sum : ∑ d ∈ Finset.Ico 1 L, ‖pSup (Yneg d) L‖ ≤ 5 * ‖f‖ :=
      (Finset.sum_le_sum fun d hd ↦ P.norm_partialSups_abs_straddle_offset_le s f L
        (fun m ↦ d ≤ m) (fun m ↦ m - d) (fun _ _ _ _ heq ↦ by
          have := (Finset.mem_Ico.mp hd).1; omega) d fun m _ hm ↦ by
          have h := P.abs_inner_straddleClipped_straddleBasis s m (m - d)
          have hnot : ¬ m ≤ m - d := by have := (Finset.mem_Ico.mp hd).1; omega
          simp only [hnot, ↓reduceIte] at h; rwa [Nat.sub_sub_self hm] at h).trans <| by
        rw [← Finset.sum_mul, ← Finset.mul_sum]; linarith [mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (inv_sqrt2_sum_Ico_le L) (by norm_num : (0 : ℝ) ≤ 2))
          (norm_nonneg f)]
    linarith [norm_partialSups_abs_le_of_eq_on Xstr (fun r ↦ Y0' r + Ytail r +
        ∑ d ∈ Finset.range K, Ypos d r + ∑ d ∈ Finset.Ico 1 L, Yneg d r) hXstr_decomp,
      norm_partialSups_abs_add_le (fun r ↦ Y0' r + Ytail r + ∑ d ∈ Finset.range K, Ypos d r)
        (fun r ↦ ∑ d ∈ Finset.Ico 1 L, Yneg d r) L,
      norm_partialSups_abs_add_le (fun r ↦ Y0' r + Ytail r)
        (fun r ↦ ∑ d ∈ Finset.range K, Ypos d r) L, norm_partialSups_abs_add_le Y0' Ytail L,
      norm_partialSups_abs_sum_le (Finset.range K) Ypos L,
      norm_partialSups_abs_sum_le (Finset.Ico 1 L) Yneg L, hu0_le, hutail_le, hpos_sum, hneg_sum]
  linarith [norm_partialSups_abs_le_of_eq_on _ (fun n ↦ X0 n + Xns n + Xstr (R n)) hdecomp,
    norm_partialSups_abs_add_le (fun n ↦ X0 n + Xns n) (fun n ↦ Xstr (R n)) N,
    norm_partialSups_abs_add_le X0 Xns N, hX0_le, hXns_le, hXstr_le]

/-! ### 4. Monotone approximation and Jordan decomposition maximal inequality -/

private lemma nat_succ_le_four_pow (N : ℕ) : N + 1 ≤ 4 ^ N := by
  induction N with | zero => norm_num | succ N ih => rw [pow_succ]; omega

private theorem memLp_top_of_monotoneOn {m : ℝ → ℝ} (hm_mono : MonotoneOn m (Icc 0 (P.b P.T)))
    {M : ℝ} (hm_bd : ∀ u ∈ Icc 0 (P.b P.T), |m u| ≤ M) :
    MemLp (fun u : ℝ≥0 ↦ m (u : ℝ)) ∞ P.μT := by
  let mExt (u : ℝ) := m (Set.projIcc 0 (P.b P.T) P.b_end_pos.le u : ℝ)
  have hmExt : Monotone mExt := fun x y hxy ↦ hm_mono (Set.projIcc _ _ P.b_end_pos.le x).2
    (Set.projIcc _ _ P.b_end_pos.le y).2
    (Subtype.coe_le_coe.mpr (Set.monotone_projIcc (h := P.b_end_pos.le) hxy))
  have hae : (fun u : ℝ≥0 ↦ m (u : ℝ)) =ᵐ[P.μT] fun u : ℝ≥0 ↦ mExt u := by
    filter_upwards [P.ae_timeMeasure_mem_Ioc] with u hu
    dsimp only [mExt]; rw [Set.projIcc_of_mem (h := P.b_end_pos.le)
      ⟨u.coe_nonneg, P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr hu.2⟩]
  refine memLp_top_of_bound ((hmExt.measurable.comp
    NNReal.continuous_coe.measurable).aestronglyMeasurable.congr hae.symm) M ?_
  filter_upwards [P.ae_timeMeasure_mem_Ioc] with u hu
  exact Real.norm_eq_abs _ ▸ hm_bd _ ⟨u.coe_nonneg, P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr hu.2⟩

private theorem norm_partialSups_abs_monotone_le {m : ℝ → ℝ}
    (hm_mono : MonotoneOn m (Icc 0 (P.b P.T))) {M : ℝ} (hm_nn : ∀ u ∈ Icc 0 (P.b P.T), 0 ≤ m u)
    (hm_le : ∀ u ∈ Icc 0 (P.b P.T), m u ≤ M) (f : P.L2T) (N : ℕ) :
    ‖pSup (fun n ↦ P.IW (P.mulTimeLp m (P.haarProj n f))) N‖ ≤ 19 * M * ‖f‖ := by classical
  let Mf (φ : ℝ → ℝ) (n : ℕ) := P.IW (P.mulTimeLp φ (P.haarProj n f))
  have hm_mem := P.memLp_top_of_monotoneOn hm_mono
    fun u hu ↦ (abs_of_nonneg (hm_nn u hu)).symm ▸ hm_le u hu
  have hM0 : 0 ≤ M := (hm_nn 0 (left_mem_Icc.mpr P.b_end_pos.le)).trans
    (hm_le 0 (left_mem_Icc.mpr P.b_end_pos.le))
  let K : ℕ := 2 ^ N; let δ : ℝ := M / (K : ℝ); have hδ0 : 0 ≤ δ := div_nonneg hM0 (by positivity)
  let Sset (r : ℕ) : Set ℝ := {u ∈ Icc 0 (P.b P.T) | ((r : ℝ) + 1) * δ ≤ m u} ∪ {P.b P.T}
  have hS_nn (r : ℕ) : ∀ u ∈ Sset r, 0 ≤ u := fun u hu ↦
    hu.elim (fun h ↦ h.1.1) (fun h ↦ h ▸ P.b_end_pos.le)
  let t (r : ℕ) : ℝ := sInf (Sset r)
  let s (r : ℕ) : ℝ≥0 := ⟨t r, le_csInf ⟨P.b P.T, Or.inr rfl⟩ (hS_nn r)⟩
  let mN (u : ℝ) : ℝ := ∑ r ∈ Finset.range K, δ * P.stepFn (s r) u
  have hmN_mem := P.memLp_top_finset_sum (Finset.range K) (fun r u ↦ δ * P.stepFn (s r) u)
    fun r _ ↦ (P.memLp_top_stepFn (s r)).const_mul δ
  have hm_split (n : ℕ) : Mf m n = Mf mN n + Mf (fun u ↦ m u - mN u) n := by
    dsimp only [Mf]; conv_lhs => rw [show m = fun u ↦ mN u + (m u - mN u) by ext u; ring,
      P.mulTimeLp_add hmN_mem (hm_mem.sub hmN_mem), add_apply, map_add]
  have hmN_bound : ‖pSup (Mf mN) N‖ ≤ 18 * M * ‖f‖ := by
    have hlin (n : ℕ) : Mf mN n = ∑ r ∈ Finset.range K, δ • Mf (P.stepFn (s r)) n := by
      dsimp only [Mf]; rw [P.mulTimeLp_finset_sum (Finset.range K) _ fun r _ ↦
        (P.memLp_top_stepFn (s r)).const_mul δ, FunLike.coe_sum, Finset.sum_apply, map_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by
        rw [P.mulTimeLp_smul δ (P.memLp_top_stepFn (s r)), smul_apply, map_smul]
    refine ((norm_partialSups_abs_le_of_eq_on _ _ fun n _ ↦ hlin n).trans
      (norm_partialSups_abs_sum_le (Finset.range K) _ N)).trans <| (Finset.sum_le_sum fun r _ ↦
      (norm_partialSups_abs_smul_le δ _ N).trans (mul_le_mul_of_nonneg_left
        (P.norm_partialSups_abs_stepFn_le (s r) f N) (abs_nonneg δ))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, abs_of_nonneg hδ0]
    dsimp only [δ, K]; field_simp
  have hae_err : ∀ᵐ u : ℝ≥0 ∂P.μT, |m (u : ℝ) - mN (u : ℝ)| ≤ δ := by
    let F : Finset ℝ := (Finset.range K).image t
    filter_upwards [P.ae_timeMeasure_mem_Ioc, P.ae_timeMeasure_notMem_of_null
      F.finite_toSet.measurableSet (F.finite_toSet.measure_zero volume)] with u hu_ioc hu_notF
    have hu_icc : (u : ℝ) ∈ Icc 0 (P.b P.T) :=
      ⟨u.coe_nonneg, P.coe_bEndNNReal ▸ NNReal.coe_le_coe.mpr hu_ioc.2⟩
    let A := (Finset.range K).filter (fun r ↦ t r < (u : ℝ))
    have hmN_eq : mN (u : ℝ) = (A.card : ℝ) * δ := by
      have hs_coe (r : ℕ) : (s r : ℝ) = t r := rfl
      have hstep (r : ℕ) : P.stepFn (s r) (u : ℝ) = if t r < (u : ℝ) then 1 else 0 := by
        by_cases hlt : t r < (u : ℝ) <;> simp [stepFn, hs_coe, hlt, hu_icc.2]
      dsimp only [mN]; simp_rw [hstep]; rw [← Finset.mul_sum, Finset.sum_boole, mul_comm]
    have hlow : mN (u : ℝ) ≤ m (u : ℝ) := by
      by_cases hA : A.Nonempty
      · let r₁ := A.max' hA
        have hc : (A.card : ℝ) ≤ (r₁ : ℝ) + 1 := by
          exact_mod_cast (Finset.card_le_card fun r hr ↦ Finset.mem_range.mpr
            (Nat.lt_succ_of_le (A.le_max' r hr))).trans_eq (Finset.card_range (r₁ + 1))
        obtain ⟨v, hv, hlt⟩ := (csInf_lt_iff ⟨0, hS_nn r₁⟩ ⟨P.b P.T, Or.inr rfl⟩).mp
          (Finset.mem_filter.mp (A.max'_mem hA)).2
        rw [hmN_eq]; refine (mul_le_mul_of_nonneg_right hc hδ0).trans ?_
        rcases hv with ⟨hic, hmv⟩ | rfl
        exacts [hmv.trans (hm_mono hic hu_icc hlt.le), absurd hlt (not_lt.mpr hu_icc.2)]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hA] at hmN_eq; simp [hmN_eq, hm_nn _ hu_icc]
    have hhigh : m (u : ℝ) ≤ mN (u : ℝ) + δ := by
      by_cases hcA : (Finset.range K \ A).Nonempty
      · let r₀ := (Finset.range K \ A).min' hcA
        have hr₀ := Finset.mem_sdiff.mp (Finset.min'_mem _ hcA)
        have hlt_u : (u : ℝ) < t r₀ := lt_of_le_of_ne (not_lt.mp fun hc ↦ hr₀.2
          (Finset.mem_filter.mpr ⟨hr₀.1, hc⟩)) fun heq ↦ hu_notF
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨r₀, hr₀.1, heq.symm⟩))
        have hmu_lt : m (u : ℝ) < ((r₀ : ℝ) + 1) * δ := by
          by_contra hge; push Not at hge
          exact not_le.mpr hlt_u (csInf_le ⟨0, hS_nn r₀⟩ (Or.inl ⟨hu_icc, hge⟩))
        have hc : (r₀ : ℝ) ≤ A.card := by
          exact_mod_cast (Finset.card_range r₀).symm.trans_le (Finset.card_le_card fun r hr ↦ by
            by_contra hrA; exact not_le.mpr (Finset.mem_range.mp hr) (Finset.min'_le _ r
              (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hr).trans
                (Finset.mem_range.mp hr₀.1)), hrA⟩)))
        rw [hmN_eq]; linarith [mul_le_mul_of_nonneg_right (add_le_add_right hc 1) hδ0]
      · have hc : (K : ℝ) ≤ A.card := by
          exact_mod_cast (Finset.card_range K).symm.trans_le (Finset.card_le_card
            (Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hcA)))
        have hM : m (u : ℝ) ≤ (K : ℝ) * δ := by
          dsimp only [δ, K]; rw [mul_div_cancel₀ M (by positivity)]; exact hm_le _ hu_icc
        rw [hmN_eq]; linarith [mul_le_mul_of_nonneg_right hc hδ0]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have herr_bound : ‖pSup (Mf (fun u ↦ m u - mN u)) N‖ ≤ 1 * M * ‖f‖ := by
    refine le_of_sq_le_sq ((norm_partialSups_abs_sq_le_sum _ N).trans ?_) (by positivity)
    refine ((Finset.sum_le_sum (g := fun _ ↦ (δ * ‖f‖) ^ 2) fun n _ ↦ ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])).trans ?_
    · dsimp only [Mf]; rw [isPreBrownianReal_wienerCoord.norm_wienerIntegralL2 P.bEndNNReal]
      exact pow_le_pow_left₀ (norm_nonneg _) ((P.norm_mulTimeLp_le (hm_mem.sub hmN_mem)
        hae_err _).trans (mul_le_mul_of_nonneg_left (P.norm_haarProj_le n f) hδ0)) 2
    · rw [show ((N + 1 : ℕ) : ℝ) * (δ * ‖f‖) ^ 2 = ((N + 1 : ℕ) : ℝ) / (4 : ℝ) ^ N *
        (M * ‖f‖) ^ 2 by dsimp only [δ, K]; push_cast; rw [mul_pow, div_pow, ← pow_mul,
          mul_comm N 2, pow_mul]; norm_num; ring]
      exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr
        (by exact_mod_cast nat_succ_le_four_pow N)) (sq_nonneg _)).trans_eq (by ring)
  linarith [(norm_partialSups_abs_le_of_eq_on _ _ fun n _ ↦ hm_split n).trans
    (norm_partialSups_abs_add_le _ _ N), hmN_bound, herr_bound]

private theorem norm_partialSups_abs_bv_le {g : ℝ → ℝ}
    (hg_bv : BoundedVariationOn g (Icc 0 (P.b P.T))) : ∃ C ≥ 0, ∀ (f : P.L2T) (N : ℕ),
      ‖pSup (fun n ↦ P.IW (P.mulTimeLp g (P.haarProj n f))) N‖ ≤ C * ‖f‖ := by
  obtain ⟨p, q, hp, hq, hg_eq⟩ := hg_bv.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn
  let p' (u : ℝ) := p u - p 0; let q' (u : ℝ) := q u - q 0
  have hpart (r : ℝ → ℝ) (hr : MonotoneOn r (Icc 0 (P.b P.T))) :
      MonotoneOn (fun u ↦ r u - r 0) (Icc 0 (P.b P.T)) ∧ (∀ u ∈ Icc 0 (P.b P.T), 0 ≤ r u - r 0) ∧
        (∀ u ∈ Icc 0 (P.b P.T), r u - r 0 ≤ r (P.b P.T) - r 0) ∧
        MemLp (fun u : ℝ≥0 ↦ r (u : ℝ) - r 0) ∞ P.μT :=
    ⟨fun _ hx _ hy h ↦ sub_le_sub_right (hr hx hy h) _,
      fun u hu ↦ sub_nonneg.mpr (hr (left_mem_Icc.mpr P.b_end_pos.le) hu hu.1),
      fun u hu ↦ sub_le_sub_right (hr hu (right_mem_Icc.mpr P.b_end_pos.le) hu.2) _,
      P.memLp_top_of_monotoneOn (fun _ hx _ hy h ↦ sub_le_sub_right (hr hx hy h) _) fun u hu ↦ by
        rw [abs_of_nonneg (sub_nonneg.mpr (hr (left_mem_Icc.mpr P.b_end_pos.le) hu hu.1))]
        exact sub_le_sub_right (hr hu (right_mem_Icc.mpr P.b_end_pos.le) hu.2) _⟩
  obtain ⟨hp'_m, hp'_nn, hp'_le, hp'_mem⟩ := hpart p hp
  obtain ⟨hq'_m, hq'_nn, hq'_le, hq'_mem⟩ := hpart q hq
  refine ⟨2 * |g 0| + 19 * p' (P.b P.T) + 19 * q' (P.b P.T), by
    linarith [abs_nonneg (g 0), hp'_nn (P.b P.T) (right_mem_Icc.mpr P.b_end_pos.le),
      hq'_nn (P.b P.T) (right_mem_Icc.mpr P.b_end_pos.le)], fun f N ↦ ?_⟩
  let Mf (φ : ℝ → ℝ) (n : ℕ) := P.IW (P.mulTimeLp φ (P.haarProj n f))
  have hsub_eq (n : ℕ) : Mf g n = (Mf (fun _ ↦ g 0) n + Mf p' n) + (-1 : ℝ) • Mf q' n := by
    dsimp only [Mf]; conv_lhs => rw [show g = fun u ↦ g 0 + p' u - q' u by
        ext u; dsimp only [p', q']; rw [hg_eq, Pi.sub_apply, Pi.sub_apply]; ring,
      P.mulTimeLp_sub (φ₁ := fun u ↦ g 0 + p' u) (φ₂ := q') ((memLp_const (g 0)).add hp'_mem)
        hq'_mem, P.mulTimeLp_add (φ₁ := fun _ ↦ g 0) (φ₂ := p') (memLp_const (g 0)) hp'_mem]
    simp only [add_apply, neg_apply, map_add, map_neg, neg_one_smul, sub_eq_add_neg]
  have h3 : ‖pSup (fun n ↦ (-1 : ℝ) • Mf q' n) N‖ ≤ 19 * q' (P.b P.T) * ‖f‖ :=
    (norm_partialSups_abs_smul_le (-1 : ℝ) _ N).trans <| by
      simpa using P.norm_partialSups_abs_monotone_le hq'_m hq'_nn hq'_le f N
  linarith [(norm_partialSups_abs_le_of_eq_on _ _ fun n _ ↦ hsub_eq n).trans
    (norm_partialSups_abs_add_le _ _ N), norm_partialSups_abs_add_le (Mf (fun _ ↦ g 0))
    (Mf p') N, h3, P.norm_partialSups_abs_const_le (g 0) f N,
    P.norm_partialSups_abs_monotone_le hp'_m hp'_nn hp'_le f N]

/-! ### 5. Almost-everywhere convergence and unconditional PWZ composition law -/

private theorem ae_tendsto_wienerIntegralL2_mulTimeLp_haarProj {g : ℝ → ℝ}
    (hg_bv : BoundedVariationOn g (Icc 0 (P.b P.T))) (f : P.L2T) :
    ∀ᵐ ω ∂μW, ∃ L : ℝ,
      Tendsto (fun n ↦ (P.IW (P.mulTimeLp g (P.haarProj n f))) ω) atTop (𝓝 L) := by
  let Z (n : ℕ) (ω : C(ℝ≥0, ℝ)) := (P.IW (P.mulTimeLp g (P.haarProj n f))) ω
  obtain ⟨C, hC0, hC⟩ := P.norm_partialSups_abs_bv_le hg_bv
  have hK_ex (m : ℕ) : ∃ k : ℕ, ‖f - P.haarProj k f‖ ≤ (1 / 4 : ℝ) ^ m / (C + 1) := by
    have ht := P.tendsto_haarTimeProj f; simp_rw [← P.haarProj_def] at ht
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp ht ((1 / 4 : ℝ) ^ m / (C + 1)) (by positivity)
    exact ⟨k, by have hd := (hk k le_rfl).le; rwa [dist_comm, dist_eq_norm] at hd⟩
  let K (m : ℕ) := (hK_ex m).choose
  let A (m N : ℕ) : Set C(ℝ≥0, ℝ) :=
    {ω | ∃ n ∈ Finset.Icc (K m) (K m + N), (1 / 2 : ℝ) ^ m ≤ |Z n ω - Z (K m) ω|}
  have hA_bound (m N : ℕ) : μW (A m N) ≤ (4⁻¹ : ℝ≥0∞) ^ m := by
    let fm := f - P.haarProj (K m) f
    let Mm := pSup (fun n ↦ P.IW (P.mulTimeLp g (P.haarProj n fm))) (K m + N)
    let S : Set C(ℝ≥0, ℝ) := {ω | (1 / 4 : ℝ) ^ m ≤ (Mm ω) ^ 2}
    have hA_le_S : μW (A m N) ≤ μW S := measure_mono_ae <| by
      filter_upwards [(eventually_all_finset (Finset.Icc (K m) (K m + N))).mpr fun n _ ↦
          Lp.coeFn_sub (P.IW (P.mulTimeLp g (P.haarProj n f)))
            (P.IW (P.mulTimeLp g (P.haarProj (K m) f))),
        coeFn_partialSups_abs (fun n ↦ P.IW (P.mulTimeLp g (P.haarProj n fm))) (K m + N)]
        with ω hsub hMm ⟨n, hn_mem, hn_ge⟩
      have hn' := Finset.mem_Icc.mp hn_mem; have hsubn := hsub n hn_mem
      conv_lhs at hsubn =>
        rw [← map_sub, ← map_sub, ← P.haarProj_haarProj_of_le hn'.1 f, ← P.haarProj_sub]
      rw [show Z n ω - Z (K m) ω = (P.IW (P.mulTimeLp g (P.haarProj n fm))) ω from
        hsubn.symm] at hn_ge
      have hle1 : (1 / 2 : ℝ) ^ m ≤ |Mm ω| := by
        rw [hMm, Pi.partialSups_apply]; exact hn_ge.trans ((le_partialSups_of_le (fun x ↦
          |(P.IW (P.mulTimeLp g (P.haarProj x fm))) ω|) hn'.2).trans (le_abs_self _))
      rw [Set.mem_ofPred_eq, show (1 / 4 : ℝ) ^ m = ((1 / 2 : ℝ) ^ m) ^ 2 by
        rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num, ← sq_abs (Mm ω)]
      exact pow_le_pow_left₀ (by positivity) hle1 2
    have hMm_le : ‖Mm‖ ≤ (1 / 4 : ℝ) ^ m := (hC fm (K m + N)).trans <|
      (mul_le_mul_of_nonneg_left (hK_ex m).choose_spec hC0).trans <| by
        rw [mul_div_assoc', ← div_mul_eq_mul_div]
        exact (mul_le_mul_of_nonneg_right ((div_le_one (by linarith)).mpr (by linarith))
          (by positivity)).trans_eq (one_mul _)
    have hint_le : ∫ ω, (Mm ω) ^ 2 ∂μW ≤ ((1 / 4 : ℝ) ^ m) ^ 2 := by
      rw [show ∫ ω, (Mm ω) ^ 2 ∂μW = ‖Mm‖ ^ 2 by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ by simp [sq])]
      exact pow_le_pow_left₀ (norm_nonneg _) hMm_le 2
    have hreal_le : μW.real S ≤ (1 / 4 : ℝ) ^ m := le_of_mul_le_mul_left
      ((mul_meas_ge_le_integral_of_nonneg (μ := μW) (f := fun ω ↦ (Mm ω) ^ 2)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Lp.memLp Mm).integrable_sq
        ((1 / 4 : ℝ) ^ m)).trans (hint_le.trans_eq (sq _))) (pow_pos (by norm_num) m)
    refine hA_le_S.trans ?_
    rw [show (4⁻¹ : ℝ≥0∞) ^ m = ENNReal.ofReal ((1 / 4 : ℝ) ^ m) by
        rw [ENNReal.ofReal_pow (by positivity), one_div, ENNReal.ofReal_inv_of_pos (by norm_num),
          ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_toReal (measure_ne_top μW S), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal hreal_le
  have hB_bound (m : ℕ) : μW (⋃ N : ℕ, A m N) ≤ (4⁻¹ : ℝ≥0∞) ^ m := le_of_tendsto
    (tendsto_measure_iUnion_atTop fun N₁ N₂ hN ω ⟨n, hn, hge⟩ ↦
      ⟨n, Finset.Icc_subset_Icc_right (Nat.add_le_add_left hN _) hn, hge⟩)
    (Eventually.of_forall fun N ↦ hA_bound m N)
  filter_upwards [ae_eventually_notMem
    ((tsum_le_tsum hB_bound).trans_lt (tsum_geometric_lt_top.mpr (by norm_num))).ne] with ω hω
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hω
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨m1, hm1⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).eventually (gt_mem_nhds (half_pos hε)))
  let m := max m₀ m1; refine ⟨K m, fun n hn k hk ↦ ?_⟩
  have hbd (r : ℕ) (hr : K m ≤ r) : |Z r ω - Z (K m) ω| < (1 / 2 : ℝ) ^ m := by
    by_contra hge; push Not at hge; exact hm₀ m (le_max_left _ _)
      (mem_iUnion.mpr ⟨r - K m, ⟨r, Finset.mem_Icc.mpr ⟨hr, by omega⟩, hge⟩⟩)
  rw [Real.dist_eq]; linarith [abs_sub_le (Z n ω) (Z (K m) ω) (Z k ω),
    abs_sub_comm (Z (K m) ω) (Z k ω), hbd n hn, hbd k hk, hm1 m (le_max_right _ _)]

/-- Unconditional existence of the PWZ stochastic integral `(w, \mathcal{Z}_k(x, ·))^~` for
`μ`-almost every `x ∈ C_{a,b}[0, T]` (`\eqref{eq:Z-bsic-p}`, `main.tex` lines 438--446). -/
theorem ae_hasPWZIntegral_gaussianPath (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    ∀ᵐ x ∂P.gbmpMeasure, P.HasPWZIntegral w (P.gaussianPath k x) := by
  let S (n : ℕ) : P.CameronMartinSpace :=
    ∑ j ∈ Finset.range n, P.cameronMartinInner w (P.haarBasis j) • P.haarBasis j
  have hS_toLp (n : ℕ) : P.toTimeLp (S n) = P.haarProj n (P.toTimeLp w) := by
    induction n with
    | zero => simp only [S, Finset.range_zero, Finset.sum_empty, P.haarProj_zero]; rw [show
        (0 : P.CameronMartinSpace) = (0 : ℝ) • 0 by ext; simp, P.toTimeLp_smul, zero_smul]
    | succ m ih =>
      rw [show S (m + 1) = S m + P.cameronMartinInner w (P.haarBasis m) • P.haarBasis m from
        Finset.sum_range_succ _ m, P.toTimeLp_add, ih, P.toTimeLp_smul,
        ← P.inner_toTimeLp w (P.haarBasis m), P.toTimeLp_haarBasis m, haarProj_def, haarProj_def,
        Finset.sum_range_succ]
  have hS_had (n : ℕ) : P.toTimeLp (P.hadamardProd (S n) k) =
      P.mulTimeLp (fun u ↦ k.dk (P.bInv u)) (P.haarProj n (P.toTimeLp w)) := by
    rw [P.toTimeLp_hadamardProd, hS_toLp]
  have hmul_tend : Tendsto (fun n ↦ P.mulTimeLp (fun u ↦ k.dk (P.bInv u))
      (P.haarProj n (P.toTimeLp w))) atTop (𝓝 (P.toTimeLp (P.hadamardProd w k))) := by
    rw [P.toTimeLp_hadamardProd]
    have ht := P.tendsto_haarTimeProj (P.toTimeLp w); simp_rw [← P.haarProj_def] at ht
    exact ((P.mulTimeLp (fun u ↦ k.dk (P.bInv u))).continuous.tendsto _).comp ht
  have hdrift : Tendsto (fun n ↦ P.cameronMartinInner (P.hadamardProd (S n) k)
      (CameronMartinSpace.driftElem P))
      atTop (𝓝 (P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P))) := by
    simp_rw [← P.inner_toTimeLp, hS_had]; exact hmul_tend.inner tendsto_const_nhds
  have hae_ps (n : ℕ) : ∀ᵐ ω ∂μW, P.pwzPartialSum w n (P.gaussianPath k (P.gbmpFromWiener ω)) =
      P.pwzIntegral (P.hadamardProd (S n) k) (P.gbmpFromWiener ω) := by
    have hpred : ∀ᵐ x ∂P.gbmpMeasure, (P.pwzPartialSum w n ∘ P.gaussianPath k) x =
        P.pwzIntegral (P.hadamardProd (S n) k) x := P.pwzPartialSum_gaussianPath_ae w k n
    rwa [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable
      (measurableSet_eq_fun ((P.measurable_pwzPartialSum w n).comp (P.measurable_gaussianPath k))
        (P.measurable_pwzIntegral (P.hadamardProd (S n) k)))] at hpred
  have hbv : BoundedVariationOn (fun u ↦ k.dk (P.bInv u)) (Icc 0 (P.b P.T)) :=
    ((eVariationOn.comp_le_of_monotoneOn k.dk P.bInv P.strictMonoOn_bInv.monotoneOn
      (fun _ hu ↦ P.bInv_mem_Icc hu)).trans_lt
        (lt_top_iff_ne_top.mpr ((isPiecewiseContBVOn_iff (P := P)).mp k.hdk).1)).ne
  have hae_wiener : ∀ᵐ ω ∂μW, P.HasPWZIntegral w (P.gaussianPath k (P.gbmpFromWiener ω)) := by
    filter_upwards [ae_all_iff.mpr hae_ps,
      ae_all_iff.mpr (fun n ↦ P.pwzIntegral_gbmpFromWiener_ae (P.hadamardProd (S n) k)),
      P.ae_tendsto_wienerIntegralL2_mulTimeLp_haarProj hbv (P.toTimeLp w)] with ω h1 h2 ⟨L, hL⟩
    refine P.hasPWZIntegral_iff.mpr
      ⟨L + P.cameronMartinInner (P.hadamardProd w k) (CameronMartinSpace.driftElem P), ?_⟩
    simp only [h1, h2, hS_had]; exact hL.add hdrift
  have hmeas : MeasurableSet {x : PathSpace P | P.HasPWZIntegral w (P.gaussianPath k x)} := by
    rw [show {x : PathSpace P | P.HasPWZIntegral w (P.gaussianPath k x)} = {x : PathSpace P |
      ∃ L : ℝ, Tendsto (fun n ↦ P.pwzPartialSum w n (P.gaussianPath k x)) atTop (𝓝 L)} from
      Set.ext fun _ ↦ P.hasPWZIntegral_iff]
    exact measurableSet_exists_tendsto fun n ↦
      (P.measurable_pwzPartialSum w n).comp (P.measurable_gaussianPath k)
  rwa [gbmpMeasure_def, ae_map_iff P.measurable_gbmpFromWiener.aemeasurable hmeas]

/-- Unconditional PWZ composition law `(w, \mathcal{Z}_k(x, ·))^~ = (w ⊙ k, x)^~` for
`μ`-almost every `x ∈ C_{a,b}[0, T]` (`\eqref{eq:Z-bsic-p}`, `main.tex` lines 438--446). -/
theorem pwzIntegral_gaussianPath_ae (w : P.CameronMartinSpace) (k : P.CameronMartinStar) :
    ∀ᵐ x ∂P.gbmpMeasure,
      P.pwzIntegral w (P.gaussianPath k x) = P.pwzIntegral (P.hadamardProd w k) x :=
  P.pwzIntegral_gaussianPath_ae_of_ae_hasPWZIntegral w k (P.ae_hasPWZIntegral_gaussianPath w k)

/-- Almost-everywhere convergence of the PWZ partial sums
`pwzPartialSum w n (\mathcal{Z}_k(x, ·))` to `(w ⊙ k, x)^~` (`\eqref{eq:Z-bsic-p}`, `main.tex`
lines 438--446). -/
theorem ae_tendsto_pwzPartialSum_gaussianPath (w : P.CameronMartinSpace)
    (k : P.CameronMartinStar) :
    ∀ᵐ x ∂P.gbmpMeasure,
      Tendsto (fun n ↦ P.pwzPartialSum w n (P.gaussianPath k x)) atTop
        (𝓝 (P.pwzIntegral (P.hadamardProd w k) x)) := by
  filter_upwards [P.ae_hasPWZIntegral_gaussianPath w k,
    P.pwzIntegral_gaussianPath_ae w k] with x hhas heq
  obtain ⟨L, hL⟩ := P.hasPWZIntegral_iff.mp hhas; rwa [← heq, P.pwzIntegral_eq_of_tendsto hL]

end GBMPParams

end Papers.arxiv_2104_06542
