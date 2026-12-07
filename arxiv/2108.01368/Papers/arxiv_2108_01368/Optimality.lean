/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajil Jalal, Marius Arvinte, Giannis Daras,
   Eric Price, Alexandros G. Dimakis, Jonathan I. Tamir, "Robust Compressed Sensing MRI with
   Deep Generative Priors", arXiv:2108.01368 (v2), https://arxiv.org/abs/2108.01368. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_01368.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Near-Optimality of Posterior Sampling Under Arbitrary Metrics

This module formalizes Theorem 3.4 (`\label{thm:optimal}`, Section 3, `main.tex:657-668`, proof in
Appendix B.2, `main.tex:1114-1132`) of Jalal et al. (`arXiv:2108.01368v2`):

* `posteriorSampling_nearOptimal_kernel`: For any prior `μ` on `ℝ^N`, any measurable forward
  operator `𝒜 : ℝ^N → ℝ^M`, and any measurable metric `d` on `ℝ^N`, if a (possibly randomized)
  recovery kernel `alg` using `y = 𝒜(x^*)` achieves `d(x^*, x') ≤ ε` with probability at least
  `1 - δ`, then posterior sampling `x̂ ~ μ(· | y)` achieves `d(x^*, x̂) ≤ 2ε` with probability at
  least `1 - 2δ`.
* `posteriorSampling_nearOptimal`: Specialization to deterministic recovery algorithms `x' = f(y)`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2108_01368

/-- Rewriting the joint probability of an event `E` under `μ ⊗ₘ (η ∘ₖ κ)` by conditioning on
`y ~ κ ∘ₘ μ` via the posterior kernel `κ†μ`. -/
private lemma joint_comp_apply_eq_posterior_lintegral {M N : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ]
    (𝒜 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (h𝒜 : Measurable 𝒜)
    (η : Kernel (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin N)))
    [IsMarkovKernel η]
    {E : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}
    (hE : MeasurableSet E) :
    (μ ⊗ₘ (η ∘ₖ Kernel.deterministic 𝒜 h𝒜)) E =
      ∫⁻ y, ∫⁻ x, η y (Prod.mk x ⁻¹' E)
        ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y)
        ∂(Kernel.deterministic 𝒜 h𝒜 ∘ₘ μ) := by
  set κ := Kernel.deterministic 𝒜 h𝒜
  have hg : Measurable fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M) =>
      η z.2 (Prod.mk z.1 ⁻¹' E) := by
    let η' : Kernel (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M))
        (EuclideanSpace ℝ (Fin N)) :=
      Kernel.prodMkLeft (EuclideanSpace ℝ (Fin N)) η
    have hE' : MeasurableSet
        {q : (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin M)) × EuclideanSpace ℝ (Fin N) |
          (q.1.1, q.2) ∈ E} :=
      (measurable_fst.fst.prodMk measurable_snd) hE
    simpa [η', Prod.mk, Set.preimage] using Kernel.measurable_kernel_prodMk_left (κ := η') hE'
  calc
    (μ ⊗ₘ (η ∘ₖ κ)) E
        = ∫⁻ x, (η ∘ₖ κ) x (Prod.mk x ⁻¹' E) ∂μ :=
      Measure.compProd_apply hE
    _ = ∫⁻ x, ∫⁻ y, η y (Prod.mk x ⁻¹' E) ∂(κ x) ∂μ := by
      refine lintegral_congr fun x => ?_
      exact Kernel.comp_apply' η κ x (measurable_prodMk_left hE)
    _ = ∫⁻ z, η z.2 (Prod.mk z.1 ⁻¹' E) ∂(μ ⊗ₘ κ) :=
      (Measure.lintegral_compProd hg).symm
    _ = ∫⁻ w, η w.1 (Prod.mk w.2 ⁻¹' E) ∂((μ ⊗ₘ κ).map Prod.swap) :=
      (lintegral_map (hg.comp measurable_swap) measurable_swap).symm
    _ = ∫⁻ w, η w.1 (Prod.mk w.2 ⁻¹' E) ∂((κ ∘ₘ μ) ⊗ₘ (κ†μ)) := by
      rw [compProd_posterior_eq_map_swap]
    _ = ∫⁻ y, ∫⁻ x, η y (Prod.mk x ⁻¹' E) ∂((κ†μ) y) ∂(κ ∘ₘ μ) :=
      Measure.lintegral_compProd (hg.comp measurable_swap)

/-- Jensen's inequality `(∫⁻ p, ϕ p ∂ν) ^ 2 ≤ ∫⁻ p, (ϕ p) ^ 2 ∂ν` for a measurable `[0, 1]`-valued
function `ϕ` on a probability space `(Ω, ν)`. -/
private lemma sq_lintegral_le_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    {ϕ : Ω → ℝ≥0∞} (hϕ : Measurable ϕ) (hϕ_le : ∀ p, ϕ p ≤ 1) :
    (∫⁻ p, ϕ p ∂ν) ^ 2 ≤ ∫⁻ p, (ϕ p) ^ 2 ∂ν := by
  let f : Ω → ℝ := fun p => (ϕ p).toReal
  have hf_meas : Measurable f := hϕ.ennreal_toReal
  have hf_nonneg : ∀ p, 0 ≤ f p := fun _ => ENNReal.toReal_nonneg
  have hf_le_one : ∀ p, f p ≤ 1 := fun p => by
    simpa [f] using ENNReal.toReal_mono ENNReal.one_ne_top (hϕ_le p)
  have hofReal_f : ∀ p, ENNReal.ofReal (f p) = ϕ p := fun p =>
    ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hϕ_le p))
  have hf_int : Integrable f ν := by
    refine Integrable.of_bound hf_meas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hf_nonneg p)]
    exact hf_le_one p
  have hf2_int : Integrable (fun p => f p ^ 2) ν := by
    refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hf_nonneg p, hf_le_one p]
  set c : ℝ := ∫ p, f p ∂ν
  have hc_nonneg : 0 ≤ c := integral_nonneg hf_nonneg
  have hvar_nonneg : 0 ≤ ∫ p, (f p - c) ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have hvar_expand :
      ∫ p, (f p - c) ^ 2 ∂ν = (∫ p, f p ^ 2 ∂ν) - c ^ 2 := by
    have h1 : (fun p => (f p - c) ^ 2) = fun p => f p ^ 2 - (2 * c * f p - c ^ 2) := by
      ext p; ring
    have hsub_int : Integrable (fun p => 2 * c * f p - c ^ 2) ν :=
      (hf_int.const_mul (2 * c)).sub (integrable_const (c ^ 2))
    rw [h1, integral_sub hf2_int hsub_int,
      integral_sub (hf_int.const_mul (2 * c)) (integrable_const (c ^ 2)),
      integral_const_mul, integral_const]
    simp [c, probReal_univ]
    ring
  have hreal_sq : c ^ 2 ≤ ∫ p, f p ^ 2 ∂ν := by linarith
  have hlint1 : ∫⁻ p, ϕ p ∂ν = ENNReal.ofReal c := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg)]
    simp_rw [hofReal_f]
  have hlint2 : ∫⁻ p, (ϕ p) ^ 2 ∂ν = ENNReal.ofReal (∫ p, f p ^ 2 ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf2_int
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun p => ?_
    rw [ENNReal.ofReal_pow (hf_nonneg p) 2, hofReal_f]
  rw [hlint1, hlint2, ← ENNReal.ofReal_pow hc_nonneg 2]
  exact ENNReal.ofReal_le_ofReal hreal_sq

/-- Theorem 3.4 (`\label{thm:optimal}`, Section 3, `main.tex:657-668`, proof in Appendix B.2,
`main.tex:1114-1132`), general randomized-algorithm form: for any prior `μ` on `ℝ^N`, any
measurable forward operator `𝒜 : ℝ^N → ℝ^M`, and any measurable metric `d` on `ℝ^N`, if a
Markov kernel `alg` mapping measurements `y = 𝒜(x^*)` to estimates `x'` satisfies
`Pr[d(x^*, x') ≤ ε] ≥ 1 - δ`, then posterior sampling `x̂ ~ μ(· | y)` satisfies
`Pr[d(x^*, x̂) ≤ 2ε] ≥ 1 - 2δ`. -/
theorem posteriorSampling_nearOptimal_kernel {M N : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ]
    (𝒜 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (h𝒜 : Measurable 𝒜)
    (d : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (hd_meas : Measurable (Function.uncurry d))
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (alg : Kernel (EuclideanSpace ℝ (Fin M)) (EuclideanSpace ℝ (Fin N)))
    [IsMarkovKernel alg]
    {ε δ : ℝ}
    (halg : ENNReal.ofReal (1 - δ) ≤
      (μ ⊗ₘ (alg ∘ₖ Kernel.deterministic 𝒜 h𝒜))
        {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | d p.1 p.2 ≤ ε}) :
    ENNReal.ofReal (1 - 2 * δ) ≤
      (μ ⊗ₘ ((Kernel.deterministic 𝒜 h𝒜)†μ ∘ₖ Kernel.deterministic 𝒜 h𝒜))
        {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | d p.1 p.2 ≤ 2 * ε} := by
  by_cases hδ : 1 < δ
  · have hneg : 1 - 2 * δ ≤ 0 := by linarith
    rw [ENNReal.ofReal_of_nonpos hneg]
    exact zero_le
  · push Not at hδ
    set κ := Kernel.deterministic 𝒜 h𝒜
    let E₁ : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      {p | d p.1 p.2 ≤ ε}
    let E₂ : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
      {p | d p.1 p.2 ≤ 2 * ε}
    have hE₁ : MeasurableSet E₁ := hd_meas measurableSet_Iic
    have hE₂ : MeasurableSet E₂ := hd_meas measurableSet_Iic
    let ϕ : EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin N) → ℝ≥0∞ :=
      fun p => ((κ†μ) p.1) {x | d x p.2 ≤ ε}
    have hϕ_meas : Measurable ϕ := by
      let postR : Kernel (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin N))
          (EuclideanSpace ℝ (Fin N)) :=
        Kernel.prodMkRight (EuclideanSpace ℝ (Fin N)) (κ†μ)
      have hS : MeasurableSet
          {q : (EuclideanSpace ℝ (Fin M) × EuclideanSpace ℝ (Fin N)) × EuclideanSpace ℝ (Fin N) |
            (q.2, q.1.2) ∈ E₁} :=
        (measurable_snd.prodMk measurable_fst.snd) hE₁
      simpa [ϕ, postR, E₁, Prod.mk, Set.preimage] using
        Kernel.measurable_kernel_prodMk_left (κ := postR) hS
    have hϕ_le : ∀ p, ϕ p ≤ 1 := fun p => prob_le_one
    have h_alg_eq :
        (μ ⊗ₘ (alg ∘ₖ κ)) E₁ = ∫⁻ p, ϕ p ∂((κ ∘ₘ μ) ⊗ₘ alg) := by
      rw [joint_comp_apply_eq_posterior_lintegral μ 𝒜 h𝒜 alg hE₁,
        Measure.lintegral_compProd hϕ_meas]
      refine lintegral_congr fun y => ?_
      have hswap :
          ∫⁻ x, alg y (Prod.mk x ⁻¹' E₁) ∂((κ†μ) y) =
            ∫⁻ x', ϕ (y, x') ∂(alg y) := by
        have h1 :
            ∀ x, alg y (Prod.mk x ⁻¹' E₁) = ∫⁻ x', E₁.indicator 1 (x, x') ∂(alg y) := fun x =>
          (lintegral_indicator_one (measurable_prodMk_left hE₁)).symm
        have h2 :
            ∀ x', ϕ (y, x') = ∫⁻ x, E₁.indicator 1 (x, x') ∂((κ†μ) y) := fun x' => by
          dsimp only [ϕ]
          have hpre : ((fun x => (x, x')) ⁻¹' E₁) = {x | d x x' ≤ ε} := rfl
          rw [← hpre]
          exact (lintegral_indicator_one (measurable_prodMk_right hE₁)).symm
        simp_rw [h1, h2]
        exact lintegral_lintegral_swap
          (measurable_indicator_const_iff 1 |>.mpr hE₁).aemeasurable
      exact hswap
    have h_post_bound :
        ∫⁻ p, (ϕ p) ^ 2 ∂((κ ∘ₘ μ) ⊗ₘ alg) ≤ (μ ⊗ₘ ((κ†μ) ∘ₖ κ)) E₂ := by
      rw [Measure.lintegral_compProd (hϕ_meas.pow_const 2)]
      change ∫⁻ y, ∫⁻ x', (ϕ (y, x')) ^ 2 ∂(alg y) ∂(Kernel.deterministic 𝒜 h𝒜 ∘ₘ μ) ≤
        (μ ⊗ₘ ((Kernel.deterministic 𝒜 h𝒜)†μ ∘ₖ Kernel.deterministic 𝒜 h𝒜)) E₂
      rw [joint_comp_apply_eq_posterior_lintegral μ 𝒜 h𝒜
        ((Kernel.deterministic 𝒜 h𝒜)†μ) hE₂]
      refine lintegral_mono fun y => ?_
      have h_inner (x' : EuclideanSpace ℝ (Fin N)) :
          (ϕ (y, x')) ^ 2 ≤
            ∫⁻ x, (((Kernel.deterministic 𝒜 h𝒜)†μ) y) (Prod.mk x ⁻¹' E₂)
              ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y) := by
        have hsub : {x | d x x' ≤ ε} ×ˢ {x2 | d x2 x' ≤ ε} ⊆ E₂ := by
          rintro ⟨x, x2⟩ ⟨hx, hx2⟩
          change d x x2 ≤ 2 * ε
          have h1 : d x x' ≤ ε := hx
          have h2 : d x' x2 ≤ ε := by rw [hd_symm]; exact hx2
          linarith [hd_triangle x x' x2]
        calc
          (ϕ (y, x')) ^ 2
              = (((Kernel.deterministic 𝒜 h𝒜)†μ) y) {x | d x x' ≤ ε} *
                  (((Kernel.deterministic 𝒜 h𝒜)†μ) y) {x | d x x' ≤ ε} := sq _
          _ = ((((Kernel.deterministic 𝒜 h𝒜)†μ) y).prod (((Kernel.deterministic 𝒜 h𝒜)†μ) y))
                ({x | d x x' ≤ ε} ×ˢ {x2 | d x2 x' ≤ ε}) :=
            (Measure.prod_prod _ _).symm
          _ ≤ ((((Kernel.deterministic 𝒜 h𝒜)†μ) y).prod (((Kernel.deterministic 𝒜 h𝒜)†μ) y)) E₂ :=
            measure_mono hsub
          _ = ∫⁻ x, (((Kernel.deterministic 𝒜 h𝒜)†μ) y) (Prod.mk x ⁻¹' E₂)
                ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y) :=
            Measure.prod_apply hE₂
      calc
        ∫⁻ x', (ϕ (y, x')) ^ 2 ∂(alg y)
            ≤ ∫⁻ _x', (∫⁻ x, (((Kernel.deterministic 𝒜 h𝒜)†μ) y) (Prod.mk x ⁻¹' E₂)
                ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y)) ∂(alg y) :=
          lintegral_mono h_inner
        _ = (∫⁻ x, (((Kernel.deterministic 𝒜 h𝒜)†μ) y) (Prod.mk x ⁻¹' E₂)
              ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y)) * (alg y) univ :=
          lintegral_const _
        _ = ∫⁻ x, (((Kernel.deterministic 𝒜 h𝒜)†μ) y) (Prod.mk x ⁻¹' E₂)
              ∂(((Kernel.deterministic 𝒜 h𝒜)†μ) y) := by simp
    have h_jensen :
        (∫⁻ p, ϕ p ∂((κ ∘ₘ μ) ⊗ₘ alg)) ^ 2 ≤ ∫⁻ p, (ϕ p) ^ 2 ∂((κ ∘ₘ μ) ⊗ₘ alg) :=
      sq_lintegral_le_lintegral_sq ((κ ∘ₘ μ) ⊗ₘ alg) hϕ_meas hϕ_le
    have h_sq_bound :
        ENNReal.ofReal ((1 - δ) ^ 2) ≤ (μ ⊗ₘ ((κ†μ) ∘ₖ κ)) E₂ := by
      rw [ENNReal.ofReal_pow (sub_nonneg.mpr hδ) 2]
      calc
        (ENNReal.ofReal (1 - δ)) ^ 2
            ≤ (∫⁻ p, ϕ p ∂((κ ∘ₘ μ) ⊗ₘ alg)) ^ 2 := by
          gcongr
          rw [← h_alg_eq]
          exact halg
        _ ≤ ∫⁻ p, (ϕ p) ^ 2 ∂((κ ∘ₘ μ) ⊗ₘ alg) := h_jensen
        _ ≤ (μ ⊗ₘ ((κ†μ) ∘ₖ κ)) E₂ := h_post_bound
    have h_quad : 1 - 2 * δ ≤ (1 - δ) ^ 2 := by nlinarith [sq_nonneg δ]
    exact le_trans (ENNReal.ofReal_le_ofReal h_quad) h_sq_bound

/-- Theorem 3.4 (`\label{thm:optimal}`, Section 3, `main.tex:657-668`), deterministic-algorithm
corollary: if a measurable estimator `f : ℝ^M → ℝ^N` satisfies `Pr_{x^* ~ μ}[d(x^*, f(𝒜(x^*))) ≤ ε]
≥ 1 - δ`, then posterior sampling `x̂ ~ μ(· | 𝒜(x^*))` satisfies `Pr[d(x^*, x̂) ≤ 2ε] ≥ 1 - 2δ`. -/
theorem posteriorSampling_nearOptimal {M N : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin N))) [IsProbabilityMeasure μ]
    (𝒜 : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (h𝒜 : Measurable 𝒜)
    (d : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) → ℝ)
    (hd_meas : Measurable (Function.uncurry d))
    (hd_symm : ∀ x y, d x y = d y x)
    (hd_triangle : ∀ x y z, d x z ≤ d x y + d y z)
    (f : EuclideanSpace ℝ (Fin M) → EuclideanSpace ℝ (Fin N)) (hf : Measurable f)
    {ε δ : ℝ}
    (hf_acc : ENNReal.ofReal (1 - δ) ≤ μ {x | d x (f (𝒜 x)) ≤ ε}) :
    ENNReal.ofReal (1 - 2 * δ) ≤
      (μ ⊗ₘ ((Kernel.deterministic 𝒜 h𝒜)†μ ∘ₖ Kernel.deterministic 𝒜 h𝒜))
        {p : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) | d p.1 p.2 ≤ 2 * ε} := by
  let E₁ : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) := {p | d p.1 p.2 ≤ ε}
  have hE₁ : MeasurableSet E₁ := hd_meas measurableSet_Iic
  have hdet :
      (μ ⊗ₘ (Kernel.deterministic f hf ∘ₖ Kernel.deterministic 𝒜 h𝒜)) E₁ =
        μ {x | d x (f (𝒜 x)) ≤ ε} := by
    rw [Measure.compProd_apply hE₁]
    have hker (x : EuclideanSpace ℝ (Fin N)) :
        (Kernel.deterministic f hf ∘ₖ Kernel.deterministic 𝒜 h𝒜) x (Prod.mk x ⁻¹' E₁) =
          ({x | d x (f (𝒜 x)) ≤ ε}).indicator 1 x := by
      rw [Kernel.comp_apply' _ _ _ (measurable_prodMk_left hE₁),
        Kernel.deterministic_apply,
        lintegral_dirac' _
          ((Kernel.deterministic f hf).measurable_coe (measurable_prodMk_left hE₁)),
        Kernel.deterministic_apply' _ _ (measurable_prodMk_left hE₁)]
      rfl
    simp_rw [hker]
    exact lintegral_indicator_one
      ((hd_meas.comp (measurable_id.prodMk (hf.comp h𝒜))) measurableSet_Iic)
  exact posteriorSampling_nearOptimal_kernel μ 𝒜 h𝒜 d hd_meas hd_symm hd_triangle
    (Kernel.deterministic f hf) (hdet.symm ▸ hf_acc)

end Papers.arxiv_2108_01368
