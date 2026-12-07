/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Steinke, "Inequalities for
   $\mathrm{BV}^{\mathbb{A}} $-Functions", arXiv:2112.06019 (v1),
   https://arxiv.org/abs/2112.06019. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2112_06019.Defs

import PaperLib.Geometry.MeasureTheory.EssentialBoundary
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Counterexample Witnesses for Mathematical Errata in `arXiv:2112.06019`

This module formalizes unconditional witnesses (proved strictly under standard Lean axioms
`propext`, `Classical.choice`, `Quot.sound`) for all three statement discrepancies / constant
refinements documented in `README.md` (`## Formalization Notes`) for
Pascal Steinke's *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019v1`):

1. **Erratum 1 (Corollary 3, line 388, outer-normal jump
   sign)**: when $\nu = \mathrm{outerNormal}(\Omega)$ is the unit **outer** normal of $\Omega$
   (line 384), Gauss--Green gives $\mathbb{A}(\mathbf{1}_\Omega u) = (\mathbb{A} u)\llcorner\Omega
   - (\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^{d-1}\llcorner\partial\Omega$ (with `-`,
   not `+`), whereas the total variations add. Witness on $d = 1$, $\Omega = (-1, 1)$,
   $\mathbb{A} = \nabla$, $u \equiv 1$: `erratum1_extension_by_zero_outerNormal_sign`.
2. **Erratum 2 (Remark 7 & Theorem 8, lines 680 and 719, boundary containment)**:
   requiring only $\Gamma \subseteq \partial\omega \cap \overline{\Omega}$ (rather than
   $\Gamma \subseteq \partial(\Omega \cap \omega)$) allows $\Gamma$ to be disjoint from
   $\overline{\Omega \cap \omega}$, making the $\Omega \cap \omega$-trace restricted to $\Gamma$
   vanish identically and falsifying the trace Poincaré inequality. Witness on $d = 1$,
   $\Omega = (-2, 2)$, $\omega = (-3, -2) \cup (1, 2)$, $\Gamma = \{-2\}$:
   `erratum2_trace_poincare_insufficient_boundary_assumption`.
3. **Refinement 3 (Theorem 11, lines 902--918, generic constant
   across aligned lines)**: interpreting both occurrences of $C > 0$ in the two-step display as the
   same literal real number fails whenever $\|\mathbb{A}\| > 1$; the second inequality requires
   $C_2 = C_1 \max(1, \|\mathbb{A}\|)$. Witness on $d = 1$, $\Omega = (-1, 1)$,
   $\mathbb{A} = 2\nabla$, $u \equiv 1$: `erratum3_sobolev_trace_same_constant_counterexample`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE OperatorBV
open scoped BoundedContinuousFunction Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section ErratumHelpers

private theorem isFiniteMeasure_frontier_of_isBoundedLipschitzDomain {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsFiniteMeasure ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) :=
  hΩ.isLipschitzHypersurface_frontier.isFiniteMeasure_restrict_of_isBounded
    ((isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset frontier_subset_closure)

private theorem frontier_restrict_eq_reducedBoundary_restrict {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
    ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (TauCeti.reducedBoundary volume ⊤ (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  simpa only [euclideanSurfaceMeasure_def] using
    hΩ.euclideanSurfaceMeasure_eq_restrict_reducedBoundary

private theorem outerNormalBorel_ae_eq_outerNormal_frontier {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.outerNormalBorel volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) =ᵐ[
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))]
    TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
      (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [frontier_restrict_eq_reducedBoundary_restrict hΩ]
  exact (ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability).mono fun x hx ↦
    TauCeti.outerNormalBorel_of_mem hx

private theorem norm_outerNormal_ae_eq_one_frontier {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ x ∂(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))),
      ‖TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) x‖ = 1 := by
  rw [frontier_restrict_eq_reducedBoundary_restrict hΩ]
  exact (ae_restrict_mem TauCeti.measurableSet_reducedBoundary_measurability).mono fun x hx ↦
    TauCeti.norm_outerNormal hx

private theorem integrable_symbol_outerNormal_frontier {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {g : EuclideanSpace ℝ (Fin d) → V}
    (hg : Integrable g ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    Integrable
      (fun x ↦ A (TauCeti.outerNormal volume (⊤ : Opens (EuclideanSpace ℝ (Fin d)))
        (Ω : Set (EuclideanSpace ℝ (Fin d))) x) (g x))
      ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
        (frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
  let νB : E → E := TauCeti.outerNormalBorel volume (⊤ : Opens E) (Ω : Set E)
  let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
  have hmeasB : AEStronglyMeasurable (fun x ↦ A (νB x) (g x)) σ := by
    have hcont : Continuous (fun p : E × V ↦ A p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp ((A.continuous.comp continuous_fst).prodMk
        continuous_snd)
    exact hcont.comp_aestronglyMeasurable
      (TauCeti.measurable_outerNormalBorel.aestronglyMeasurable.prodMk hg.aestronglyMeasurable)
  have hae : (fun x ↦ A (νB x) (g x)) =ᵐ[σ] (fun x ↦ A (ν x) (g x)) :=
    (outerNormalBorel_ae_eq_outerNormal_frontier hΩ).mono fun x hx ↦ by
      dsimp only [νB, ν]; rw [hx]
  refine (hg.norm.const_mul ‖A‖).mono' (hmeasB.congr hae) ?_
  filter_upwards [norm_outerNormal_ae_eq_one_frontier hΩ] with x hx
  calc ‖A (ν x) (g x)‖
      ≤ ‖A (ν x)‖ * ‖g x‖ := (A (ν x)).le_opNorm (g x)
    _ ≤ (‖A‖ * ‖ν x‖) * ‖g x‖ :=
        mul_le_mul_of_nonneg_right (A.le_opNorm (ν x)) (norm_nonneg (g x))
    _ = ‖A‖ * ‖g x‖ := by rw [hx, mul_one]

/-- Scaling the gradient symbol by a nonzero scalar preserves $\mathbb{C}$-ellipticity. -/
theorem smul_gradVecSymbol_isCElliptic {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {c : ℝ} (hc : c ≠ 0) :
    IsCEllipticSymbol (c • gradVecSymbol E) := by
  rw [isCEllipticSymbol_iff]
  intro ξ hξ
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv1 : complexSymbol (gradVecSymbol E) ξ (c • v) = 0 := by
    have heq : complexSymbol (c • gradVecSymbol E) ξ v =
        complexSymbol (gradVecSymbol E) ξ (c • v) := by
      ext
      · simp [complexSymbol_apply_re, gradVecSymbol_apply]
        module
      · simp [complexSymbol_apply_im, gradVecSymbol_apply]
    rw [← heq, hv]
  have hcv := (injective_iff_map_eq_zero _).1
    ((isCEllipticSymbol_iff _).mp (isCEllipticSymbol_gradVecSymbol E) ξ hξ) (c • v) hv1
  exact (smul_eq_zero.mp hcv).resolve_left hc

/-- Every constant scalar field on a bounded open set belongs to $\mathrm{BV}^{\mathbb{A}}$. -/
theorem memBVA_const_bounded {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hbΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (a : ℝ) :
    MemBVA A volume Ω (fun _ ↦ a) := by
  refine memBVA_iff.mpr ⟨integrableOn_const hbΩ.measure_lt_top.ne, ?_⟩
  rw [aTotalVariationOn_eq_zero_of_contDiffOn contDiffOn_const
    fun x _ ↦ firstOrderApply_const A a x]
  exact ENNReal.zero_lt_top

private lemma aTotalVariationOn_const_zero {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (ℝ →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (a : ℝ) :
    aTotalVariationOn A volume Ω (fun _ ↦ a) = 0 :=
  aTotalVariationOn_eq_zero_of_contDiffOn contDiffOn_const fun x _ ↦ firstOrderApply_const A a x

private lemma unitBall1D_jump_integral_eq_vol :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let A := gradVecSymbol E
    let σ : Measure E := (μHE[1 - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    let m_jump : VectorMeasure E E := σ.withDensityᵥ (fun x ↦ A (ν x) (1 : ℝ))
    HasADerivMeasure A volume (⊤ : Opens E) ((Ω : Set E).indicator (fun _ ↦ (1 : ℝ)))
      (aDerivMeasure A volume Ω (fun _ ↦ (1 : ℝ)) - m_jump) ∧
    ∃ φ : 𝓓((⊤ : Opens E), E),
      ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x,
        firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ = volume.real (Ω : Set E) ∧
      ∫ᵛ x, φ x ∂[innerSL ℝ; m_jump] = volume.real (Ω : Set E) := by
  intro E Ω A σ ν m_jump
  have hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) :=
    isBoundedLipschitzDomain_ball one_pos 0 one_pos
  have _ : IsFiniteMeasure σ := isFiniteMeasure_frontier_of_isBoundedLipschitzDomain hΩ
  obtain ⟨χ, hχ1, _⟩ := TestFunction.exists_eventually_eq_one
    (Ω := (⊤ : Opens E)) (n := (⊤ : ℕ∞)) (isCompact_closedBall (0 : E) 1) (subset_univ _)
  have hsub_int : Metric.closedBall (0 : E) 1 ⊆ interior {x : E | χ x = 1} :=
    subset_interior_iff_mem_nhdsSet.mpr hχ1
  have hχ_cb {x : E} (hx : x ∈ Metric.closedBall (0 : E) 1) : χ x = 1 :=
    interior_subset (hsub_int hx)
  have hind_eq : (Ω : Set E).indicator (χ : E → ℝ) = (Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ (Ω : Set E)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hχ_cb (ball_subset_closedBall hx)]
    · simp [hx]
  have hAχ_Ω {x : E} (hx : x ∈ (Ω : Set E)) : firstOrderApply A (χ : E → ℝ) x = 0 := by
    have hev : (χ : E → ℝ) =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨interior {y : E | χ y = 1},
          isOpen_interior.mem_nhds (hsub_int (ball_subset_closedBall hx)),
          fun y hy ↦ interior_subset hy⟩
    have hfd : fderiv ℝ (χ : E → ℝ) x = 0 := by
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [firstOrderApply_def, hfd]
  have hχ_c1 : ContDiff ℝ (1 : ℕ∞) (χ : E → ℝ) := χ.contDiff.of_le (by simp)
  have hAχ_cont : Continuous (firstOrderApply A (χ : E → ℝ)) := by
    have hfd := hχ_c1.continuous_fderiv one_ne_zero
    simp_rw [funext (firstOrderApply_def A (χ : E → ℝ))]; fun_prop
  have hAχ_int : Integrable (firstOrderApply A (χ : E → ℝ)) (volume.restrict (Ω : Set E)) :=
    (hAχ_cont.integrable_of_hasCompactSupport
      (hasCompactSupport_firstOrderApply A χ.hasCompactSupport)).integrableOn
  have hm_int_zero :
      (volume.restrict (Ω : Set E)).withDensityᵥ (firstOrderApply A (χ : E → ℝ)) = 0 := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [withDensityᵥ_apply hAχ_int hs, zero_apply]
    exact (setIntegral_congr_ae hs
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx _ ↦ hAχ_Ω hx)).trans (by simp)
  have hj1_int : Integrable (fun x ↦ A (ν x) (χ x)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ
      (Integrable.of_bound χ.continuous.aestronglyMeasurable ‖(χ : E →ᵇ ℝ)‖
        (.of_forall fun x ↦ (χ : E →ᵇ ℝ).norm_coe_le_norm x))
  have hj2_int : Integrable (fun x ↦ A (ν x) (1 : ℝ)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ (integrable_const _)
  have hm_jump_eq : σ.withDensityᵥ (fun x ↦ A (ν x) (χ x)) = m_jump := by
    refine VectorMeasure.ext fun s hs ↦ ?_
    rw [withDensityᵥ_apply hj1_int hs, withDensityᵥ_apply hj2_int hs]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [ae_restrict_mem isClosed_frontier.measurableSet] with x hx _
    have hfr_cb : frontier (Ω : Set E) ⊆ Metric.closedBall (0 : E) 1 :=
      frontier_subset_closure.trans (by
        change closure (Metric.ball (0 : E) 1) ⊆ _
        rw [closure_ball (0 : E) one_ne_zero])
    rw [hχ_cb (hfr_cb hx)]
  have hgg := hasADerivMeasure_top_indicator_testFunction A hΩ χ
  dsimp only at hgg
  rw [hind_eq, hm_int_zero, hm_jump_eq, ← aDerivMeasure_const (μ := volume) A Ω (1 : ℝ)] at hgg
  let φ : 𝓓((⊤ : Opens E), E) :=
    ⟨fun x ↦ χ x • x, χ.contDiff.smul contDiff_id, χ.hasCompactSupport.smul_right, subset_univ _⟩
  have hAadj_Ω {x : E} (hx : x ∈ (Ω : Set E)) :
      ⟪(1 : ℝ), firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ = 1 := by
    have hev : (φ : E → E) =ᶠ[𝓝 x] id :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨interior {y : E | χ y = 1},
          isOpen_interior.mem_nhds (hsub_int (ball_subset_closedBall hx)),
          fun y hy ↦ by
            have h1 : χ y = 1 := interior_subset hy
            change χ y • y = y
            rw [h1, one_smul]⟩
    have hfd : fderiv ℝ (φ : E → E) x = ContinuousLinearMap.id ℝ E := by
      rw [hev.fderiv_eq, fderiv_id]
    let b := stdOrthonormalBasis ℝ E
    have hfin1 : Module.finrank ℝ E = 1 := finrank_euclideanSpace_fin
    rw [real_inner_comm, firstOrderApply_def, hfd, sum_inner]
    have hterm (i : Fin (Module.finrank ℝ E)) :
        ⟪adjointSymbolCLM A (b i) (ContinuousLinearMap.id ℝ E (b i)), (1 : ℝ)⟫_ℝ = 1 := by
      rw [ContinuousLinearMap.id_apply, adjointSymbolCLM_apply, inner_adjointSymbol_left,
        gradVecSymbol_apply, one_smul, real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]
    exact (Finset.sum_congr rfl fun i _ ↦ hterm i).trans (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hfin1, one_smul])
  have hint_lhs : ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x,
      firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ = volume.real (Ω : Set E) := by
    have hfn (x : E) : ⟪(Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x,
        firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ =
        (Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x := by
      by_cases hx : x ∈ (Ω : Set E)
      · rw [Set.indicator_of_mem hx, hAadj_Ω hx]
      · simp [hx]
    rw [integral_congr_ae (.of_forall hfn), integral_indicator Ω.isOpen.measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
  have htest :=
    ((hasADerivMeasure_iff_testFunction (A := A) (μ := volume) (Ω := (⊤ : Opens E))).mp hgg).2.2 φ
  rw [aDerivMeasure_const A Ω (1 : ℝ), zero_sub] at htest
  change ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x,
      firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ =
    -∫ᵛ x, φ x ∂[innerSL ℝ; -m_jump] at htest
  rw [VectorMeasure.integral_neg_vectorMeasure, neg_neg, hint_lhs] at htest
  exact ⟨hgg, φ, hint_lhs, htest.symm⟩

end ErratumHelpers

section Erratum1

/-- **Erratum 1 (Corollary 3, line 388, outer-normal jump
sign)**: with $\nu = \mathrm{outerNormal}(\Omega)$ the unit **outer** normal (line 384), extending
$u \equiv 1$ on $\Omega = (-1, 1) \subset \mathbb{R}^1$ by zero across $\partial\Omega = \{-1, 1\}$
for $\mathbb{A} = \nabla$ produces distributional derivative measure
$(\mathbb{A} u)\llcorner\Omega - (\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^0
\llcorner\partial\Omega = -(\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^0
\llcorner\partial\Omega$, and strictly falsifies the literal `+` formula printed in line 388. -/
theorem erratum1_extension_by_zero_outerNormal_sign :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let A := gradVecSymbol E
    let σ : Measure E := (μHE[1 - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    let m_jump : VectorMeasure E E := σ.withDensityᵥ (fun x ↦ A (ν x) (1 : ℝ))
    IsCEllipticSymbol A ∧
    MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) ∧
    MemBVA A volume Ω (fun _ ↦ (1 : ℝ)) ∧
    aDerivMeasure A volume Ω (fun _ ↦ (1 : ℝ)) = 0 ∧
    HasADerivMeasure A volume (⊤ : Opens E) ((Ω : Set E).indicator (fun _ ↦ (1 : ℝ)))
      (aDerivMeasure A volume Ω (fun _ ↦ (1 : ℝ)) - m_jump) ∧
    ¬ HasADerivMeasure A volume (⊤ : Opens E) ((Ω : Set E).indicator (fun _ ↦ (1 : ℝ)))
      (aDerivMeasure A volume Ω (fun _ ↦ (1 : ℝ)) + m_jump) := by
  intro E Ω A σ ν m_jump
  obtain ⟨hgg, φ, hint_lhs, hint_jump⟩ := unitBall1D_jump_integral_eq_vol
  have hvol_pos : 0 < volume.real (Ω : Set E) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
      measure_ball_lt_top.ne
  refine ⟨isCEllipticSymbol_gradVecSymbol E,
    isBoundedLipschitzDomain_ball one_pos 0 one_pos,
    memBVA_const_bounded isBounded_ball A 1,
    aDerivMeasure_const A Ω 1, hgg, fun hplus ↦ ?_⟩
  have ht :=
    ((hasADerivMeasure_iff_testFunction (A := A) (μ := volume) (Ω := (⊤ : Opens E))).mp hplus).2.2 φ
  rw [aDerivMeasure_const A Ω 1, zero_add] at ht
  change ∫ x : E, ⟪(Ω : Set E).indicator (fun _ ↦ (1 : ℝ)) x,
      firstOrderApply (adjointSymbolCLM A) (φ : E → E) x⟫_ℝ =
    -∫ᵛ x, φ x ∂[innerSL ℝ; m_jump] at ht
  rw [hint_lhs, hint_jump] at ht
  linarith

end Erratum1

section Erratum2

/-- **Erratum 2 (Remark 7 and Theorem 8, lines 680 and 719)**: the paper's printed boundary
assumption $\Gamma \subseteq \partial\omega \cap \overline{\Omega}$ is strictly weaker than
$\Gamma \subseteq \partial(\Omega \cap \omega)$ and permits $\Gamma$ to be disjoint from
$\overline{\Omega \cap \omega}$. On $d = 1$ with $\Omega = (-2, 2)$,
$\omega = (-3, -2) \cup (1, 2)$, and $\Gamma = \{-2\}$, every standing assumption holds, yet
$\Gamma \cap \overline{\Omega \cap \omega} = \emptyset$, the trace of any function from
$\Omega \cap \omega$ restricted to $\Gamma$ sees the zero measure
$\mathcal{H}^0\llcorner(\partial(\Omega \cap \omega) \cap \Gamma) = 0$, and the constant function
$u \equiv 1$ violates the zero-trace Poincaré bound
$\|u - 0\|_{L^1(\Omega)} \le C |\nabla u|(\Omega)$. -/
theorem erratum2_trace_poincare_insufficient_boundary_assumption :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let Ω : Opens E := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
    let ω : Opens E :=
      ⟨Metric.ball ((-5 / 2 : ℝ) • e₀) (1 / 2) ∪ Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2),
        Metric.isOpen_ball.union Metric.isOpen_ball⟩
    let Γ : Set E := {x : E | ⟪e₀, x⟫_ℝ = -2}
    MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) ∧
    IsConnected (Ω : Set E) ∧
    (Ω ⊓ ω : Set E).Nonempty ∧
    MeasureTheory.IsBoundedLipschitzDomain (Ω ⊓ ω : Set E) ∧
    IsLipschitzHypersurface Γ ∧
    Γ.Nonempty ∧
    Γ ⊆ frontier (ω : Set E) ∩ closure (Ω : Set E) ∧
    Disjoint Γ (closure (Ω ⊓ ω : Set E)) ∧
    ¬ Γ ⊆ frontier (Ω ⊓ ω : Set E) ∧
    ((μHE[1 - 1] : Measure E).restrict (frontier (Ω ⊓ ω : Set E))).restrict Γ = 0 ∧
    (let A := gradVecSymbol E
     let u : BVAOn A Ω := BVA.ofFunction (fun _ ↦ (1 : ℝ)) (memBVA_const_bounded isBounded_ball A 1)
     aTotalVariationOn A volume Ω (u : E → ℝ) = 0 ∧
     ∀ C : ℝ, ¬ (‖u.toLp - 0‖ ≤ C * (aTotalVariationOn A volume Ω (u : E → ℝ)).toReal)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let Ω : Opens E := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩
  let ω : Opens E :=
    ⟨Metric.ball ((-5 / 2 : ℝ) • e₀) (1 / 2) ∪ Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2),
      Metric.isOpen_ball.union Metric.isOpen_ball⟩
  let Γ : Set E := {x : E | ⟪e₀, x⟫_ℝ = -2}
  have hnorm_fin1 (x : E) : ‖x‖ = |x.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have he₀_norm : ‖e₀‖ = 1 := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0
  have he₀_zero : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have hinner_e0 (x : E) : ⟪e₀, x⟫_ℝ = x.ofLp 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one]
    simp [he₀_zero]
  have hball_iff (c r : ℝ) (x : E) : x ∈ Metric.ball (c • e₀) r ↔ |x.ofLp 0 - c| < r := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm_fin1]
    have h0 : (x - c • e₀).ofLp 0 = x.ofLp 0 - c := by
      change x.ofLp 0 - c * e₀.ofLp 0 = x.ofLp 0 - c
      rw [he₀_zero, mul_one]
    rw [h0]
  have hclosed_iff (c r : ℝ) (x : E) :
      x ∈ Metric.closedBall (c • e₀) r ↔ |x.ofLp 0 - c| ≤ r := by
    rw [Metric.mem_closedBall, dist_eq_norm, hnorm_fin1]
    have h0 : (x - c • e₀).ofLp 0 = x.ofLp 0 - c := by
      change x.ofLp 0 - c * e₀.ofLp 0 = x.ofLp 0 - c
      rw [he₀_zero, mul_one]
    rw [h0]
  have hinter_eq : (Ω ⊓ ω : Set E) = Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2) := by
    ext x
    change (x ∈ Metric.ball (0 : E) 2 ∧
      (x ∈ Metric.ball ((-5 / 2 : ℝ) • e₀) (1 / 2) ∨
        x ∈ Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2))) ↔
      x ∈ Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2)
    rw [← zero_smul ℝ e₀, hball_iff, hball_iff, hball_iff, sub_zero]
    constructor
    · rintro ⟨hxΩ, hxω | hxω⟩
      · rw [abs_lt] at hxΩ hxω; linarith
      · exact hxω
    · intro hx
      rw [abs_lt] at hx
      refine ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, Or.inr (abs_lt.mpr hx)⟩
  have hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) :=
    isBoundedLipschitzDomain_ball one_pos 0 (by norm_num)
  have hΩconn : IsConnected (Ω : Set E) :=
    (convex_ball (0 : E) 2).isConnected ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hΩω_ne : (Ω ⊓ ω : Set E).Nonempty := by
    rw [hinter_eq]
    exact ⟨(3 / 2 : ℝ) • e₀, Metric.mem_ball_self (by norm_num)⟩
  have hΩω : MeasureTheory.IsBoundedLipschitzDomain (Ω ⊓ ω : Set E) := by
    rw [hinter_eq]
    exact isBoundedLipschitzDomain_ball one_pos ((3 / 2 : ℝ) • e₀) (by norm_num)
  have hΓ : IsLipschitzHypersurface Γ := isLipschitzHypersurface_hyperplane (norm_pos_iff.mp (by
    rw [he₀_norm]; norm_num)) (-2)
  have hΓne : Γ.Nonempty := ⟨(-2 : ℝ) • e₀, by
    change ⟪e₀, (-2 : ℝ) • e₀⟫_ℝ = -2
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, he₀_norm]
    norm_num⟩
  have hΓsub : Γ ⊆ frontier (ω : Set E) ∩ closure (Ω : Set E) := by
    intro x hx
    have hx0 : x.ofLp 0 = -2 := by simpa [Γ, hinner_e0] using hx
    have hx_fr : x ∈ frontier (ω : Set E) := by
      rw [ω.isOpen.frontier_eq]
      refine ⟨?_, ?_⟩
      · have hcl : closure (Metric.ball ((-5 / 2 : ℝ) • e₀) (1 / 2)) ⊆ closure (ω : Set E) :=
          closure_mono Set.subset_union_left
        refine hcl ?_
        rw [closure_ball _ (by norm_num), hclosed_iff, hx0]
        norm_num
      · change ¬ (x ∈ Metric.ball ((-5 / 2 : ℝ) • e₀) (1 / 2) ∨
          x ∈ Metric.ball ((3 / 2 : ℝ) • e₀) (1 / 2))
        rw [hball_iff, hball_iff, hx0, not_or]
        constructor <;> norm_num
    have hx_cl : x ∈ closure (Ω : Set E) := by
      change x ∈ closure (Metric.ball (0 : E) 2)
      rw [closure_ball _ (by norm_num), ← zero_smul ℝ e₀, hclosed_iff, hx0]
      norm_num
    exact ⟨hx_fr, hx_cl⟩
  have hdisj : Disjoint Γ (closure (Ω ⊓ ω : Set E)) := by
    rw [Set.disjoint_iff_inter_eq_empty]
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxΓ hxcl
    have hx0 : x.ofLp 0 = -2 := by simpa [Γ, hinner_e0] using hxΓ
    rw [hinter_eq, closure_ball _ (by norm_num), hclosed_iff, hx0] at hxcl
    norm_num at hxcl
  have hnot_sub : ¬ Γ ⊆ frontier (Ω ⊓ ω : Set E) := by
    intro hsub
    obtain ⟨x, hx⟩ := hΓne
    exact hdisj.notMem_of_mem_left hx (frontier_subset_closure (hsub hx))
  have hmeas_zero : ((μHE[1 - 1] : Measure E).restrict (frontier (Ω ⊓ ω : Set E))).restrict Γ =
      0 := by
    rw [Measure.restrict_restrict hΓ.measurableSet]
    have hinter_fr : Γ ∩ frontier (Ω ⊓ ω : Set E) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxΓ hxF
      exact hdisj.notMem_of_mem_left hxΓ (frontier_subset_closure hxF)
    rw [hinter_fr, Measure.restrict_empty]
  refine ⟨hΩ, hΩconn, hΩω_ne, hΩω, hΓ, hΓne, hΓsub, hdisj, hnot_sub, hmeas_zero, ?_⟩
  let A := gradVecSymbol E
  let u : BVAOn A Ω := BVA.ofFunction (fun _ ↦ (1 : ℝ)) (memBVA_const_bounded isBounded_ball A 1)
  have htv0 : aTotalVariationOn A volume Ω (u : E → ℝ) = 0 := by
    rw [aTotalVariationOn_congr_ae (BVA.coeFn_ofFunction (fun _ ↦ (1 : ℝ)) _)]
    exact aTotalVariationOn_const_zero A 1
  have hu_pos : 0 < ‖u.toLp‖ := by
    have hae : (u.toLp : E → ℝ) =ᵐ[volume.restrict (Ω : Set E)] fun _ ↦ (1 : ℝ) :=
      BVA.coeFn_ofFunction (fun _ ↦ (1 : ℝ)) _
    have hnorm : ‖u.toLp‖ = (volume (Ω : Set E)).toReal := by
      rw [Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _),
        lintegral_congr_ae (hae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
      simp
    rw [hnorm]
    have h0 : 0 < volume (Ω : Set E) := Metric.measure_ball_pos volume 0 (by norm_num)
    have hfin : volume (Ω : Set E) < ⊤ := measure_ball_lt_top
    exact ENNReal.toReal_pos h0.ne' hfin.ne
  refine ⟨htv0, fun C hle ↦ ?_⟩
  rw [sub_zero, htv0, ENNReal.toReal_zero, mul_zero] at hle
  linarith

end Erratum2

section Erratum3

/-- **Refinement 3 (Theorem 11, lines 902--918, generic
constant across aligned display lines)**: for $d = 1$, $\Omega = (-1, 1)$, and the
$\mathbb{C}$-elliptic symbol $\mathbb{A} = 2\nabla$ ($\|\mathbb{A}\| = 2 > 1$), the constant field
$u \equiv 1$ has $|\mathbb{A} u|(\Omega) = 0$ and classical boundary trace $\mathrm{tr}(u) \equiv 1$
on $\partial\Omega$, yet $\|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1(\partial\Omega)} =
2 \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)} > \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)} > 0$. Thus
no single real number $C > 0$ satisfies the second step of lines 902--918 without scaling by
$\max(1, \|\mathbb{A}\|)$. -/
theorem erratum3_sobolev_trace_same_constant_counterexample :
    let E := EuclideanSpace ℝ (Fin 1)
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let A : E →L[ℝ] (ℝ →L[ℝ] E) := (2 : ℝ) • gradVecSymbol E
    let σ : Measure E := (μHE[1 - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    IsCEllipticSymbol A ∧
    MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) ∧
    MemBVA A volume Ω (fun _ ↦ (1 : ℝ)) ∧
    aTotalVariationOn A volume Ω (fun _ ↦ (1 : ℝ)) = 0 ∧
    0 < (eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ).toReal ∧
    (eLpNorm (fun x ↦ A (ν x) (1 : ℝ)) 1 σ).toReal =
      2 * (eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ).toReal ∧
    ∀ C : ℝ, 0 < C →
      ¬ (C * ((aTotalVariationOn A volume Ω (fun _ ↦ (1 : ℝ))).toReal +
            (eLpNorm (fun x ↦ A (ν x) (1 : ℝ)) 1 σ).toReal) ≤
          C * ((aTotalVariationOn A volume Ω (fun _ ↦ (1 : ℝ))).toReal +
            (eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ).toReal)) := by
  intro E Ω A σ ν
  have hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) :=
    isBoundedLipschitzDomain_ball one_pos 0 one_pos
  have _ : IsFiniteMeasure σ := isFiniteMeasure_frontier_of_isBoundedLipschitzDomain hΩ
  have hA : IsCEllipticSymbol A := smul_gradVecSymbol_isCElliptic two_ne_zero
  have hσ_ne_zero : σ ≠ 0 := by
    intro hσ0
    obtain ⟨_, φ, _, hint_jump⟩ := unitBall1D_jump_integral_eq_vol
    have hvol_pos : 0 < volume.real (Ω : Set E) := by
      rw [measureReal_def]
      exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : E) one_pos).ne'
        measure_ball_lt_top.ne
    have hzero_jump :
        ((μHE[1 - 1] : Measure E).restrict (frontier (Ω : Set E))).withDensityᵥ
          (fun x ↦ gradVecSymbol E (ν x) (1 : ℝ)) = 0 := by
      refine VectorMeasure.ext fun s hs ↦ ?_
      rw [withDensityᵥ_apply
        (integrable_symbol_outerNormal_frontier (gradVecSymbol E) hΩ (integrable_const _)) hs]
      dsimp only [σ] at hσ0
      rw [hσ0, Measure.restrict_zero, integral_zero_measure, zero_apply]
    change ∫ᵛ x, φ x ∂[innerSL ℝ;
        ((μHE[1 - 1] : Measure E).restrict (frontier (Ω : Set E))).withDensityᵥ
          (fun x ↦ gradVecSymbol E (ν x) (1 : ℝ))] =
      volume.real (Ω : Set E) at hint_jump
    rw [hzero_jump] at hint_jump
    simp at hint_jump
    linarith
  have hσ_univ_pos : 0 < σ Set.univ :=
    pos_iff_ne_zero.mpr (by rw [Ne, Measure.measure_univ_eq_zero]; exact hσ_ne_zero)
  have heLp_const : eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ = σ Set.univ := by
    rw [eLpNorm_one_eq_lintegral_eNorm aestronglyMeasurable_const]
    simp
  have htr_pos : 0 < (eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ).toReal := by
    rw [heLp_const]
    exact ENNReal.toReal_pos hσ_univ_pos.ne' (measure_ne_top σ Set.univ)
  have hj_int : Integrable (fun x ↦ A (ν x) (1 : ℝ)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ (integrable_const _)
  have heLp_jump :
      eLpNorm (fun x ↦ A (ν x) (1 : ℝ)) 1 σ = 2 * eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ := by
    rw [eLpNorm_one_eq_lintegral_eNorm hj_int.aestronglyMeasurable, heLp_const]
    have hae : (fun x ↦ ‖A (ν x) (1 : ℝ)‖ₑ) =ᵐ[σ] fun _ ↦ (2 : ℝ≥0∞) := by
      filter_upwards [norm_outerNormal_ae_eq_one_frontier hΩ] with x hx
      dsimp only [A]
      rw [← ofReal_norm, smul_apply, smul_apply, gradVecSymbol_apply, one_smul, norm_smul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2), hx, mul_one]
      simp
    rw [lintegral_congr_ae hae, lintegral_const]
  have hjump_toReal : (eLpNorm (fun x ↦ A (ν x) (1 : ℝ)) 1 σ).toReal =
      2 * (eLpNorm (fun _ : E ↦ (1 : ℝ)) 1 σ).toReal := by
    rw [heLp_jump, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  refine ⟨hA, hΩ, memBVA_const_bounded isBounded_ball A 1, aTotalVariationOn_const_zero A 1,
    htr_pos, hjump_toReal, fun C hC hle ↦ ?_⟩
  rw [aTotalVariationOn_const_zero A 1, ENNReal.toReal_zero, zero_add, zero_add,
    hjump_toReal] at hle
  nlinarith

end Erratum3

end Papers.arxiv_2112_06019
