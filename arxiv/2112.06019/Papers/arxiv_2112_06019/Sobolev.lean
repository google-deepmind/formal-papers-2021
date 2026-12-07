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

public import PaperLib.Analysis.OperatorBV.Sobolev
public import Papers.arxiv_2112_06019.Defs

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Trace-Style Sobolev Inequality for $\mathrm{BV}^{\mathbb{A}}$ (Section 3.4, `arXiv:2112.06019`)

This module formalizes Section 3.4 (Theorems 10 and 11 and accompanying estimates, lines 849--955)
of Pascal Steinke's *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Theorem 10 (`gns_for_bva`)**: if $\mathbb{A}$ is $\mathbb{R}$-elliptic
   and cancelling, there exists $C > 0$ such that
   $\|u\|_{L^{d/(d-1)}(\mathbb{R}^d)} \le C \|\mathbb{A} u\|_{L^1(\mathbb{R}^d)}$ for all
   $u \in C_c^\infty(\mathbb{R}^d; V)$.
2. **Section 3.4 Remark (`c_elliptic_implies_cancelling`, line 889)**: for $d \ge 2$,
   $\mathbb{C}$-ellipticity implies Van Schaftingen's cancelling condition.
3. **Theorem 11 (`sobolev_ineq_trace_style`, `sobolev_ineq_trace_style_norm`)**: on an open
bounded Lipschitz domain
   $\Omega \subset \mathbb{R}^d$ with $\mathbb{C}$-elliptic $\mathbb{A}$, every
   $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ belongs to $L^{d/(d-1)}(\Omega; V)$ and satisfies the
   two-step trace-style Sobolev inequality (with explicit generic-constant refinement
   $C_2 = C_1 \max(1, \|\mathbb{A}\|)$; see `README.md` `## Formalization Notes` §3).
4. **Section 3.4 $L^1$ trace estimate (`l1_norm_le_aTotalVariation_add_trace`, lines 852--864)**:
   $\|u\|_{L^1(\Omega)} \le C (|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)})$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section SobolevTraceStyle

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

/-- **Theorem 10**: if $\mathbb{A} : \mathbb{R}^d \to \mathcal{L}(V, W)$ is
$\mathbb{R}$-elliptic and cancelling, there exists $C > 0$ such that
$$\|u\|_{L^{d/(d-1)}(\mathbb{R}^d)} \le C \, \|\mathbb{A} u\|_{L^1(\mathbb{R}^d)}$$
for all smooth compactly supported fields $u \in C_c^\infty(\mathbb{R}^d; V)$ (with
$d/(d-1) = \infty$ in `ℝ≥0∞` when $d = 1$ and $0$ when $d = 0$). -/
theorem gns_for_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    (hA_ell : IsEllipticSymbol A) (hA_canc : IsCancellingSymbol A) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
      eLpNorm (u : EuclideanSpace ℝ (Fin d) → V)
        ((d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)) volume ≤
        ENNReal.ofReal C * eLpNorm (firstOrderApply A (u : _ → V)) 1 volume := by
  match d with
  | 0 =>
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    simp
  | 1 =>
    have hfin1 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
    obtain ⟨C, hC, hbd⟩ :=
      OperatorBV.IsEllipticSymbol.exists_eLpNorm_top_le_of_finrank_eq_one hfin1 hA_ell
    exact ⟨C, hC, fun u ↦ by simpa using hbd u⟩
  | d'' + 2 =>
    have hfin2 : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin (d'' + 2))) := by
      rw [finrank_euclideanSpace_fin]; omega
    obtain ⟨C, hC, hbd⟩ := vanSchaftingen_limiting_sobolev hfin2 hA_ell hA_canc
    refine ⟨C, hC, fun u ↦ ?_⟩
    simpa only [finrank_euclideanSpace_fin] using hbd u

/-- **Section 3.4 Remark (line 889)**: in space dimension $d \ge 2$, every $\mathbb{C}$-elliptic
symbol $\mathbb{A}$ is cancelling. -/
theorem c_elliptic_implies_cancelling {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (hE : 2 ≤ Module.finrank ℝ E) {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A) :
    IsCancellingSymbol A :=
  hA.isCancellingSymbol hE

/-- **Theorem 11 (two-step trace-style Sobolev inequality)**:
let $\Omega \subset \mathbb{R}^d$ be an open bounded Lipschitz domain with unit outer normal
$\nu = \mathrm{outerNormal}(\Omega)$ and let $\mathbb{A}$ be $\mathbb{C}$-elliptic. Then there
exists $C_1 > 0$ (with $C_2 \coloneqq C_1 \max(1, \|\mathbb{A}\|) > 0$; see `README.md`
`## Formalization Notes` §3 and
`erratum3_sobolev_trace_same_constant_counterexample`) such that every
$u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ belongs to $L^{d/(d-1)}(\Omega; V)$ and satisfies
$$\|u\|_{L^{d/(d-1)}(\Omega)} \le C_1 \left(|\mathbb{A} u|(\Omega) +
  \|\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu\|_{L^1(\partial\Omega)}\right) \le
  C_2 \left(|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)}\right).$$ -/
theorem sobolev_ineq_trace_style {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let E := EuclideanSpace ℝ (Fin d)
    let p_star : ℝ≥0∞ := (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : BVAOn A Ω,
      MemLp (u : E → V) p_star (volume.restrict (Ω : Set E)) ∧
      (eLpNorm (u : E → V) p_star (volume.restrict (Ω : Set E))).toReal ≤
        C₁ * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
          (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal) ∧
      C₁ * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
          (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal) ≤
        (C₁ * max 1 ‖A‖) *
          ((aTotalVariationOn A volume Ω (u : E → V)).toReal + ‖bvaFrontierTraceCLM hA hΩ u‖) := by
  intro E p_star σ ν
  have hd_pos : 0 < d := hΩ.dim_pos
  have hfin_ge1 : 1 ≤ Module.finrank ℝ E := by rw [finrank_euclideanSpace_fin]; exact hd_pos
  obtain ⟨C₁, hC₁, hsob⟩ := hA.exists_eLpNorm_sobolev_le hfin_ge1
  refine ⟨C₁, hC₁, fun u ↦ ?_⟩
  let u_ext : E → V := (Ω : Set E).indicator (u : E → V)
  have hu_ext_bva : MemBVA A volume (⊤ : Opens E) u_ext := memBVA_top_indicator_bva hA hΩ u
  have hu_ext_supp : Bornology.IsBounded (Function.support u_ext) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1.subset fun x hx ↦ by
      by_contra hxΩ; exact hx (Set.indicator_of_notMem hxΩ _)
  obtain ⟨φ, hφ_L1, hφ_tv⟩ := exists_testFunction_strictTendsto_top hu_ext_bva hu_ext_supp
  have hu_ext_meas : AEStronglyMeasurable u_ext volume :=
    (u.integrableOn.integrable_indicator Ω.isOpen.measurableSet).aestronglyMeasurable
  have hφ_eLp1 : Tendsto (fun n ↦ eLpNorm ((φ n : E → V) - u_ext) 1 volume) atTop (𝓝 0) := by
    refine hφ_L1.congr fun n ↦ ?_
    exact (eLpNorm_one_eq_lintegral_eNorm
      ((φ n).continuous.aestronglyMeasurable.sub hu_ext_meas)).symm
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hφ_eLp1).exists_seq_tendsto_ae
  have hfatou : eLpNorm u_ext p_star volume ≤
      liminf (fun k ↦ eLpNorm (φ (ns k) : E → V) p_star volume) atTop :=
    Lp.eLpNorm_lim_le_liminf_eLpNorm
      (fun k ↦ (φ (ns k)).continuous.aestronglyMeasurable) u_ext hu_ext_meas hns_ae
  have hsob_ns (k : ℕ) : eLpNorm (φ (ns k) : E → V) p_star volume ≤
      ENNReal.ofReal C₁ * ∫⁻ x, ‖firstOrderApply A (φ (ns k) : E → V) x‖ₑ ∂volume := by
    have h1 := hsob (φ (ns k))
    rw [finrank_euclideanSpace_fin] at h1
    change eLpNorm (φ (ns k) : E → V) p_star volume ≤
      ENNReal.ofReal C₁ * eLpNorm (firstOrderApply A (φ (ns k) : E → V)) 1 volume at h1
    have hAφ_cont : Continuous (firstOrderApply A (φ (ns k) : E → V)) := by
      have hφ_c1 : ContDiff ℝ (1 : ℕ∞) (φ (ns k) : E → V) :=
        (φ (ns k)).contDiff.of_le (by simp)
      have hfd := hφ_c1.continuous_fderiv one_ne_zero
      simp_rw [funext (firstOrderApply_def A (φ (ns k) : E → V))]; fun_prop
    rwa [eLpNorm_one_eq_lintegral_eNorm hAφ_cont.aestronglyMeasurable] at h1
  have hrhs_tendsto : Tendsto
      (fun k ↦ ENNReal.ofReal C₁ * ∫⁻ x, ‖firstOrderApply A (φ (ns k) : E → V) x‖ₑ ∂volume) atTop
      (𝓝 (ENNReal.ofReal C₁ * aTotalVariationOn A volume (⊤ : Opens E) u_ext)) :=
    ENNReal.Tendsto.const_mul (hφ_tv.comp hns_mono.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
  have heLp_le : eLpNorm (u : E → V) p_star (volume.restrict (Ω : Set E)) ≤
      ENNReal.ofReal C₁ * aTotalVariationOn A volume (⊤ : Opens E) u_ext := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet]
    exact hfatou.trans ((liminf_le_liminf (.of_forall hsob_ns)).trans_eq hrhs_tendsto.liminf_eq)
  have hjump_int : Integrable (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) σ :=
    integrable_symbol_outerNormal_frontier A hΩ (L1.integrable_coeFn (bvaFrontierTraceCLM hA hΩ u))
  have htv_top_eq : aTotalVariationOn A volume (⊤ : Opens E) u_ext =
      aTotalVariationOn A volume Ω (u : E → V) +
        eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ := by
    rw [aTotalVariationOn_top_indicator_bva hA hΩ u,
      eLpNorm_one_eq_lintegral_eNorm hjump_int.aestronglyMeasurable]
  have htv_top_ne_top : aTotalVariationOn A volume (⊤ : Opens E) u_ext ≠ ⊤ :=
    hu_ext_bva.aTotalVariationOn_lt_top.ne
  have hjump_ne_top : eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ ≠ ⊤ :=
    (eLpNorm_one_eq_lintegral_eNorm hjump_int.aestronglyMeasurable).trans_ne hjump_int.2.ne
  have heLp_lt_top : eLpNorm (u : E → V) p_star (volume.restrict (Ω : Set E)) < ⊤ :=
    heLp_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_ext_bva.aTotalVariationOn_lt_top)
  have hmem_pstar : MemLp (u : E → V) p_star (volume.restrict (Ω : Set E)) :=
    memLp_iff.mpr heLp_lt_top
  have hstep1 : (eLpNorm (u : E → V) p_star (volume.restrict (Ω : Set E))).toReal ≤
      C₁ * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
        (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal) := by
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top htv_top_ne_top) heLp_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC₁.le, htv_top_eq,
      ENNReal.toReal_add u.aTotalVariationOn_lt_top.ne hjump_ne_top] at h1
  have hjump_le_norm :
      (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal ≤
        ‖A‖ * ‖bvaFrontierTraceCLM hA hΩ u‖ := by
    have htr_enorm : ‖bvaFrontierTraceCLM hA hΩ u‖ₑ =
        ∫⁻ x, ‖(bvaFrontierTraceCLM hA hΩ u : E → V) x‖ₑ ∂σ := by
      rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
    have hle_enn : eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ ≤
        ‖A‖ₑ * ‖bvaFrontierTraceCLM hA hΩ u‖ₑ := by
      rw [eLpNorm_one_eq_lintegral_eNorm hjump_int.aestronglyMeasurable, htr_enorm,
        ← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [norm_outerNormal_ae_eq_one_frontier hΩ] with x hx
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg A)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖A (ν x) (bvaFrontierTraceCLM hA hΩ u x)‖
          ≤ ‖A (ν x)‖ * ‖bvaFrontierTraceCLM hA hΩ u x‖ := (A (ν x)).le_opNorm _
        _ ≤ (‖A‖ * ‖ν x‖) * ‖bvaFrontierTraceCLM hA hΩ u x‖ :=
            mul_le_mul_of_nonneg_right (A.le_opNorm _) (norm_nonneg _)
        _ = ‖A‖ * ‖bvaFrontierTraceCLM hA hΩ u x‖ := by rw [hx, mul_one]
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) hle_enn
    rwa [ENNReal.toReal_mul, toReal_eNorm, toReal_eNorm] at htr
  have hstep2 : C₁ * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
        (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal) ≤
      (C₁ * max 1 ‖A‖) *
        ((aTotalVariationOn A volume Ω (u : E → V)).toReal + ‖bvaFrontierTraceCLM hA hΩ u‖) := by
    have h1_le : (1 : ℝ) ≤ max 1 ‖A‖ := le_max_left 1 ‖A‖
    have hA_le : ‖A‖ ≤ max 1 ‖A‖ := le_max_right 1 ‖A‖
    have htv_nn : 0 ≤ (aTotalVariationOn A volume Ω (u : E → V)).toReal := ENNReal.toReal_nonneg
    have htr_nn : 0 ≤ ‖bvaFrontierTraceCLM hA hΩ u‖ := norm_nonneg _
    have hinner : (aTotalVariationOn A volume Ω (u : E → V)).toReal +
          (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal ≤
        max 1 ‖A‖ *
          ((aTotalVariationOn A volume Ω (u : E → V)).toReal + ‖bvaFrontierTraceCLM hA hΩ u‖) := by
      calc (aTotalVariationOn A volume Ω (u : E → V)).toReal +
              (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal
          ≤ 1 * (aTotalVariationOn A volume Ω (u : E → V)).toReal +
              ‖A‖ * ‖bvaFrontierTraceCLM hA hΩ u‖ := by linarith
        _ ≤ max 1 ‖A‖ * (aTotalVariationOn A volume Ω (u : E → V)).toReal +
              max 1 ‖A‖ * ‖bvaFrontierTraceCLM hA hΩ u‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h1_le htv_nn)
              (mul_le_mul_of_nonneg_right hA_le htr_nn)
        _ = _ := (mul_add _ _ _).symm
    calc C₁ * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
            (eLpNorm (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x)) 1 σ).toReal)
        ≤ C₁ * (max 1 ‖A‖ *
            ((aTotalVariationOn A volume Ω (u : E → V)).toReal + ‖bvaFrontierTraceCLM hA hΩ u‖)) :=
          mul_le_mul_of_nonneg_left hinner hC₁.le
      _ = _ := (mul_assoc _ _ _).symm
  exact ⟨hmem_pstar, hstep1, hstep2⟩

/-- **Theorem 11 outer bound (Section 1, unnumbered Sobolev trace display)**:
single-constant formulation $\|u\|_{L^{d/(d-1)}(\Omega)} \le C (|\mathbb{A} u|(\Omega) +
\|\mathrm{tr}(u)\|_{L^1(\partial\Omega)})$ with $C > 0$. -/
theorem sobolev_ineq_trace_style_norm {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BVAOn A Ω,
      (eLpNorm (u : EuclideanSpace ℝ (Fin d) → V)
          ((d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)) (volume.restrict (Ω : Set _))).toReal ≤
        C * ((aTotalVariationOn A volume Ω (u : _ → V)).toReal +
          ‖bvaFrontierTraceCLM hA hΩ u‖) := by
  obtain ⟨C₁, hC₁, hbd⟩ := sobolev_ineq_trace_style hA hΩ
  have hmax_pos : (0 : ℝ) < max 1 ‖A‖ := lt_of_lt_of_le one_pos (le_max_left 1 ‖A‖)
  refine ⟨C₁ * max 1 ‖A‖, mul_pos hC₁ hmax_pos, fun u ↦ ?_⟩
  exact (hbd u).2.1.trans (hbd u).2.2

/-- **Section 3.4 $L^1$ trace estimate (lines 852--864)**: on an open bounded Lipschitz domain
$\Omega \subset \mathbb{R}^d$ with $\mathbb{C}$-elliptic $\mathbb{A}$, there exists $C > 0$ such
that $\|u\|_{L^1(\Omega)} \le C (|\mathbb{A} u|(\Omega) + \|\mathrm{tr}(u)\|_{L^1(\partial\Omega)})$
for all $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$. -/
theorem l1_norm_le_aTotalVariation_add_trace {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BVAOn A Ω,
      ‖u.toLp‖ ≤ C * ((aTotalVariationOn A volume Ω (u : _ → V)).toReal +
        ‖bvaFrontierTraceCLM hA hΩ u‖) := by
  let E := EuclideanSpace ℝ (Fin d)
  let νΩ : Measure E := volume.restrict (Ω : Set E)
  have hΩb : Bornology.IsBounded (Ω : Set E) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure νΩ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let p_star : ℝ≥0∞ := (d : ℝ≥0∞) / ((d - 1 : ℕ) : ℝ≥0∞)
  have hd_pos : 0 < d := hΩ.dim_pos
  have hp_ge1 : (1 : ℝ≥0∞) ≤ p_star := by
    dsimp only [p_star]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd2
    · rw [← hd1]; simp
    · rw [ENNReal.le_div_iff_mul_le (Or.inl (by exact_mod_cast (Nat.sub_pos_of_lt hd2).ne'))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact_mod_cast Nat.sub_le d 1
  obtain ⟨C_sob, hC_sob, hbd⟩ := sobolev_ineq_trace_style_norm hA hΩ
  let exp_r : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p_star.toReal
  have hexp_nn : 0 ≤ exp_r := by
    rcases eq_top_or_lt_top p_star with hp_top | hp_lt
    · simp [exp_r, hp_top]
    · have hp1 : (1 : ℝ) ≤ p_star.toReal :=
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_lt.ne).mpr hp_ge1
      have hinv : 1 / p_star.toReal ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      simp only [exp_r, ENNReal.toReal_one, div_one]; linarith
  let K_vol : ℝ := (νΩ Set.univ).toReal ^ exp_r + 1
  have hK_pos : 0 < K_vol := lt_of_lt_of_le one_pos (le_add_of_nonneg_left
    (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  refine ⟨K_vol * C_sob, mul_pos hK_pos hC_sob, fun u ↦ ?_⟩
  obtain ⟨hmem_u, _, _⟩ := (sobolev_ineq_trace_style hA hΩ).choose_spec.2 u
  have hhold := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_ge1 (Lp.aestronglyMeasurable u.toLp)
  have hfin : eLpNorm (u : E → V) p_star νΩ * νΩ Set.univ ^ exp_r ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_iff.mp hmem_u).ne
      (ENNReal.rpow_ne_top_of_nonneg hexp_nn (measure_ne_top νΩ Set.univ))
  have htr := ENNReal.toReal_mono hfin hhold
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← Lp.norm_def] at htr
  calc ‖u.toLp‖
      ≤ (eLpNorm (u : E → V) p_star νΩ).toReal * (νΩ Set.univ).toReal ^ exp_r := htr
    _ ≤ (eLpNorm (u : E → V) p_star νΩ).toReal * K_vol :=
        mul_le_mul_of_nonneg_left (by dsimp [K_vol]; linarith) ENNReal.toReal_nonneg
    _ = K_vol * (eLpNorm (u : E → V) p_star νΩ).toReal := mul_comm _ _
    _ ≤ K_vol * (C_sob * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
          ‖bvaFrontierTraceCLM hA hΩ u‖)) :=
        mul_le_mul_of_nonneg_left (hbd u) hK_pos.le
    _ = (K_vol * C_sob) * ((aTotalVariationOn A volume Ω (u : E → V)).toReal +
          ‖bvaFrontierTraceCLM hA hΩ u‖) := (mul_assoc _ _ _).symm

end SobolevTraceStyle

end Papers.arxiv_2112_06019
