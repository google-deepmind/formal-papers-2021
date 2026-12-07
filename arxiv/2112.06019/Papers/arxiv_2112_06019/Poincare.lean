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
public import Papers.arxiv_2112_06019.ScalingNullspace

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Uniform Poincaré Inequality for $\mathrm{BV}^{\mathbb{A}}$-Functions (Section 3.2, Theorem 5)

This module formalizes Section 3.2 (Theorem 5) of
Pascal Steinke's *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Connected-domain nullspace rigidity
   (`exists_aNullPolySpace_ae_eq_of_aTotalVariationOn_eq_zero`)**:
   if $\mathbb{A}$ is $\mathbb{C}$-elliptic, $\Omega \subset E$ is connected open, and
   $w \in L^1(\Omega; V)$ satisfies $|\mathbb{A} w|(\Omega) = 0$, then $w = P$ a.e. on $\Omega$
   for a polynomial nullspace element $P \in \mathcal{N}(\mathbb{A})$.
2. **Subset nullspace projection (`subsetNullspaceProjectionL`, `subsetNullspaceProjectionCLM`,
   `subsetNullspaceProjectionL_eq_iff`)**: for measurable $S \subseteq \Omega$ with $|S| > 0$,
   extending the $L^2(S)$-orthogonal projection onto $\mathcal{N}(\mathbb{A})$ to
   $L^1(\Omega; V) \to \mathcal{N}(\mathbb{A}) \to L^1(\Omega; V)$.
3. **Theorem 5 (`uniform_poincare_inequality_for_bva`)**: on an open, bounded, connected Lipschitz
   domain $\Omega \subset \mathbb{R}^d$ with measurable $S \subseteq \Omega$, $|S| > 0$, and
   $\mathbb{C}$-elliptic $\mathbb{A}$, there exists $C > 0$ such that
   $\|u - \Pi_S u\|_{L^1(\Omega)} \le C |\mathbb{A} u|(\Omega)$ for all
   $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section NullspaceRigidity

variable {E V W : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace E] [BorelSpace E]

/-- On a connected open set $\Omega \subseteq E$, if $\mathbb{A}$ is $\mathbb{C}$-elliptic and
$w \in L^1(\Omega; V)$ has $|\mathbb{A} w|(\Omega) = 0$, then $w = P$ a.e. on $\Omega$ for a
polynomial nullspace element $P \in \mathcal{N}(\mathbb{A})$. -/
theorem exists_aNullPolySpace_ae_eq_of_aTotalVariationOn_eq_zero
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩconn : IsConnected (Ω : Set E))
    {w : E → V} (hw_int : IntegrableOn w Ω volume)
    (hw_tv : aTotalVariationOn A volume Ω w = 0) :
    ∃ P : aNullPolySpace A, w =ᵐ[volume.restrict (Ω : Set E)] (P : E → V) := by
  have hdist0 : firstOrderDist A Ω (Distribution.ofFun Ω w volume ⊤) = 0 :=
    (aTotalVariationOn_eq_zero_iff_firstOrderDist_eq_zero A hw_int.locallyIntegrableOn).mp hw_tv
  obtain ⟨l, hl⟩ := hA.exists_polyMap_of_mem_aNullspaceOn
  obtain ⟨P, hP_poly, hP_dist⟩ := hl volume Ω hΩconn (Distribution.ofFun Ω w volume ⊤)
    ((mem_aNullspaceOn_iff A Ω _).mpr hdist0)
  have hP_cd : ContDiff ℝ ∞ P := contDiff_of_mem_polyMapSubmodule hP_poly
  have hae : w =ᵐ[volume.restrict (Ω : Set E)] P :=
    Distribution.ofFun_injective hw_int.locallyIntegrableOn
      (hP_cd.continuous.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet) hP_dist
  have hP_dist0 : firstOrderDist A Ω (Distribution.ofFun Ω P volume ⊤) = 0 := by
    rw [← hP_dist]; exact hdist0
  rw [firstOrderDist_ofFun_contDiffOn A (hP_cd.of_le (by simp)).contDiffOn] at hP_dist0
  have hAP_ae : firstOrderApply A P =ᵐ[volume.restrict (Ω : Set E)] (0 : E → W) :=
    Distribution.ofFun_injective
      ((continuous_firstOrderApply_of_contDiff_aux A hP_cd).continuousOn.locallyIntegrableOn
        Ω.isOpen.measurableSet)
      locallyIntegrableOn_zero (hP_dist0.trans Distribution.ofFun_zero.symm)
  have hAP_Ω : ∀ x ∈ (Ω : Set E), firstOrderApply A P x = 0 := by
    have hcont : Continuous (firstOrderApply A P) :=
      continuous_firstOrderApply_of_contDiff_aux A hP_cd
    intro x hx
    by_contra hne
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp Ω.isOpen x hx
    obtain ⟨δ, hδ_pos, hδ_ne⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
      ‖firstOrderApply A P x‖ (norm_pos_iff.mpr hne)
    let ρ := min r δ
    have hρ : 0 < ρ := lt_min hr_pos hδ_pos
    have hball_pos : 0 < (volume.restrict (Ω : Set E)) (Metric.ball x ρ) := by
      rw [Measure.restrict_apply measurableSet_ball,
        Set.inter_eq_left.mpr ((Metric.ball_subset_ball (min_le_left r δ)).trans hr_sub)]
      exact Metric.measure_ball_pos volume x hρ
    have hnull : (volume.restrict (Ω : Set E)) (Metric.ball x ρ) = 0 := by
      refine MeasureTheory.measure_mono_null (t := {y : E | firstOrderApply A P y ≠ 0})
        (fun y hyb ↦ ?_) (ae_iff.mp hAP_ae)
      intro h0
      have hlt := hδ_ne ((Metric.mem_ball.mp hyb).trans_le (min_le_right r δ))
      rw [h0, dist_zero_left] at hlt
      exact hlt.false
    exact hball_pos.ne' hnull
  have hAP_all : ∀ x : E, firstOrderApply A P x = 0 := by
    have hAP_poly : firstOrderApply A P ∈ polyMapSubmodule E W l :=
      firstOrderApply_mem_polyMapSubmodule A hP_poly
    have hAP_an : AnalyticOnNhd ℝ (firstOrderApply A P) Set.univ :=
      analyticOnNhd_of_mem_polyMapSubmodule hAP_poly
    obtain ⟨x₀, hx₀⟩ := hΩconn.nonempty
    have heq_nhds : firstOrderApply A P =ᶠ[𝓝 x₀] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(Ω : Set E), Ω.isOpen.mem_nhds hx₀, fun x hx ↦ hAP_Ω x hx⟩
    exact fun x ↦
      (hAP_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (Set.mem_univ x₀) heq_nhds) (Set.mem_univ x)
  exact ⟨⟨P, (mem_aNullPolySpace_iff A P).mpr ⟨⟨l, hP_poly⟩, hAP_all⟩⟩, hae⟩
where
  continuous_firstOrderApply_of_contDiff_aux (A : E →L[ℝ] (V →L[ℝ] W)) {f : E → V}
      (hf : ContDiff ℝ ∞ f) : Continuous (firstOrderApply A f) := by
    have hfa : firstOrderApply A f = fun x ↦
        ∑ i, A (stdOrthonormalBasis ℝ E i) (fderiv ℝ f x (stdOrthonormalBasis ℝ E i)) :=
      funext fun x ↦ firstOrderApply_eq_sum (stdOrthonormalBasis ℝ E) A f x
    rw [hfa]
    have hfd := hf.continuous_fderiv (by simp)
    fun_prop

end NullspaceRigidity

section UniformPoincare

private lemma ae_mem_closedBall_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [MeasurableSpace E]
    {S : Set E} (hSm : MeasurableSet S) (hSb : Bornology.IsBounded S) (μ : Measure E) :
    ∃ R : ℝ, ∀ᵐ x ∂μ.restrict S, x ∈ Metric.closedBall (0 : E) R := by
  obtain ⟨R, hR⟩ := hSb.subset_closedBall 0
  exact ⟨R, (ae_restrict_mem hSm).mono fun x hx ↦ hR hx⟩

/-- **Section 3.2 subset nullspace projection ($\Pi_E u \in \mathcal{N}(\mathbb{A})$)**: for a
$\mathbb{C}$-elliptic symbol $\mathbb{A}$, a bounded open set $\Omega \subset E$, and a measurable
subset $S \subseteq \Omega$ with $\mathrm{vol}(S) > 0$, the $L^2(S)$-orthogonal projection onto
$\mathcal{N}(\mathbb{A})$ extended linearly to $L^1(\Omega; V) \to \mathcal{N}(\mathbb{A})$. -/
def subsetNullspaceProjectionL {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)) (hSpos : 0 < volume S) :
    Lp V 1 (volume.restrict (Ω : Set E)) →ₗ[ℝ] aNullPolySpace A :=
  let hSb : Bornology.IsBounded S := hΩb.subset hSΩ
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  let hsuppS := ae_mem_closedBall_of_isBounded hSm hSb volume
  let hinjS := injective_aNullPolySpace_toLpL_of_volume_pos (A := A) hSm hSb hSpos hsuppS
  let restS : Lp V 1 (volume.restrict (Ω : Set E)) →L[ℝ] Lp V 1 (volume.restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSΩ le_rfl)
  (nullspaceProjectionL hA (volume.restrict S) hsuppS hinjS 1).comp restS.toLinearMap

/-- Variational $L^2(S)$-orthogonality characterization of `subsetNullspaceProjectionL`. -/
theorem subsetNullspaceProjectionL_eq_iff {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)) (hSpos : 0 < volume S)
    (w : Lp V 1 (volume.restrict (Ω : Set E))) (P : aNullPolySpace A) :
    subsetNullspaceProjectionL hA hΩb hSm hSΩ hSpos w = P ↔
      ∀ Q : aNullPolySpace A,
        ∫ x in S, ⟪(P : E → V) x, (Q : E → V) x⟫_ℝ =
          ∫ x in S, ⟪(w : E → V) x, (Q : E → V) x⟫_ℝ := by
  let hSb : Bornology.IsBounded S := hΩb.subset hSΩ
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  let hsuppS := ae_mem_closedBall_of_isBounded hSm hSb volume
  let hinjS := injective_aNullPolySpace_toLpL_of_volume_pos (A := A) hSm hSb hSpos hsuppS
  let restS : Lp V 1 (volume.restrict (Ω : Set E)) →L[ℝ] Lp V 1 (volume.restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSΩ le_rfl)
  have hrest_ae : (restS w : E → V) =ᵐ[volume.restrict S] (w : E → V) :=
    Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSΩ le_rfl) w
  refine (nullspaceProjectionL_eq_iff hA (volume.restrict S) hsuppS hinjS (restS w) P).trans ?_
  refine forall_congr' fun Q ↦ Eq.congr_right (integral_congr_ae ?_)
  filter_upwards [hrest_ae] with x hx
  rw [hx]

/-- **Section 3.2 Remark**: bounded linear realization of $\Pi_S$ as an operator on $L^1(\Omega; V)$
via polynomial evaluation on $\Omega$. -/
def subsetNullspaceProjectionCLM {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)) (hSpos : 0 < volume S) :
    Lp V 1 (volume.restrict (Ω : Set E)) →L[ℝ] Lp V 1 (volume.restrict (Ω : Set E)) :=
  let hSb : Bornology.IsBounded S := hΩb.subset hSΩ
  let _ : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let hsuppS := ae_mem_closedBall_of_isBounded hSm hSb volume
  let hsuppΩ := ae_mem_closedBall_of_isBounded Ω.isOpen.measurableSet hΩb volume
  let hinjS := injective_aNullPolySpace_toLpL_of_volume_pos (A := A) hSm hSb hSpos hsuppS
  let restS : Lp V 1 (volume.restrict (Ω : Set E)) →L[ℝ] Lp V 1 (volume.restrict S) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
      (by simpa [one_smul] using Measure.restrict_mono hSΩ le_rfl)
  (nullspaceProjectionCLM hA hsuppS hinjS hsuppΩ 1).comp restS

theorem subsetNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)) (hSpos : 0 < volume S)
    (w : Lp V 1 (volume.restrict (Ω : Set E))) :
    subsetNullspaceProjectionCLM hA hΩb hSm hSΩ hSpos w =
      (bvaOfNullPoly hΩb (subsetNullspaceProjectionL hA hΩb hSm hSΩ hSpos w)).toLp := by
  let hSb : Bornology.IsBounded S := hΩb.subset hSΩ
  have _ : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hSb.measure_lt_top.ne
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let hsuppS := ae_mem_closedBall_of_isBounded hSm hSb volume
  let hsuppΩ := ae_mem_closedBall_of_isBounded Ω.isOpen.measurableSet hΩb volume
  let hinjS := injective_aNullPolySpace_toLpL_of_volume_pos (A := A) hSm hSb hSpos hsuppS
  apply Lp.ext
  have h1 : (subsetNullspaceProjectionCLM hA hΩb hSm hSΩ hSpos w : E → V)
      =ᵐ[volume.restrict (Ω : Set E)]
      (subsetNullspaceProjectionL hA hΩb hSm hSΩ hSpos w : E → V) := by
    dsimp only [subsetNullspaceProjectionCLM, subsetNullspaceProjectionL]
    rw [ContinuousLinearMap.comp_apply, nullspaceProjectionCLM_apply]
    exact aNullPolySpace.coeFn_toLpL hsuppΩ 1 _
  exact h1.trans (coeFn_bvaOfNullPoly hΩb _).symm

theorem subsetNullspaceProjectionL_bvaOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    {S : Set E} (hSm : MeasurableSet S) (hSΩ : S ⊆ (Ω : Set E)) (hSpos : 0 < volume S)
    (P : aNullPolySpace A) :
    subsetNullspaceProjectionL hA hΩb hSm hSΩ hSpos (bvaOfNullPoly hΩb P).toLp = P := by
  rw [subsetNullspaceProjectionL_eq_iff]
  intro Q
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hSΩ (coeFn_bvaOfNullPoly hΩb P)]
    with x hx
  rw [hx]

/-- **Theorem 5**: let $\Omega \subset \mathbb{R}^d$
be an open, bounded, connected Lipschitz domain, let $S \subseteq \Omega$ be a measurable subset
with $|S| > 0$, and let $\mathbb{A}$ be $\mathbb{C}$-elliptic. Then there exists $C > 0$ such that
$$\|u - \Pi_S u\|_{L^1(\Omega)} \le C \, |\mathbb{A} u|(\Omega)$$
for all $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$. -/
theorem uniform_poincare_inequality_for_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hSm : MeasurableSet S)
    (hSΩ : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))) (hSpos : 0 < volume S) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : BVAOn A Ω,
      ‖u.toLp - subsetNullspaceProjectionCLM hA (isBoundedLipschitzDomain_iff.mp hΩ).1
          hSm hSΩ hSpos u.toLp‖ ≤
        C * (aTotalVariationOn A volume Ω (u : EuclideanSpace ℝ (Fin d) → V)).toReal := by
  let E := EuclideanSpace ℝ (Fin d)
  have hΩb : Bornology.IsBounded (Ω : Set E) := (isBoundedLipschitzDomain_iff.mp hΩ).1
  let PiL := subsetNullspaceProjectionL hA hΩb hSm hSΩ hSpos
  let PiCLM := subsetNullspaceProjectionCLM hA hΩb hSm hSΩ hSpos
  have hPi_idem (v : Lp V 1 (volume.restrict (Ω : Set E))) : PiCLM (PiCLM v) = PiCLM v := by
    rw [subsetNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp,
      subsetNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp]
    congr 2
    exact subsetNullspaceProjectionL_bvaOfNullPoly hA hΩb hSm hSΩ hSpos (PiL v)
  by_contra! hcontra
  choose u_n hu_n using fun n : ℕ ↦ hcontra ((n : ℝ) + 1) (by positivity)
  let P_n (n : ℕ) : aNullPolySpace A := PiL (u_n n).toLp
  let d_n (n : ℕ) : ℝ := ‖(u_n n).toLp - PiCLM (u_n n).toLp‖
  have hd_pos (n : ℕ) : 0 < d_n n :=
    lt_of_le_of_lt (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (hu_n n)
  let w_n (n : ℕ) : BVAOn A Ω := (d_n n)⁻¹ • (u_n n - bvaOfNullPoly hΩb (P_n n))
  have hw_toLp (n : ℕ) : (w_n n).toLp = (d_n n)⁻¹ • ((u_n n).toLp - PiCLM (u_n n).toLp) := by
    rw [BVA.toLp_smul, BVA.toLp_sub, ← subsetNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp]
  have hw_norm (n : ℕ) : ‖(w_n n).toLp‖ = 1 := by
    rw [hw_toLp n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos n).le)]
    exact inv_mul_cancel₀ (hd_pos n).ne'
  have hw_tv (n : ℕ) :
      (aTotalVariationOn A volume Ω (w_n n : E → V)).toReal < ((n : ℝ) + 1)⁻¹ := by
    have hae : (w_n n : E → V) =ᵐ[volume.restrict (Ω : Set E)]
        (d_n n)⁻¹ • ((u_n n - bvaOfNullPoly hΩb (P_n n) : BVAOn A Ω) : E → V) := by
      rw [show (w_n n : E → V) = (((w_n n).toLp : Lp V 1 _) : E → V) from rfl, BVA.toLp_smul]
      exact Lp.coeFn_smul (d_n n)⁻¹ (u_n n - bvaOfNullPoly hΩb (P_n n)).toLp
    rw [aTotalVariationOn_congr_ae hae, aTotalVariationOn_smul,
      aTotalVariationOn_sub_bvaOfNullPoly hΩb (u_n n) (P_n n),
      ENNReal.toReal_mul, toReal_eNorm, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos n).le)]
    have hprod : ((d_n n)⁻¹ * (aTotalVariationOn A volume Ω (u_n n : E → V)).toReal) *
        ((n : ℝ) + 1) < 1 := by
      have h1 : (((n : ℝ) + 1) * (aTotalVariationOn A volume Ω (u_n n : E → V)).toReal) *
          (d_n n)⁻¹ < d_n n * (d_n n)⁻¹ :=
        mul_lt_mul_of_pos_right (hu_n n) (inv_pos.mpr (hd_pos n))
      rw [mul_inv_cancel₀ (hd_pos n).ne'] at h1
      linarith
    have h2 := mul_lt_mul_of_pos_right hprod (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    rwa [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, one_mul] at h2
  have hw_ball (n : ℕ) : w_n n ∈ Metric.closedBall (0 : BVAOn A Ω) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, BVA.norm_def, hw_norm n]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    linarith [hw_tv n]
  have hw_proj (n : ℕ) : PiCLM (w_n n).toLp = 0 := by
    rw [hw_toLp n, map_smul, map_sub, hPi_idem, sub_self, smul_zero]
  have hK : IsCompact (closure ((BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ''
      Metric.closedBall (0 : BVAOn A Ω) 2)) :=
    hA.isCompact_closure_image_closedBall_bva hΩ (by norm_num)
  obtain ⟨w_lim, -, φ, hφ_mono, hw_conv₀⟩ :=
    hK.tendsto_subseq fun n ↦ subset_closure ⟨w_n n, hw_ball n, rfl⟩
  have hw_conv : Tendsto (fun k ↦ (w_n (φ k)).toLp) atTop (𝓝 w_lim) :=
    hw_conv₀.congr fun k ↦ BVA.toLpCLM_apply (w_n (φ k))
  have hw_lim_norm : ‖w_lim‖ = 1 := by
    have h1 : Tendsto (fun k ↦ ‖(w_n (φ k)).toLp‖) atTop (𝓝 ‖w_lim‖) := hw_conv.norm
    simp_rw [hw_norm] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hw_lim_tv_le (ε : ℝ) (hε : 0 < ε) :
      aTotalVariationOn A volume Ω (w_lim : E → V) ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine aTotalVariationOn_le_of_tendsto_L1 hw_conv (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop N] with k hk
    have hφk : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
    have hlt_inv : ε⁻¹ < (φ k : ℝ) + 1 := by linarith
    have hinv_lt : ((φ k : ℝ) + 1)⁻¹ < ε := by
      have h1 := mul_lt_mul_of_pos_left hlt_inv hε
      rw [mul_inv_cancel₀ hε.ne'] at h1
      have h2 := mul_lt_mul_of_pos_right h1
        (inv_pos.mpr (by positivity : (0 : ℝ) < (φ k : ℝ) + 1))
      rwa [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, one_mul] at h2
    rw [← ENNReal.ofReal_toReal (w_n (φ k)).aTotalVariationOn_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal ((hw_tv (φ k)).le.trans hinv_lt.le)
  have hw_lim_tv : aTotalVariationOn A volume Ω (w_lim : E → V) = 0 := by
    have hlt_top : aTotalVariationOn A volume Ω (w_lim : E → V) < ⊤ :=
      (hw_lim_tv_le 1 one_pos).trans_lt ENNReal.ofReal_lt_top
    have htr0 : (aTotalVariationOn A volume Ω (w_lim : E → V)).toReal = 0 :=
      le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
        rw [zero_add]
        exact ENNReal.toReal_le_of_le_ofReal hε.le (hw_lim_tv_le ε hε)) ENNReal.toReal_nonneg
    exact ((ENNReal.toReal_eq_zero_iff _).mp htr0).resolve_right hlt_top.ne
  obtain ⟨P, hP_ae⟩ := exists_aNullPolySpace_ae_eq_of_aTotalVariationOn_eq_zero hA hΩconn
    (L1.integrable_coeFn w_lim) hw_lim_tv
  have hw_lim_eq : w_lim = (bvaOfNullPoly hΩb P).toLp :=
    Lp.ext (hP_ae.trans (coeFn_bvaOfNullPoly hΩb P).symm)
  have hPi_wlim_self : PiCLM w_lim = w_lim := by
    rw [hw_lim_eq, subsetNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp,
      subsetNullspaceProjectionL_bvaOfNullPoly]
  have hPi_wlim_zero : PiCLM w_lim = 0 := by
    have h1 := ((PiCLM.continuous.tendsto w_lim).comp hw_conv).congr fun k ↦ hw_proj (φ k)
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  rw [hPi_wlim_self] at hPi_wlim_zero
  rw [hPi_wlim_zero, norm_zero] at hw_lim_norm
  exact zero_ne_one hw_lim_norm

end UniformPoincare

end Papers.arxiv_2112_06019
