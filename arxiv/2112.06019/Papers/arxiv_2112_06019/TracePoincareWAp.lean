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

public import PaperLib.Analysis.OperatorBV.Korn
import Papers.arxiv_2112_06019.Defs
public import Papers.arxiv_2112_06019.Poincare

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Trace-Style Poincaré Inequality on $W^{\mathbb{A}, p}(\Omega)$ (Corollary 9, `arXiv:2112.06019`)

This module formalizes Corollary 9 and the accompanying
trace uniqueness remark (lines 828--847) of Pascal Steinke's *Inequalities for
$\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Trace uniqueness on $W^{\mathbb{A}, p}(\Omega)$ (`trace_unique_for_wap`, lines 841--843)**:
   for $1 < p < \infty$ and $\Gamma \subseteq \overline{\Omega}$, the continuous linear trace
   operator $W^{\mathbb{A}, p}(\Omega) \to L^p(\Gamma, \mathcal{H}^{d-1}; V)$ extending continuous
   boundary restriction is unique (`wapHypersurfaceTraceCLM`).
2. **Hypersurface nullspace projection on $L^p(\Gamma)$ (`hypersurfaceNullspaceProjectionLpL`,
   `hypersurfaceNullspaceProjectionLpCLM`)**: extending the $L^2(\Gamma)$-orthogonal projection
   onto $\mathcal{N}(\mathbb{A})$ to $L^p(\Gamma) \to L^p(\Omega)$.
3. **Corollary 9 (`trace_poincare_inequality_p`)**:
   for $1 < p < \infty$, an open, bounded, connected Lipschitz domain $\Omega \subset \mathbb{R}^d$,
   a nonempty Lipschitz hypersurface $\Gamma \subseteq \overline{\Omega}$, and $\mathbb{C}$-elliptic
   $\mathbb{A}$, there exists $C > 0$ such that
   $$\|u - \Pi_\Gamma \mathrm{tr}(u)\|_{L^p(\Omega)} \le C \, \|\mathbb{A} u\|_{L^p(\Omega)}$$
   for all $u \in W^{\mathbb{A}, p}(\Omega)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section TracePoincareWAp

/-- **Section 3.3 Remark (lines 841--843, uniqueness of the $W^{\mathbb{A}, p}$ trace on
$\Gamma$)**: for $1 < p < \infty$, an open bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$,
a Lipschitz hypersurface $\Gamma \subseteq \overline{\Omega}$, and $\mathbb{C}$-elliptic
$\mathbb{A}$, any continuous linear operator $T : W^{\mathbb{A}, p}(\Omega) \to L^p(\Gamma; V)$
agreeing $\mathcal{H}^{d-1}\llcorner\Gamma$-a.e. with classical restriction on
$W^{\mathbb{A}, p}(\Omega) \cap C(\overline{\Omega}; V)$ equals `wapHypersurfaceTraceCLM`. -/
theorem trace_unique_for_wap {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (T : WAp A volume Ω p →L[ℝ]
      Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ))
    (hT : ∀ (u : WAp A volume Ω p) (f : EuclideanSpace ℝ (Fin d) → V),
      ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      (u : EuclideanSpace ℝ (Fin d) → V) =ᵐ[volume.restrict Ω] f →
      (T u : EuclideanSpace ℝ (Fin d) → V)
        =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f) :
    T = wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ
      ((isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset hΓΩ) :=
  eq_wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ
    ((isBoundedLipschitzDomain_iff.mp hΩ).1.closure.subset hΓΩ) hΓΩ T hT

/-- Canonical embedding of $P \in \mathcal{N}(\mathbb{A})$ into $W^{\mathbb{A}, p}(\Omega)$ on a
bounded open set $\Omega$, with weak $\mathbb{A}$-derivative $0$. -/
def wapOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (p : ℝ≥0∞) (P : aNullPolySpace A) :
    WAp A volume Ω p :=
  WAp.ofFunction (P : E → V) <| by
    have _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
      isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
    have hsuppΩ : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ Metric.closedBall 0 R := by
      obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
      exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
    have hP_lp : MemLp (P : E → V) p (volume.restrict (Ω : Set E)) :=
      aNullPolySpace.memLp_of_ae_mem_closedBall hsuppΩ p P
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (P : E → V) :=
      (contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)
    have hAP0 : firstOrderApply A (P : E → V) = 0 :=
      funext ((mem_aNullPolySpace_iff A (P : E → V)).mp P.2).2
    have hAP_lp : MemLp (firstOrderApply A (P : E → V)) p (volume.restrict (Ω : Set E)) := by
      rw [hAP0]; exact MemLp.zero
    exact MemWAp.of_contDiffOn hcd1.contDiffOn hP_lp hAP_lp

theorem coeFn_wapOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (p : ℝ≥0∞) (P : aNullPolySpace A) :
    (wapOfNullPoly hΩb p P : E → V) =ᵐ[volume.restrict (Ω : Set E)] (P : E → V) :=
  WAp.coeFn_ofFunction (P : E → V) _

theorem weakDerivLp_wapOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (p : ℝ≥0∞) (P : aNullPolySpace A) :
    (wapOfNullPoly hΩb p P).weakDerivLp = 0 := by
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (P : E → V) :=
    (contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)
  have hAP0 : firstOrderApply A (P : E → V) = (0 : E → W) :=
    funext ((mem_aNullPolySpace_iff A (P : E → V)).mp P.2).2
  have hw0 : HasWeakFirstOrderDerivOn A volume Ω (wapOfNullPoly hΩb p P : E → V) (0 : E → W) :=
    (hasWeakFirstOrderDerivOn_of_contDiffOn hcd1.contDiffOn).congr_ae
      (coeFn_wapOfNullPoly hΩb p P).symm (by rw [hAP0])
  exact ((wapOfNullPoly hΩb p P).weakDerivLp_eq_of_hasWeakFirstOrderDerivOn hw0 MemLp.zero).trans
    (Lp.ext (MemLp.zero.coeFn_toLp.trans (Lp.coeFn_zero W p (volume.restrict (Ω : Set E))).symm))

/-- Hypersurface nullspace projection $L^p(\Gamma, \mathcal{H}^{d-1}; V) \to
\mathcal{N}(\mathbb{A})$ for $1 \le p \le \infty$. -/
def hypersurfaceNullspaceProjectionLpL {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) →ₗ[ℝ]
      aNullPolySpace A :=
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  let _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  let hsuppΓ : ∃ R : ℝ, ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem hΓ.measurableSet).mono fun x hx ↦ hR hx⟩
  let hinjΓ := injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface hA hΓ hΓne hΓb hsuppΓ
  nullspaceProjectionL hA σ hsuppΓ hinjΓ p

/-- Bounded linear hypersurface nullspace projection from $L^p(\Gamma, \mathcal{H}^{d-1}; V)$ into
$L^p(\Omega; V)$ for $1 \le p \le \infty$. -/
def hypersurfaceNullspaceProjectionLpCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) →L[ℝ]
      Lp V p (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  let _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let hsuppΓ : ∃ R : ℝ, ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem hΓ.measurableSet).mono fun x hx ↦ hR hx⟩
  let hsuppΩ : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
  let hinjΓ := injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface hA hΓ hΓne hΓb hsuppΓ
  nullspaceProjectionCLM hA hsuppΓ hinjΓ hsuppΩ p

theorem hypersurfaceNullspaceProjectionLpCLM_eq_wapOfNullPoly_toLp {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : Lp V p ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ)) :
    hypersurfaceNullspaceProjectionLpCLM hA hΓ hΓne hΓb hΩb p w =
      (wapOfNullPoly hΩb p (hypersurfaceNullspaceProjectionLpL hA hΓ hΓne hΓb p w)).toLp := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  have _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hsuppΩ : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
  apply Lp.ext
  have h1 : (hypersurfaceNullspaceProjectionLpCLM hA hΓ hΓne hΓb hΩb p w : E → V)
      =ᵐ[volume.restrict (Ω : Set E)]
      (hypersurfaceNullspaceProjectionLpL hA hΓ hΓne hΓb p w : E → V) := by
    dsimp only [hypersurfaceNullspaceProjectionLpCLM, hypersurfaceNullspaceProjectionLpL]
    rw [nullspaceProjectionCLM_apply]
    exact aNullPolySpace.coeFn_toLpL hsuppΩ p _
  exact h1.trans (coeFn_wapOfNullPoly hΩb p _).symm

theorem hypersurfaceNullspaceProjectionLpL_wapHypersurfaceTraceCLM_wapOfNullPoly
    {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (P : aNullPolySpace A) :
    hypersurfaceNullspaceProjectionLpL hA hΓ hΓne hΓb p
      (wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb
        (wapOfNullPoly (isBoundedLipschitzDomain_iff.mp hΩ).1 p P)) = P := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  have _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  let hsuppΓ : ∃ R : ℝ, ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem hΓ.measurableSet).mono fun x hx ↦ hR hx⟩
  let hinjΓ := injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface hA hΓ hΓne hΓb hsuppΓ
  have htr_eq : wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb
      (wapOfNullPoly (isBoundedLipschitzDomain_iff.mp hΩ).1 p P) =
      aNullPolySpace.toLpL A σ hsuppΓ p P := by
    apply Lp.ext
    exact (wapHypersurfaceTraceCLM_ae_eq_of_continuousOn hA hΩ hp1 hptop hΓ hΓb hΓΩ
      (contDiff_of_mem_aNullPolySpace P.2).continuous.continuousOn
      (coeFn_wapOfNullPoly (isBoundedLipschitzDomain_iff.mp hΩ).1 p P)).trans
      (aNullPolySpace.coeFn_toLpL hsuppΓ p P).symm
  dsimp only [hypersurfaceNullspaceProjectionLpL]
  rw [htr_eq]
  exact nullspaceProjectionL_self hA σ hsuppΓ hinjΓ p P

/-- **Corollary 9**: let $1 < p < \infty$, let
$\Omega \subset \mathbb{R}^d$ be an open, bounded, connected Lipschitz domain, let $\Gamma$ be a
nonempty Lipschitz hypersurface with $\Gamma \subseteq \overline{\Omega}$, and let $\mathbb{A}$ be
$\mathbb{C}$-elliptic. Then there exists $C > 0$ such that
$$\|u - \Pi_\Gamma \mathrm{tr}(u)\|_{L^p(\Omega)} \le C \, \|\mathbb{A} u\|_{L^p(\Omega)}$$
for all $u \in W^{\mathbb{A}, p}(\Omega)$. -/
theorem trace_poincare_inequality_p {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hptop : p ≠ (∞ : ℝ≥0∞))
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓΩ : Γ ⊆ closure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1
    let hΓb : Bornology.IsBounded Γ := hΩb.closure.subset hΓΩ
    ∃ C : ℝ, 0 < C ∧ ∀ u : WAp A volume Ω p,
      ‖u.toLp - hypersurfaceNullspaceProjectionLpCLM hA hΓ hΓne hΓb hΩb p
          (wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb u)‖ ≤
        C * ‖u.weakDerivLp‖ := by
  intro hΩb hΓb
  let E := EuclideanSpace ℝ (Fin d)
  let νΩ : Measure E := volume.restrict (Ω : Set E)
  have _ : IsFiniteMeasure νΩ := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let tr_p := wapHypersurfaceTraceCLM hA hΩ hp1 hptop hΓ hΓb
  let PiL := hypersurfaceNullspaceProjectionLpL hA hΓ hΓne hΓb p
  let PiCLM := hypersurfaceNullspaceProjectionLpCLM hA hΓ hΓne hΓb hΩb p
  let Q_op : WAp A volume Ω p →L[ℝ] Lp V p νΩ := PiCLM.comp tr_p
  have hQ_eq (v : WAp A volume Ω p) : Q_op v = (wapOfNullPoly hΩb p (PiL (tr_p v))).toLp :=
    hypersurfaceNullspaceProjectionLpCLM_eq_wapOfNullPoly_toLp hA hΓ hΓne hΓb hΩb p (tr_p v)
  by_contra! hcontra
  choose u_n hu_n using fun n : ℕ ↦ hcontra ((n : ℝ) + 1) (by positivity)
  let P_n (n : ℕ) : aNullPolySpace A := PiL (tr_p (u_n n))
  let d_n (n : ℕ) : ℝ := ‖(u_n n).toLp - Q_op (u_n n)‖
  have hd_pos (n : ℕ) : 0 < d_n n :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (norm_nonneg _)) (hu_n n)
  let w_n (n : ℕ) : WAp A volume Ω p := (d_n n)⁻¹ • (u_n n - wapOfNullPoly hΩb p (P_n n))
  have hw_toLp (n : ℕ) : (w_n n).toLp = (d_n n)⁻¹ • ((u_n n).toLp - Q_op (u_n n)) := by
    rw [WAp.toLp_smul, WAp.toLp_sub, hQ_eq]
  have hw_norm (n : ℕ) : ‖(w_n n).toLp‖ = 1 := by
    rw [hw_toLp n, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos n).le)]
    exact inv_mul_cancel₀ (hd_pos n).ne'
  have hw_wd (n : ℕ) : ‖(w_n n).weakDerivLp‖ < ((n : ℝ) + 1)⁻¹ := by
    rw [WAp.weakDerivLp_smul, WAp.weakDerivLp_sub, weakDerivLp_wapOfNullPoly, sub_zero,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos n).le)]
    have hprod : ((d_n n)⁻¹ * ‖(u_n n).weakDerivLp‖) * ((n : ℝ) + 1) < 1 := by
      have h1 : (((n : ℝ) + 1) * ‖(u_n n).weakDerivLp‖) * (d_n n)⁻¹ < d_n n * (d_n n)⁻¹ :=
        mul_lt_mul_of_pos_right (hu_n n) (inv_pos.mpr (hd_pos n))
      rw [mul_inv_cancel₀ (hd_pos n).ne'] at h1
      linarith
    have h2 := mul_lt_mul_of_pos_right hprod (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))
    rwa [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one, one_mul] at h2
  have hw_ball (n : ℕ) : w_n n ∈ Metric.closedBall (0 : WAp A volume Ω p) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right, WAp.norm_def, hw_norm n]
    have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ 1 := by
      have hmul : ((n : ℝ) + 1) * ((n : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      nlinarith
    linarith [hw_wd n]
  have hw_proj (n : ℕ) : Q_op (w_n n) = 0 := by
    change Q_op ((d_n n)⁻¹ • (u_n n - wapOfNullPoly hΩb p (P_n n))) = 0
    rw [map_smul, map_sub, hQ_eq (u_n n), hQ_eq (wapOfNullPoly hΩb p (P_n n))]
    dsimp only [PiL, tr_p, hΩb]
    rw [hypersurfaceNullspaceProjectionLpL_wapHypersurfaceTraceCLM_wapOfNullPoly hA hΩ hp1 hptop
      hΓ hΓne hΓb hΓΩ (P_n n), sub_self, smul_zero]
  have hK : IsCompact (closure ((WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p)) ''
      Metric.closedBall (0 : WAp A volume Ω p) 2)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall
      (WAp.toLpCLM (A := A) (μ := volume) (Ω := Ω) (p := p)).toLinearMap (by norm_num)).mp
      (wap_isCompactOperator_toLpCLM hA hΩ hp1 hptop)
  obtain ⟨w_lim, -, φ, hφ_mono, hw_conv₀⟩ :=
    hK.tendsto_subseq fun n ↦ subset_closure ⟨w_n n, hw_ball n, rfl⟩
  have hw_conv : Tendsto (fun k ↦ (w_n (φ k)).toLp) atTop (𝓝 w_lim) :=
    hw_conv₀.congr fun k ↦ WAp.toLpCLM_apply (w_n (φ k))
  have hw_lim_norm : ‖w_lim‖ = 1 := by
    have h1 : Tendsto (fun k ↦ ‖(w_n (φ k)).toLp‖) atTop (𝓝 ‖w_lim‖) := hw_conv.norm
    simp_rw [hw_norm] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div ((n : ℝ) + 1)
    exact hbase.comp hφ_mono.tendsto_atTop
  have hwd_norm_zero : Tendsto (fun k ↦ ‖(w_n (φ k)).weakDerivLp‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hw_wd (φ k)).le) hinv_tendsto
  let exp_r : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / p.toReal
  let C_hold : ℝ≥0∞ := νΩ Set.univ ^ exp_r
  have hC_hold_ne_top : C_hold ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    have hp_ge1 : (1 : ℝ) ≤ p.toReal :=
      (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr Fact.out
    have hinv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_ge1 (by positivity)
    simp only [exp_r, ENNReal.toReal_one, div_one]; linarith) (measure_ne_top νΩ Set.univ)
  have hw_lim_tv : aTotalVariationOn A volume Ω (w_lim : E → V) = 0 := by
    have hL1_diff : Tendsto (fun k ↦ ∫⁻ x in (Ω : Set E),
        ‖(w_n (φ k) : E → V) x - (w_lim : E → V) x‖ₑ ∂volume) atTop (𝓝 0) := by
      have hp_edist : Tendsto (fun k ↦ eLpNorm ((w_n (φ k)).toLp - w_lim : Lp V p νΩ) p νΩ)
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun k ↦ ‖(w_n (φ k)).toLp - w_lim‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hw_conv
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal h1).congr fun k ↦ by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have hmul0 := ENNReal.Tendsto.mul_const hp_edist (Or.inr hC_hold_ne_top)
      rw [zero_mul] at hmul0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
        (fun _ ↦ zero_le) fun k ↦ ?_
      have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        (Lp.aestronglyMeasurable ((w_n (φ k)).toLp - w_lim))
      rw [eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)] at hle
      refine (lintegral_congr_ae ?_).le.trans hle
      filter_upwards [Lp.coeFn_sub (w_n (φ k)).toLp w_lim] with x hx
      rw [hx, Pi.sub_apply]
    have htv_k_zero : Tendsto (fun k ↦ aTotalVariationOn A volume Ω (w_n (φ k) : E → V))
        atTop (𝓝 0) := by
      have hp_wd : Tendsto (fun k ↦ eLpNorm ((w_n (φ k)).weakDerivLp : E → W) p νΩ)
          atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using
          (ENNReal.tendsto_ofReal hwd_norm_zero).congr fun k ↦ by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      have hmul0 := ENNReal.Tendsto.mul_const hp_wd (Or.inr hC_hold_ne_top)
      rw [zero_mul] at hmul0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul0
        (fun _ ↦ zero_le) fun k ↦ ?_
      rw [(w_n (φ k)).hasWeakFirstOrderDerivOn_weakDerivLp.aTotalVariationOn_eq_setLIntegral_enorm,
        ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable (w_n (φ k)).weakDerivLp)]
      exact eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ p)
        (Lp.aestronglyMeasurable (w_n (φ k)).weakDerivLp)
    have hliminf := aTotalVariationOn_le_liminf (A := A)
      (.of_forall fun k ↦ IntegrableOn.locallyIntegrableOn
        ((Lp.memLp (w_n (φ k)).toLp).integrable Fact.out))
      (IntegrableOn.locallyIntegrableOn ((Lp.memLp w_lim).integrable Fact.out)) fun K _ hKΩ ↦
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1_diff
          (fun _ ↦ zero_le) fun _ ↦ lintegral_mono_set hKΩ
    rw [htv_k_zero.liminf_eq, le_zero_iff] at hliminf
    exact hliminf
  obtain ⟨P, hP_ae⟩ := exists_aNullPolySpace_ae_eq_of_aTotalVariationOn_eq_zero hA hΩconn
    ((Lp.memLp w_lim).integrable Fact.out) hw_lim_tv
  let u_lim : WAp A volume Ω p := wapOfNullPoly hΩb p P
  have hu_lim_toLp : u_lim.toLp = w_lim :=
    Lp.ext ((coeFn_wapOfNullPoly hΩb p P).trans hP_ae.symm)
  have hw_wap_conv : Tendsto (fun k ↦ w_n (φ k)) atTop (𝓝 u_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum0 := (tendsto_iff_norm_sub_tendsto_zero.mp hw_conv).add hwd_norm_zero
    rw [add_zero] at hsum0
    refine hsum0.congr fun k ↦ ?_
    rw [WAp.norm_def, WAp.toLp_sub, hu_lim_toLp, WAp.weakDerivLp_sub]
    dsimp only [u_lim]
    rw [weakDerivLp_wapOfNullPoly, sub_zero]
  have hQ_lim_zero : Q_op u_lim = 0 := by
    have h1 := ((Q_op.continuous.tendsto u_lim).comp hw_wap_conv).congr fun k ↦ hw_proj (φ k)
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hQ_lim_self : Q_op u_lim = w_lim := by
    rw [hQ_eq u_lim]
    dsimp only [u_lim, PiL, tr_p, hΩb]
    rw [hypersurfaceNullspaceProjectionLpL_wapHypersurfaceTraceCLM_wapOfNullPoly hA hΩ hp1 hptop
      hΓ hΓne hΓb hΓΩ P]
    exact hu_lim_toLp
  rw [hQ_lim_self] at hQ_lim_zero
  rw [hQ_lim_zero, norm_zero] at hw_lim_norm
  exact zero_ne_one hw_lim_norm

end TracePoincareWAp

end Papers.arxiv_2112_06019
