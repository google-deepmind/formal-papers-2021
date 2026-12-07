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
public import Papers.arxiv_2112_06019.Poincare
public import Papers.arxiv_2112_06019.ScalingNullspace

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Trace-Style Poincaré Inequality for $\mathrm{BV}^{\mathbb{A}}$ (Section 3.3, Theorem 8)

This module formalizes Section 3.3 through Theorem 8 of Pascal Steinke's *Inequalities for
$\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`), while the ball radius scaling remark,
Corollary 9 ($W^{\mathbb{A}, p}$), and Section 3.4 are placed in `BallScaling.lean`,
`TracePoincareWAp.lean`, and `Sobolev.lean`:

1. **Proposition 6 (`characterization_of_r_ellipticity`)**: assuming $\mathcal{N}(\mathbb{A})$
consists of
   real-analytic functions, $\mathbb{A}$ is $\mathbb{R}$-elliptic iff no nonzero
   $f \in \mathcal{N}(\mathbb{A})$ vanishes on a nonempty Lipschitz hypersurface $\Gamma$.
2. **Remark 7 (`subdomainTraceCLM`, `subdomainTraceCLM_ae_eq_of_continuousOn`,
   `choice_of_trace_left_right_example`)**: defining the trace on
   $\Gamma \subseteq \partial(\Omega \cap \omega)$ via restriction to $\Omega \cap \omega$ (repaired
   boundary containment; see `README.md` `## Formalization Notes` §2), and witnessing
   non-uniqueness of left vs. right traces for $\mathbf{1}_{(0, 1)} \in \mathrm{BV}(-1, 1)$ at
   $\Gamma = \{0\}$.
3. **Figure 1 (`figure_for_gamma_witness`)**: witnessing the Figure 1
   geometry $\Gamma \subseteq \partial(\Omega \cap \omega)$ on $B(c, 3/2) \subset \mathbb{R}^2$.
4. **Theorem 8 (`trace_poincare_inequality_for_bva`)**:
   the trace-style Poincaré inequality $\|u - \Pi_\Gamma \mathrm{tr}(u)\|_{L^1(\Omega)} \le
   C |\mathbb{A} u|(\Omega)$ on $\mathrm{BV}^{\mathbb{A}}(\Omega)$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV PaperLib.OperatorBV
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section REllipticityAndTraceChoice

/-- **Proposition 6**: assuming the distributional
nullspace of $\mathbb{A}$ consists of real-analytic functions, $\mathbb{A}$ is $\mathbb{R}$-elliptic
if and only if for every nonempty Lipschitz hypersurface $\Gamma \subset \mathbb{R}^d$ and every
nonzero nullspace element $f \in \mathcal{N}(\mathbb{A}) \setminus \{0\}$, the restriction
$f|_\Gamma$ is not identically zero. -/
theorem characterization_of_r_ellipticity {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : HasAnalyticNullspace A) :
    IsEllipticSymbol A ↔
      ∀ (Γ : Set (EuclideanSpace ℝ (Fin d))), IsLipschitzHypersurface Γ → Γ.Nonempty →
        ∀ u ∈ aNullspace A, ∀ f : EuclideanSpace ℝ (Fin d) → V, Continuous f →
          u = Distribution.ofFun (⊤ : Opens (EuclideanSpace ℝ (Fin d))) f volume ⊤ →
          f ≠ 0 → ¬ Set.EqOn f 0 Γ := by
  constructor
  · intro _ Γ hΓ hΓne u hu f hf hu_eq hne h0
    exact hne (hA.eq_zero_of_eqOn_zero_isLipschitzHypersurface hΓ hΓne hf (hu_eq ▸ hu) h0)
  · intro _
    exact hA.isEllipticSymbol

/-- **Figure 1 geometry witness (right panel)**: on $d = 2$, taking
$\Omega = \omega = B(c, 3/2)$ and $\Gamma = \{x \in \mathbb{R}^2 : 0 < \langle e_1, x - c \rangle\}
\cap \partial\Omega$ (open upper semicircle arc), every assumption of Theorem 8 holds. -/
theorem figure_for_gamma_witness (c : EuclideanSpace ℝ (Fin 2)) :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₁ : E := EuclideanSpace.basisFun (Fin 2) ℝ 1
    let Ω : Opens E := ⟨Metric.ball c (3 / 2), Metric.isOpen_ball⟩
    let Γ : Set E := {x : E | 0 < ⟪e₁, x - c⟫_ℝ} ∩ frontier (Ω : Set E)
    MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) ∧
    IsConnected (Ω : Set E) ∧
    MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ Ω : Opens E) : Set E) ∧
    IsLipschitzHypersurface Γ ∧
    Γ.Nonempty ∧
    Γ ⊆ frontier ((Ω ⊓ Ω : Opens E) : Set E) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let e₁ : E := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let Ω : Opens E := ⟨Metric.ball c (3 / 2), Metric.isOpen_ball⟩
  let Γ : Set E := {x : E | 0 < ⟪e₁, x - c⟫_ℝ} ∩ frontier (Ω : Set E)
  have hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set E) :=
    isBoundedLipschitzDomain_ball (by norm_num) c (by norm_num)
  have hΩconn : IsConnected (Ω : Set E) :=
    (convex_ball c (3 / 2)).isConnected ⟨c, Metric.mem_ball_self (by norm_num)⟩
  have hΩω : MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ Ω : Opens E) : Set E) := by
    simpa only [inf_idem] using hΩ
  have he₁_norm : ‖e₁‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 1
  have hU_open : IsOpen {x : E | 0 < ⟪e₁, x - c⟫_ℝ} :=
    isOpen_lt continuous_const (continuous_const.inner (continuous_id.sub continuous_const))
  have hfr : frontier (Ω : Set E) = Metric.sphere c (3 / 2) := frontier_ball c (by norm_num)
  have hΓ : IsLipschitzHypersurface Γ := by
    change IsLipschitzHypersurface ({x : E | 0 < ⟪e₁, x - c⟫_ℝ} ∩ frontier (Ω : Set E))
    rw [hfr]
    exact (isLipschitzHypersurface_sphere (by norm_num) c (by norm_num)).inter_open hU_open
  have hΓne : Γ.Nonempty := by
    refine ⟨c + (3 / 2 : ℝ) • e₁, ?_, ?_⟩
    · change 0 < ⟪e₁, (c + (3 / 2 : ℝ) • e₁) - c⟫_ℝ
      rw [add_sub_cancel_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he₁_norm]
      norm_num
    · rw [hfr, Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, he₁_norm]
      norm_num
  have hΓsub : Γ ⊆ frontier ((Ω ⊓ Ω : Opens E) : Set E) := by
    rw [inf_idem]; exact inter_subset_right
  exact ⟨hΩ, hΩconn, hΩω, hΓ, hΓne, hΓsub⟩

/-- **Remark 7 (repaired boundary containment)**: given an open set
$\omega \subset \mathbb{R}^d$ such that $\Omega \cap \omega$ is a bounded Lipschitz domain and a
subset $\Gamma \subseteq \partial(\Omega \cap \omega)$, restricting $u \in \mathrm{BV}^{\mathbb{A}}
(\Omega)$ to $\Omega \cap \omega$, taking its boundary trace on $\partial(\Omega \cap \omega)$, and
restricting to $\Gamma$ defines a bounded linear trace operator
$\mathrm{tr}_\Gamma : \mathrm{BV}^{\mathbb{A}}(\Omega) \to L^1(\Gamma, \mathcal{H}^{d-1}; V)$. -/
def subdomainTraceCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d)))) :
    BVAOn A Ω →L[ℝ] Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) :=
  (Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using Measure.restrict_mono hΓsub le_rfl)).comp
    ((bvaFrontierTraceCLM hA hΩω).comp (BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω)))

theorem subdomainTraceCLM_apply {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVAOn A Ω) :
    subdomainTraceCLM hA hΩω hΓsub u =
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by simpa [one_smul] using Measure.restrict_mono hΓsub le_rfl)
        (bvaFrontierTraceCLM hA hΩω (BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) u)) := by
  rfl

/-- `subdomainTraceCLM` agrees $\mathcal{H}^{d-1}\llcorner\Gamma$-a.e. with any function continuous
on $\overline{\Omega \cap \omega}$ representing $u$ a.e. on $\Omega \cap \omega$. -/
theorem subdomainTraceCLM_ae_eq_of_continuousOn {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))}
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {u : BVAOn A Ω} {f : EuclideanSpace ℝ (Fin d) → V}
    (hf : ContinuousOn f (closure (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : (u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[volume.restrict (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d)))] f) :
    (subdomainTraceCLM hA hΩω hΓsub u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[(μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ] f := by
  have hu_rest : (BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) u : EuclideanSpace ℝ (Fin d) → V)
      =ᵐ[volume.restrict (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d)))] f :=
    (BVA.coeFn_restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) u).trans hu
  have hfr := bvaFrontierTraceCLM_ae_eq_of_continuousOn hA hΩω hf hu_rest
  have h1 := Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa [one_smul] using Measure.restrict_mono hΓsub le_rfl)
    (bvaFrontierTraceCLM hA hΩω (BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) u))
  exact h1.trans (ae_restrict_of_ae_restrict_of_subset hΓsub hfr)

/-- **Remark 7 example (lines 682--683)**: on $d = 1$ with
$\Omega = (-1, 1)$, $\Gamma = \{0\}$, $\omega_- = (-1, 0)$, $\omega_+ = (0, 1)$, and
$u = \mathbf{1}_{(0, 1)} \in \mathrm{BV}(\Omega)$, the trace on $\Gamma$ from the left subdomain
$\omega_-$ equals $0$ whereas the trace from the right subdomain $\omega_+$ equals $1$ (and the two
elements of $L^1(\Gamma, \mathcal{H}^0\llcorner\Gamma)$ are distinct). -/
theorem choice_of_trace_left_right_example :
    let E := EuclideanSpace ℝ (Fin 1)
    let e₀ : E := EuclideanSpace.basisFun (Fin 1) ℝ 0
    let A := gradVecSymbol E
    let hA := isCEllipticSymbol_gradVecSymbol E
    let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let ωL : Opens E := ⟨Metric.ball ((-1 / 2 : ℝ) • e₀) (1 / 2), Metric.isOpen_ball⟩
    let ωR : Opens E := ⟨Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 2), Metric.isOpen_ball⟩
    let Γ : Set E := {(0 : E)}
    ∃ (hΩωL : MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ ωL : Opens E) : Set E))
      (hΩωR : MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ ωR : Opens E) : Set E))
      (hΓL : Γ ⊆ frontier ((Ω ⊓ ωL : Opens E) : Set E))
      (hΓR : Γ ⊆ frontier ((Ω ⊓ ωR : Opens E) : Set E))
      (hu : MemBVA A volume Ω ((ωR : Set E).indicator fun _ ↦ (1 : ℝ))),
      let u : BVAOn A Ω := BVA.ofFunction _ hu
      ((subdomainTraceCLM hA hΩωL hΓL u : E → ℝ)
        =ᵐ[(μHE[1 - 1] : Measure E).restrict Γ] fun _ ↦ (0 : ℝ)) ∧
      ((subdomainTraceCLM hA hΩωR hΓR u : E → ℝ)
        =ᵐ[(μHE[1 - 1] : Measure E).restrict Γ] fun _ ↦ (1 : ℝ)) ∧
      subdomainTraceCLM hA hΩωL hΓL u ≠ subdomainTraceCLM hA hΩωR hΓR u := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 1)
  let e₀ : E := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let A := gradVecSymbol E
  let hA := isCEllipticSymbol_gradVecSymbol E
  let Ω : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let ωL : Opens E := ⟨Metric.ball ((-1 / 2 : ℝ) • e₀) (1 / 2), Metric.isOpen_ball⟩
  let ωR : Opens E := ⟨Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 2), Metric.isOpen_ball⟩
  let Γ : Set E := {(0 : E)}
  have hnorm_fin1 (x : E) : ‖x‖ = |x.ofLp 0| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
  have he₀_zero : e₀.ofLp 0 = 1 := by simp [e₀, EuclideanSpace.basisFun_apply]
  have hball_iff (c r : ℝ) (x : E) : x ∈ Metric.ball (c • e₀) r ↔ |x.ofLp 0 - c| < r := by
    rw [Metric.mem_ball, dist_eq_norm, hnorm_fin1]
    have h0 : (x - c • e₀).ofLp 0 = x.ofLp 0 - c := by
      change x.ofLp 0 - c * e₀.ofLp 0 = x.ofLp 0 - c; rw [he₀_zero, mul_one]
    rw [h0]
  have hinterL : ((Ω ⊓ ωL : Opens E) : Set E) = (ωL : Set E) := by
    ext x; refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
    change x ∈ Metric.ball (0 : E) 1
    rw [← zero_smul ℝ e₀, hball_iff, sub_zero]
    have hxL := (hball_iff (-1 / 2) (1 / 2) x).mp hx
    rw [abs_lt] at hxL ⊢; constructor <;> linarith
  have hinterR : ((Ω ⊓ ωR : Opens E) : Set E) = (ωR : Set E) := by
    ext x; refine ⟨fun h ↦ h.2, fun hx ↦ ⟨?_, hx⟩⟩
    change x ∈ Metric.ball (0 : E) 1
    rw [← zero_smul ℝ e₀, hball_iff, sub_zero]
    have hxR := (hball_iff (1 / 2) (1 / 2) x).mp hx
    rw [abs_lt] at hxR ⊢; constructor <;> linarith
  have hωR_lip : MeasureTheory.IsBoundedLipschitzDomain (ωR : Set E) :=
    isBoundedLipschitzDomain_ball one_pos ((1 / 2 : ℝ) • e₀) (by norm_num)
  have hΩωL : MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ ωL : Opens E) : Set E) := by
    rw [hinterL]; exact isBoundedLipschitzDomain_ball one_pos ((-1 / 2 : ℝ) • e₀) (by norm_num)
  have hΩωR : MeasureTheory.IsBoundedLipschitzDomain ((Ω ⊓ ωR : Opens E) : Set E) := by
    rw [hinterR]; exact hωR_lip
  have hΓL : Γ ⊆ frontier ((Ω ⊓ ωL : Opens E) : Set E) := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx, hinterL]
    change (0 : E) ∈ frontier (Metric.ball ((-1 / 2 : ℝ) • e₀) (1 / 2))
    rw [frontier_ball _ (by norm_num), Metric.mem_sphere, dist_eq_norm, zero_sub, norm_neg,
      norm_smul, hnorm_fin1, he₀_zero]
    norm_num
  have hΓR : Γ ⊆ frontier ((Ω ⊓ ωR : Opens E) : Set E) := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx, hinterR]
    change (0 : E) ∈ frontier (Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 2))
    rw [frontier_ball _ (by norm_num), Metric.mem_sphere, dist_eq_norm, zero_sub, norm_neg,
      norm_smul, hnorm_fin1, he₀_zero]
    norm_num
  let one_ωR : BVAOn A ωR := bvaOfNullPoly isBounded_ball
    ⟨fun _ ↦ 1, (mem_aNullPolySpace_iff A _).mpr
      ⟨⟨0, const_mem_polyMapSubmodule 1 0⟩, fun x ↦ firstOrderApply_const A 1 x⟩⟩
  have hu_top : MemBVA A volume (⊤ : Opens E) ((ωR : Set E).indicator fun _ ↦ (1 : ℝ)) := by
    have h1 := memBVA_top_indicator_bva hA hωR_lip one_ωR
    have hae_top : ((ωR : Set E).indicator (one_ωR : E → ℝ)) =ᵐ[volume.restrict (⊤ : Opens E)]
        ((ωR : Set E).indicator fun _ ↦ (1 : ℝ)) := by
      have haeR : (one_ωR : E → ℝ) =ᵐ[volume.restrict (ωR : Set E)] fun _ ↦ (1 : ℝ) :=
        coeFn_bvaOfNullPoly isBounded_ball _
      rw [Opens.coe_top, Measure.restrict_univ]
      filter_upwards [ae_imp_of_ae_restrict haeR] with x hx
      by_cases hxR : x ∈ (ωR : Set E)
      · simp [hxR, hx hxR]
      · simp [hxR]
    exact memBVA_iff.mpr ⟨h1.integrableOn.congr hae_top,
      aTotalVariationOn_congr_ae (A := A) hae_top ▸ h1.aTotalVariationOn_lt_top⟩
  have hu : MemBVA A volume Ω ((ωR : Set E).indicator fun _ ↦ (1 : ℝ)) := hu_top.mono le_top
  let u : BVAOn A Ω := BVA.ofFunction _ hu
  have huL : (u : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ ωL : Opens E) : Set E)] fun _ ↦ 0 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inf_le_left : (Ω ⊓ ωL : Set E) ⊆ Ω)
      (BVA.coeFn_ofFunction _ hu), ae_restrict_mem (Ω ⊓ ωL).isOpen.measurableSet] with x hx1 hx2
    rw [hx1]
    have hxL := (hball_iff (-1 / 2) (1 / 2) x).mp hx2.2
    have hnotR : x ∉ (ωR : Set E) := by
      change ¬ x ∈ Metric.ball ((1 / 2 : ℝ) • e₀) (1 / 2)
      rw [hball_iff]
      rw [abs_lt] at hxL ⊢; push Not; intro hge; linarith
    exact Set.indicator_of_notMem hnotR _
  have huR : (u : E → ℝ) =ᵐ[volume.restrict ((Ω ⊓ ωR : Opens E) : Set E)] fun _ ↦ 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (inf_le_left : (Ω ⊓ ωR : Set E) ⊆ Ω)
      (BVA.coeFn_ofFunction _ hu), ae_restrict_mem (Ω ⊓ ωR).isOpen.measurableSet] with x hx1 hx2
    rw [hx1]
    exact Set.indicator_of_mem hx2.2 _
  have htrL := subdomainTraceCLM_ae_eq_of_continuousOn hA hΩωL hΓL continuousOn_const huL
  have htrR := subdomainTraceCLM_ae_eq_of_continuousOn hA hΩωR hΓR continuousOn_const huR
  refine ⟨hΩωL, hΩωR, hΓL, hΓR, hu, htrL, htrR, fun heq ↦ ?_⟩
  have hae01 :
      (fun _ : E ↦ (0 : ℝ)) =ᵐ[(μHE[1 - 1] : Measure E).restrict Γ] fun _ ↦ (1 : ℝ) := by
    refine htrL.symm.trans ?_
    rw [heq]
    exact htrR
  have hΓ_pos : 0 < ((μHE[1 - 1] : Measure E).restrict Γ) Set.univ := by
    rw [Measure.restrict_apply_univ]
    have hhyp : IsLipschitzHypersurface Γ := by
      have h := isLipschitzHypersurface_hyperplane
        (norm_pos_iff.mp (by rw [(EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0]; norm_num :
          0 < ‖e₀‖)) 0
      convert h using 1
      ext x
      change x = 0 ↔ ⟪e₀, x⟫_ℝ = 0
      constructor
      · rintro rfl; exact inner_zero_right e₀
      · intro hx0; ext i; fin_cases i
        rw [PiLp.inner_apply, Fin.sum_univ_one] at hx0
        simpa [he₀_zero] using hx0
    simpa using hhyp.hausdorffMeasure_inter_open_pos isOpen_univ ⟨0, trivial, rfl⟩
  have h01 : ∀ᵐ _ ∂((μHE[1 - 1] : Measure E).restrict Γ), False :=
    hae01.mono fun _ h ↦ zero_ne_one h
  have hΓ_zero : ((μHE[1 - 1] : Measure E).restrict Γ) Set.univ = 0 := by
    simpa using ae_iff.mp h01
  exact hΓ_pos.ne' hΓ_zero

end REllipticityAndTraceChoice

section TracePoincare

/-- **Section 3.3 hypersurface nullspace projection ($\Pi_\Gamma w \in \mathcal{N}(\mathbb{A})$)**:
for a $\mathbb{C}$-elliptic symbol $\mathbb{A}$ and a nonempty bounded Lipschitz hypersurface
$\Gamma \subset \mathbb{R}^d$, the $L^2(\Gamma, \mathcal{H}^{d-1})$-orthogonal projection onto
$\mathcal{N}(\mathbb{A})$ extended to $L^1(\Gamma, \mathcal{H}^{d-1}; V) \to
\mathcal{N}(\mathbb{A})$. -/
def hypersurfaceNullspaceProjectionL {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ) :
    Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) →ₗ[ℝ]
      aNullPolySpace A :=
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  let _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  let hsuppΓ : ∃ R : ℝ, ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem hΓ.measurableSet).mono fun x hx ↦ hR hx⟩
  let hinjΓ := injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface hA hΓ hΓne hΓb hsuppΓ
  nullspaceProjectionL hA σ hsuppΓ hinjΓ 1

/-- Variational $L^2(\Gamma, \mathcal{H}^{d-1})$-orthogonality characterization of
`hypersurfaceNullspaceProjectionL`. -/
theorem hypersurfaceNullspaceProjectionL_eq_iff {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    (w : Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ))
    (P : aNullPolySpace A) :
    hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb w = P ↔
      ∀ Q : aNullPolySpace A,
        ∫ x in Γ, ⟪(P : EuclideanSpace ℝ (Fin d) → V) x, (Q : _ → V) x⟫_ℝ ∂μHE[d - 1] =
          ∫ x in Γ, ⟪(w : EuclideanSpace ℝ (Fin d) → V) x, (Q : _ → V) x⟫_ℝ ∂μHE[d - 1] := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  have _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  let hsuppΓ : ∃ R : ℝ, ∀ᵐ x ∂σ, x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΓb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem hΓ.measurableSet).mono fun x hx ↦ hR hx⟩
  let hinjΓ := injective_aNullPolySpace_toLpL_of_isLipschitzHypersurface hA hΓ hΓne hΓb hsuppΓ
  exact nullspaceProjectionL_eq_iff hA σ hsuppΓ hinjΓ w P

/-- **Section 3.3 Remark (line 734)**: bounded linear operator realization of $\Pi_\Gamma$ from
$L^1(\Gamma, \mathcal{H}^{d-1}; V)$ into $L^1(\Omega; V)$ on a bounded open set $\Omega$. -/
def hypersurfaceNullspaceProjectionCLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ) →L[ℝ]
      Lp V 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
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
  nullspaceProjectionCLM hA hsuppΓ hinjΓ hsuppΩ 1

theorem hypersurfaceNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (w : Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict Γ)) :
    hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb hΩb w =
      (bvaOfNullPoly hΩb (hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb w)).toLp := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : Measure E := (μHE[d - 1] : Measure E).restrict Γ
  have _ : IsFiniteMeasure σ := hΓ.isFiniteMeasure_restrict_of_isBounded hΓb
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  have hsuppΩ : ∃ R : ℝ, ∀ᵐ x ∂volume.restrict (Ω : Set E), x ∈ Metric.closedBall 0 R := by
    obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
    exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
  apply Lp.ext
  have h1 : (hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb hΩb w : E → V)
      =ᵐ[volume.restrict (Ω : Set E)]
      (hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb w : E → V) := by
    dsimp only [hypersurfaceNullspaceProjectionCLM, hypersurfaceNullspaceProjectionL]
    rw [nullspaceProjectionCLM_apply]
    exact aNullPolySpace.coeFn_toLpL hsuppΩ 1 _
  exact h1.trans (coeFn_bvaOfNullPoly hΩb _).symm

theorem hypersurfaceNullspaceProjectionL_subdomainTraceCLM_bvaOfNullPoly {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty) (hΓb : Bornology.IsBounded Γ)
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    (P : aNullPolySpace A) :
    hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb
      (subdomainTraceCLM hA hΩω hΓsub (bvaOfNullPoly hΩb P)) = P := by
  rw [hypersurfaceNullspaceProjectionL_eq_iff]
  intro Q
  have htr_ae := subdomainTraceCLM_ae_eq_of_continuousOn hA hΩω hΓsub
    (contDiff_of_mem_aNullPolySpace P.2).continuous.continuousOn
    (ae_restrict_of_ae_restrict_of_subset
      (inf_le_left : (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))) ⊆ Ω)
      (coeFn_bvaOfNullPoly hΩb P))
  refine integral_congr_ae ?_
  filter_upwards [htr_ae] with x hx
  rw [hx]

/-- **Theorem 8 (repaired boundary containment)**:
let $\Omega \subset \mathbb{R}^d$ be an open, bounded, connected Lipschitz domain, let
$\omega \subset \mathbb{R}^d$ be an open set such that $\Omega \cap \omega$ is a bounded Lipschitz
domain, let $\Gamma \subseteq \partial(\Omega \cap \omega)$ be a nonempty Lipschitz hypersurface,
and let $\mathbb{A}$ be $\mathbb{C}$-elliptic. Then there exists $C > 0$ such that
$$\|u - \Pi_\Gamma \mathrm{tr}_\Gamma(u)\|_{L^1(\Omega)} \le C \, |\mathbb{A} u|(\Omega)$$
for all $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ (see `README.md` `## Formalization Notes` §2 and
`erratum2_trace_poincare_insufficient_boundary_assumption`). -/
theorem trace_poincare_inequality_for_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ)
    (hΓne : Γ.Nonempty)
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d)))) :
    let hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
      (isBoundedLipschitzDomain_iff.mp hΩ).1
    let hΓb : Bornology.IsBounded Γ :=
      ((isBoundedLipschitzDomain_iff.mp hΩω).1.closure).subset
        (hΓsub.trans frontier_subset_closure)
    ∃ C : ℝ, 0 < C ∧ ∀ u : BVAOn A Ω,
      ‖u.toLp - hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb hΩb
          (subdomainTraceCLM hA hΩω hΓsub u)‖ ≤
        C * (aTotalVariationOn A volume Ω (u : EuclideanSpace ℝ (Fin d) → V)).toReal := by
  intro hΩb hΓb
  let E := EuclideanSpace ℝ (Fin d)
  let trΓ := subdomainTraceCLM hA hΩω hΓsub
  let PiL := hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb
  let PiCLM := hypersurfaceNullspaceProjectionCLM hA hΓ hΓne hΓb hΩb
  let Q_op : BVAOn A Ω →L[ℝ] Lp V 1 (volume.restrict (Ω : Set E)) := PiCLM.comp trΓ
  by_contra! hcontra
  choose u_n hu_n using fun n : ℕ ↦ hcontra ((n : ℝ) + 1) (by positivity)
  let P_n (n : ℕ) : aNullPolySpace A := PiL (trΓ (u_n n))
  let d_n (n : ℕ) : ℝ := ‖(u_n n).toLp - Q_op (u_n n)‖
  have hd_pos (n : ℕ) : 0 < d_n n :=
    lt_of_le_of_lt (mul_nonneg (by positivity) ENNReal.toReal_nonneg) (hu_n n)
  let w_n (n : ℕ) : BVAOn A Ω := (d_n n)⁻¹ • (u_n n - bvaOfNullPoly hΩb (P_n n))
  have hQ_eq (v : BVAOn A Ω) : Q_op v = (bvaOfNullPoly hΩb (PiL (trΓ v))).toLp :=
    hypersurfaceNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp hA hΓ hΓne hΓb hΩb (trΓ v)
  have hw_toLp (n : ℕ) : (w_n n).toLp = (d_n n)⁻¹ • ((u_n n).toLp - Q_op (u_n n)) := by
    rw [BVA.toLp_smul, BVA.toLp_sub, hQ_eq]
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
  have hw_proj (n : ℕ) : Q_op (w_n n) = 0 := by
    change Q_op ((d_n n)⁻¹ • (u_n n - bvaOfNullPoly hΩb (P_n n))) = 0
    rw [map_smul, map_sub, hQ_eq (u_n n), hQ_eq (bvaOfNullPoly hΩb (P_n n))]
    dsimp only [PiL, trΓ]
    rw [hypersurfaceNullspaceProjectionL_subdomainTraceCLM_bvaOfNullPoly hA hΩb hΩω hΓ hΓne hΓb
      hΓsub (P_n n), sub_self, smul_zero]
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
  have hinv_tendsto : Tendsto (fun k : ℕ ↦ ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have hbase : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ one_div ((n : ℝ) + 1)
    exact hbase.comp hφ_mono.tendsto_atTop
  have hw_lim_tv_le (ε : ℝ) (hε : 0 < ε) :
      aTotalVariationOn A volume Ω (w_lim : E → V) ≤ ENNReal.ofReal ε := by
    refine aTotalVariationOn_le_of_tendsto_L1 hw_conv (Eventually.frequently ?_)
    filter_upwards [hinv_tendsto.eventually (gt_mem_nhds hε)] with k hk
    rw [← ENNReal.ofReal_toReal (w_n (φ k)).aTotalVariationOn_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal ((hw_tv (φ k)).le.trans hk.le)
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
  let u_k (k : ℕ) : BVAOn A (Ω ⊓ ω) := BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) (w_n (φ k))
  let u_0 : BVAOn A (Ω ⊓ ω) := BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) (bvaOfNullPoly hΩb P)
  have hstrict_sub : StrictTendstoBVA A volume (Ω ⊓ ω)
      (fun k ↦ (u_k k : E → V)) (u_0 : E → V) atTop := by
    have hsub_inter : (↑(Ω ⊓ ω) : Set E) ⊆ (Ω : Set E) := inf_le_left
    let R_lp : Lp V 1 (volume.restrict (Ω : Set E)) →L[ℝ]
        Lp V 1 (volume.restrict (↑(Ω ⊓ ω) : Set E)) :=
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
        simpa [one_smul] using Measure.restrict_mono hsub_inter le_rfl)
    have hR_eq (v : BVAOn A Ω) : (BVA.restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) v).toLp =
        R_lp v.toLp :=
      Lp.ext ((BVA.coeFn_restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) v).trans
        (Lp.coeFn_LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top (by
          simpa [one_smul] using Measure.restrict_mono hsub_inter le_rfl) v.toLp).symm)
    have hL1_sub : Tendsto (fun k ↦ (u_k k).toLp) atTop (𝓝 u_0.toLp) := by
      simp_rw [u_k, u_0, hR_eq]
      rw [← hw_lim_eq]
      exact (R_lp.continuous.tendsto w_lim).comp hw_conv
    have hL1_lint : Tendsto (fun k ↦ ∫⁻ x in (Ω ⊓ ω : Opens E),
        ‖(u_k k : E → V) x - (u_0 : E → V) x‖ₑ ∂volume) atTop (𝓝 0) := by
      have hnorm : Tendsto (fun k ↦ ‖(u_k k).toLp - u_0.toLp‖ₑ) atTop (𝓝 0) := by
        simpa only [tendsto_iff_edist_tendsto_0, eDist_eq_eNorm_sub] using hL1_sub
      refine hnorm.congr fun k ↦ ?_
      rw [Lp.eNorm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _)]
      exact lintegral_congr_ae ((Lp.coeFn_sub (u_k k).toLp u_0.toLp).mono fun x hx ↦ by
        dsimp only; rw [hx, Pi.sub_apply])
    have hu0_tv : aTotalVariationOn A volume (Ω ⊓ ω) (u_0 : E → V) = 0 := by
      have hae0 : (u_0 : E → V) =ᵐ[volume.restrict ((Ω ⊓ ω : Opens E) : Set E)] (P : E → V) :=
        (BVA.coeFn_restrictL (inf_le_left : Ω ⊓ ω ≤ Ω) _).trans
          (ae_restrict_of_ae_restrict_of_subset (inf_le_left : (Ω ⊓ ω : Set E) ⊆ Ω)
            (coeFn_bvaOfNullPoly hΩb P))
      have hcd1 : ContDiff ℝ (1 : ℕ∞) (P : E → V) :=
        (contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)
      rw [aTotalVariationOn_congr_ae hae0]
      exact aTotalVariationOn_eq_zero_of_contDiffOn hcd1.contDiffOn
        fun x _ ↦ ((mem_aNullPolySpace_iff A (P : E → V)).mp P.2).2 x
    have htv_sub : Tendsto (fun k ↦ aTotalVariationOn A volume (Ω ⊓ ω) (u_k k : E → V)) atTop
        (𝓝 (aTotalVariationOn A volume (Ω ⊓ ω) (u_0 : E → V))) := by
      rw [hu0_tv]
      have hup : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((φ k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hinv_tendsto
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ ↦ zero_le) fun k ↦ ?_
      refine (BVA.aTotalVariationOn_restrictL_le (inf_le_left : Ω ⊓ ω ≤ Ω) (w_n (φ k))).trans ?_
      rw [← ENNReal.ofReal_toReal (w_n (φ k)).aTotalVariationOn_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hw_tv (φ k)).le
    exact (strictTendstoBVA_iff A volume (Ω ⊓ ω) _ _ atTop).mpr ⟨hL1_lint, htv_sub⟩
  have htr_conv : Tendsto (fun k ↦ trΓ (w_n (φ k))) atTop (𝓝 (trΓ (bvaOfNullPoly hΩb P))) := by
    let R_Γ : Lp V 1 ((μHE[d - 1] : Measure E).restrict (frontier (↑(Ω ⊓ ω) : Set E))) →L[ℝ]
        Lp V 1 ((μHE[d - 1] : Measure E).restrict Γ) :=
      Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
        (by simpa [one_smul] using Measure.restrict_mono hΓsub le_rfl)
    exact (R_Γ.continuous.tendsto _).comp
      (bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩω hstrict_sub)
  have hQ_lim_zero : Q_op (bvaOfNullPoly hΩb P) = 0 := by
    have h1 := ((PiCLM.continuous.tendsto _).comp htr_conv).congr fun k ↦ hw_proj (φ k)
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hQ_lim_self : Q_op (bvaOfNullPoly hΩb P) = w_lim := by
    rw [hQ_eq, hypersurfaceNullspaceProjectionL_subdomainTraceCLM_bvaOfNullPoly, hw_lim_eq]
  rw [hQ_lim_self] at hQ_lim_zero
  rw [hQ_lim_zero, norm_zero] at hw_lim_norm
  exact zero_ne_one hw_lim_norm

end TracePoincare

end Papers.arxiv_2112_06019
