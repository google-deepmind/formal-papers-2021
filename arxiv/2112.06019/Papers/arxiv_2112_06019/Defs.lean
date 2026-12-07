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

public import PaperLib.Analysis.OperatorBV.Basic
public import PaperLib.Analysis.OperatorBV.Compactness
public import PaperLib.Analysis.OperatorBV.Nullspace
public import PaperLib.Analysis.OperatorBV.OperatorSobolev
public import PaperLib.Analysis.OperatorBV.Projection
public import PaperLib.Analysis.OperatorBV.REllipticity
public import PaperLib.Analysis.OperatorBV.Symbol
public import PaperLib.Analysis.OperatorBV.Trace
public import PaperLib.Analysis.OperatorBV.VariationMeasure

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Average

/-!
# Section 2 & Section 3.1 Definitions, Traces, Compactness, and Projections (`arXiv:2112.06019`)

This module formalizes Section 2 and Section 3.1 of Pascal Steinke's *Inequalities for
$\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Definition 1**: constant-coefficient homogeneous first-order differential
   operators $\mathbb{A} = \sum_{j=1}^d \mathbb{A}_j \partial_j$ (`symbolFromMatrices`).
2. **Definition 2 & Section 2.1 properties**: $\mathrm{BV}^{\mathbb{A}}(U)$
   (`BVAOn`, `memBVA_iff_exists_hasADerivMeasure`), the variational $\mathbb{A}$-total variation
   $|\mathbb{A} u|(U)$, the norm $\|u\|_{\mathrm{BV}^{\mathbb{A}}(U)} = \|u\|_{L^1(U)} +
   |\mathbb{A} u|(U)$ (`bvaNorm_eq`), lower semicontinuity
   (`bva_aTotalVariationOn_lowerSemicontinuous`), and smooth strict approximation
   (`bva_smooth_strict_approximation`).
3. **Definition 3 & Theorem 1**: $\mathbb{R}$- and
   $\mathbb{C}$-ellipticity, finite-dimensionality of $\mathcal{N}(\mathbb{A})$, polynomial
   nullspace containment $\mathcal{N}(\mathbb{A}) \subseteq \mathscr{P}_l$, and the canonical
   examples $\nabla$ and $\mathcal{E}$ (`fullGrad_isCElliptic`, `symmGrad_isCElliptic`).
4. **Theorem 2, Corollary 3, and
   Theorem 4**: strictly continuous boundary trace
   (`trace_for_bva`), extension by zero (`extension_by_zero_for_bva`), and compact embedding into
   $L^1(\Omega)$ (`bva_compact_embedding`).
5. **Section 3.1**: $L^1$-continuous nullspace projection
   $\Pi_A$ (Equation (1)) and consistency with the mean-value integral for
   $\nabla$ (`nullspaceProjection_eq_meanValue_fullGrad`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

/-! ### Section 2.1: Constant-Coefficient First-Order Operators and $\mathrm{BV}^{\mathbb{A}}$ -/

section Definitions

/-- **Definition 1**: construct a constant-coefficient homogeneous
first-order symbol $\mathbb{A}(\xi) = \sum_{j=1}^d \xi_j \mathbb{A}_j$ on $\mathbb{R}^d$ from
`d` linear maps $\mathbb{A}_j : V \to W$. -/
def symbolFromMatrices {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Amat : Fin d → (V →L[ℝ] W)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W) :=
  ∑ j : Fin d, (EuclideanSpace.proj j).smulRight (Amat j)

@[simp] theorem symbolFromMatrices_apply {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Amat : Fin d → (V →L[ℝ] W)) (ξ : EuclideanSpace ℝ (Fin d)) :
    symbolFromMatrices Amat ξ = ∑ j : Fin d, ξ j • Amat j := by
  simp [symbolFromMatrices]

/-- Evaluation of the differential operator $\mathbb{A} = \sum_{j=1}^d \mathbb{A}_j \partial_j$
defined by `symbolFromMatrices Amat` on a differentiable function `u`. -/
theorem firstOrderApply_symbolFromMatrices {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (Amat : Fin d → (V →L[ℝ] W)) (u : EuclideanSpace ℝ (Fin d) → V)
    (x : EuclideanSpace ℝ (Fin d)) :
    firstOrderApply (symbolFromMatrices Amat) u x =
      ∑ j : Fin d, Amat j (fderiv ℝ u x (EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  rw [firstOrderApply_eq_sum (EuclideanSpace.basisFun (Fin d) ℝ)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symbolFromMatrices_apply]
  have hbasis (i : Fin d) : (EuclideanSpace.basisFun (Fin d) ℝ j) i = if i = j then 1 else 0 := by
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.single, PiLp.single_apply]
  simp only [hbasis, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **Definition 2**: the Banach space $\mathrm{BV}^{\mathbb{A}}(U)$ on an
open set $U \subseteq E$ relative to Lebesgue measure, equipped with the norm
$\|u\|_{\mathrm{BV}^{\mathbb{A}}(U)} = \|u\|_{L^1(U)} + |\mathbb{A} u|(U)$. -/
abbrev BVAOn {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] (A : E →L[ℝ] (V →L[ℝ] W)) (U : Opens E) :
    Type _ :=
  OperatorBV.BVA A volume U

/-- Characterization of the $\mathrm{BV}^{\mathbb{A}}(U)$ norm
(Definition 2, unnumbered display). -/
theorem bvaNorm_eq {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {U : Opens E}
    (u : BVAOn A U) :
    ‖u‖ = ‖u.toLp‖ + (aTotalVariationOn A volume U u).toReal :=
  BVA.norm_def u

/-- **Definition 2 (Radon-measure characterization)**: an integrable field
$u \in L^1(U; V)$ belongs to $\mathrm{BV}^{\mathbb{A}}(U)$ if and only if its distributional
$\mathbb{A}$-derivative on $U$ is represented by a $W$-valued vector measure $m$ of finite total
variation, in which case $|\mathbb{A} u|(U) = |m|(U)$. -/
theorem memBVA_iff_exists_hasADerivMeasure {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] (A : E →L[ℝ] (V →L[ℝ] W)) (U : Opens E) (u : E → V) :
    MemBVA A volume U u ↔
      IntegrableOn u (U : Set E) volume ∧
        ∃ m : VectorMeasure E W, HasADerivMeasure A volume U u m ∧
          aTotalVariationOn A volume U u = m.variation Set.univ := by
  constructor
  · intro hu
    exact ⟨hu.integrableOn, aDerivMeasure A volume U u, hu.hasADerivMeasure,
      hu.aDerivMeasure_variation_univ.symm⟩
  · rintro ⟨hint, m, -, htv⟩
    have _ := isFiniteMeasure_variation_of_finiteDimensional m
    exact memBVA_iff.mpr ⟨hint, htv ▸ measure_lt_top m.variation Set.univ⟩

/-- **Section 2.1 property 1 (lower semicontinuity of $|\mathbb{A} u|(U)$)**: if $u_n \to u_0$ in
$L^1(U; V)$, then $|\mathbb{A} u_0|(U) \le \liminf_{n \to \infty} |\mathbb{A} u_n|(U)$. -/
theorem bva_aTotalVariationOn_lowerSemicontinuous {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {U : Opens E}
    {u : ℕ → E →₁[volume.restrict (U : Set E)] V}
    {u₀ : E →₁[volume.restrict (U : Set E)] V}
    (h : Tendsto u atTop (𝓝 u₀)) :
    aTotalVariationOn A volume U u₀ ≤
      liminf (fun n ↦ aTotalVariationOn A volume U (u n)) atTop := by
  refine aTotalVariationOn_le_liminf
    (.of_forall fun n ↦
      (show IntegrableOn _ (U : Set E) volume from L1.integrable_coeFn (u n)).locallyIntegrableOn)
    (show IntegrableOn _ (U : Set E) volume from L1.integrable_coeFn u₀).locallyIntegrableOn
    fun K _ hK ↦
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_iff_edist_tendsto_0.mp h) (fun _ ↦ zero_le) fun n ↦ ?_
  rw [L1.edist_def]
  simpa only [eDist_eq_eNorm_sub] using
    (lintegral_mono_set hK :
      (∫⁻ x in K, ‖u n x - u₀ x‖ₑ ∂volume) ≤ ∫⁻ x in U, ‖u n x - u₀ x‖ₑ ∂volume)

/-- **Section 2.1 property 2 (smooth approximation in the strict topology)**: on a bounded
Lipschitz domain $\Omega \subset \mathbb{R}^d$, every $u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ is
the strict limit of a sequence of smooth test functions $\psi_n \in C_c^\infty(\mathbb{R}^d; V)$. -/
theorem bva_smooth_strict_approximation {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W))
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVAOn A Ω) :
    ∃ ψ : ℕ → 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), V),
      StrictTendstoBVA A volume Ω (fun n ↦ (ψ n : EuclideanSpace ℝ (Fin d) → V))
        (u : EuclideanSpace ℝ (Fin d) → V) atTop :=
  OperatorBV.bva_exists_testFunction_strictTendsto A hΩ u

end Definitions

/-! ### Section 2.2: Ellipticity, Nullspace Characterization, Traces, and Compactness -/

section EllipticityAndTraces

/-- **Theorem 1**: for a constant-coefficient
first-order operator $\mathbb{A}$ on finite-dimensional spaces, the following are equivalent:
1. $\dim \mathcal{N}(\mathbb{A}) < \infty$ (`FiniteDimensional ℝ (aNullspace A)`),
2. $\mathbb{A}$ is $\mathbb{C}$-elliptic (`IsCEllipticSymbol A`),
3. there exists $l \in \mathbb{N}$ such that $\mathcal{N}(\mathbb{A}) \subseteq \mathscr{P}_l$. -/
theorem characterization_of_c_ellipticity {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] (A : E →L[ℝ] (V →L[ℝ] W)) :
    [ FiniteDimensional ℝ (aNullspace A),
      IsCEllipticSymbol A,
      ∃ l : ℕ, ∀ u ∈ aNullspace A, ∃ P ∈ polyMapSubmodule E V l,
        u = Distribution.ofFun (⊤ : Opens E) P volume ⊤ ].TFAE :=
  tfae_finiteDimensional_aNullspace_isCElliptic_isPolynomialMapOfDegreeLE A

/-- The full gradient operator $\nabla$ is $\mathbb{C}$-elliptic (Section 2.2 remark). -/
theorem fullGrad_isCElliptic (E V : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    IsCEllipticSymbol (fullGradSymbol E V) :=
  isCEllipticSymbol_fullGradSymbol E V

/-- The symmetric gradient operator $\mathcal{E}(u) = \frac{1}{2}(Du + (Du)^\top)$ is
$\mathbb{C}$-elliptic (Section 2.2 remark). -/
theorem symmGrad_isCElliptic (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCEllipticSymbol (symmGradSymbol E) :=
  isCEllipticSymbol_symmGradSymbol E

/-- **Theorem 2**: if $\mathbb{A}$ is $\mathbb{C}$-elliptic and
$\Omega \subset \mathbb{R}^d$ is an open bounded Lipschitz domain, there exists a bounded linear
trace operator $\mathrm{tr} : \mathrm{BV}^{\mathbb{A}}(\Omega) \to L^1(\partial\Omega; V)$ that is
sequentially continuous with respect to strict convergence, agrees
$\mathcal{H}^{d-1}\llcorner\partial\Omega$-a.e. with classical boundary values on
$\mathrm{BV}^{\mathbb{A}}(\Omega) \cap C(\overline{\Omega}; V)$, and is the unique sequentially
strictly continuous extension of the classical trace. -/
theorem trace_for_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    let E := EuclideanSpace ℝ (Fin d)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    ∃ tr : BVAOn A Ω →L[ℝ] Lp V 1 σ,
      (∀ (u : ℕ → BVAOn A Ω) (u₀ : BVAOn A Ω),
        StrictTendstoBVA A volume Ω (fun n ↦ (u n : E → V)) (u₀ : E → V) atTop →
        Tendsto (fun n ↦ tr (u n)) atTop (𝓝 (tr u₀))) ∧
      (∀ (u : BVAOn A Ω) (f : E → V),
        ContinuousOn f (closure (Ω : Set E)) →
        (u : E → V) =ᵐ[volume.restrict (Ω : Set E)] f →
        (tr u : E → V) =ᵐ[σ] f) ∧
      (∀ S : BVAOn A Ω → Lp V 1 σ,
        (∀ (u : BVAOn A Ω) (f : E → V),
          ContinuousOn f (closure (Ω : Set E)) →
          (u : E → V) =ᵐ[volume.restrict (Ω : Set E)] f →
          (S u : E → V) =ᵐ[σ] f) →
        (∀ (u : ℕ → BVAOn A Ω) (u₀ : BVAOn A Ω),
          StrictTendstoBVA A volume Ω (fun n ↦ (u n : E → V)) (u₀ : E → V) atTop →
          Tendsto (fun n ↦ S (u n)) atTop (𝓝 (S u₀))) →
        S = tr) := by
  intro E σ
  refine ⟨bvaFrontierTraceCLM hA hΩ,
    fun u u₀ h ↦ bvaFrontierTraceCLM_tendsto_of_strictTendsto hA hΩ h,
    fun u f hf hu ↦ bvaFrontierTraceCLM_ae_eq_of_continuousOn hA hΩ hf hu,
    fun S hSc hSs ↦ eq_bvaFrontierTraceCLM hA hΩ hSc hSs⟩

/-- **Corollary 3 (repaired outer-normal sign)**: if
$\mathbb{A}$ is $\mathbb{C}$-elliptic and $\Omega \subset \mathbb{R}^d$ is an open bounded
Lipschitz domain with unit outer normal $\nu = \mathrm{outerNormal}(\Omega)$, then for every
$u \in \mathrm{BV}^{\mathbb{A}}(\Omega)$ its extension by zero $\mathbf{1}_\Omega u$ belongs to
$\mathrm{BV}^{\mathbb{A}}(\mathbb{R}^d)$ with distributional $\mathbb{A}$-derivative measure
$$\mathbb{A}(\mathbf{1}_\Omega u) = (\mathbb{A} u)\llcorner\Omega -
  (\mathrm{tr}(u) \otimes_{\mathbb{A}} \nu)\,\mathcal{H}^{d-1}\llcorner\partial\Omega$$
and exact total variation
$|\mathbb{A}(\mathbf{1}_\Omega u)|(\mathbb{R}^d) = |\mathbb{A} u|(\Omega) +
  \int_{\partial\Omega} \|\mathbb{A}[\nu](\mathrm{tr}\,u)\|\,d\mathcal{H}^{d-1}$
(see `README.md` `## Formalization Notes` §1 and `erratum1_extension_by_zero_outerNormal_sign`). -/
theorem extension_by_zero_for_bva {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : BVAOn A Ω) :
    let E := EuclideanSpace ℝ (Fin d)
    let σ : Measure E := (μHE[d - 1] : Measure E).restrict (frontier (Ω : Set E))
    let ν : E → E := TauCeti.outerNormal volume (⊤ : Opens E) (Ω : Set E)
    MemBVA A volume (⊤ : Opens E) ((Ω : Set E).indicator (u : E → V)) ∧
    HasADerivMeasure A volume (⊤ : Opens E) ((Ω : Set E).indicator (u : E → V))
      (aDerivMeasure A volume Ω (u : E → V) -
        σ.withDensityᵥ (fun x ↦ A (ν x) (bvaFrontierTraceCLM hA hΩ u x))) ∧
    aTotalVariationOn A volume (⊤ : Opens E) ((Ω : Set E).indicator (u : E → V)) =
      aTotalVariationOn A volume Ω (u : E → V) +
        ∫⁻ x, ‖A (ν x) (bvaFrontierTraceCLM hA hΩ u x)‖ₑ ∂σ :=
  ⟨memBVA_top_indicator_bva hA hΩ u,
    hasADerivMeasure_top_indicator_bva hA hΩ u,
    aTotalVariationOn_top_indicator_bva hA hΩ u⟩

/-- **Theorem 4**: if $\mathbb{A}$ is $\mathbb{C}$-elliptic and
$\Omega \subset \mathbb{R}^d$ is an open bounded Lipschitz domain, then the canonical inclusion
$\mathrm{BV}^{\mathbb{A}}(\Omega) \hookrightarrow L^1(\Omega; V)$ is a compact linear operator; in
particular, the $L^1(\Omega)$-closures of both the open unit ball and the closed unit ball of
$\mathrm{BV}^{\mathbb{A}}(\Omega)$ are compact in $L^1(\Omega; V)$. -/
theorem bva_compact_embedding {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    IsCompactOperator (BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ∧
    IsCompact (closure ((BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ''
      Metric.ball (0 : BVAOn A Ω) 1)) ∧
    IsCompact (closure ((BVA.toLpCLM (A := A) (μ := volume) (Ω := Ω)) ''
      Metric.closedBall (0 : BVAOn A Ω) 1)) :=
  ⟨bva_isCompactOperator_toLpCLM hA hΩ,
    hA.isCompact_closure_image_ball_bva hΩ one_pos,
    hA.isCompact_closure_image_closedBall_bva hΩ one_pos⟩

/-- Canonical embedding of a polynomial nullspace element $P \in \mathcal{N}(\mathbb{A})$ into
$\mathrm{BV}^{\mathbb{A}}(\Omega)$ on a bounded open set $\Omega$, with
$|\mathbb{A} P|(\Omega) = 0$. -/
def bvaOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (P : aNullPolySpace A) : BVAOn A Ω :=
  BVA.ofFunction (P : E → V) <| by
    have hcont : Continuous (P : E → V) := (contDiff_of_mem_aNullPolySpace P.2).continuous
    obtain ⟨M, hM⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hcont.continuousOn
    have hint : IntegrableOn (P : E → V) (Ω : Set E) volume := by
      have _ : IsFiniteMeasure (volume.restrict (Ω : Set E)) :=
        isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
      exact Integrable.of_bound hcont.aestronglyMeasurable (max M 0)
        ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦
          (hM x (subset_closure hx)).trans (le_max_left M 0))
    have hcd1 : ContDiff ℝ (1 : ℕ∞) (P : E → V) :=
      (contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)
    have htv0 : aTotalVariationOn A volume Ω (P : E → V) = 0 :=
      aTotalVariationOn_eq_zero_of_contDiffOn hcd1.contDiffOn
        fun x _ ↦ ((mem_aNullPolySpace_iff A (P : E → V)).mp P.2).2 x
    exact memBVA_iff.mpr ⟨hint, htv0 ▸ ENNReal.zero_lt_top⟩

theorem coeFn_bvaOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (P : aNullPolySpace A) :
    (bvaOfNullPoly hΩb P : E → V) =ᵐ[volume.restrict (Ω : Set E)] (P : E → V) :=
  BVA.coeFn_ofFunction (P : E → V) _

theorem aTotalVariationOn_sub_bvaOfNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E] {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (hΩb : Bornology.IsBounded (Ω : Set E)) (u : BVAOn A Ω) (P : aNullPolySpace A) :
    aTotalVariationOn A volume Ω ((u - bvaOfNullPoly hΩb P : BVAOn A Ω) : E → V) =
      aTotalVariationOn A volume Ω (u : E → V) := by
  have hae : ((u - bvaOfNullPoly hΩb P : BVAOn A Ω) : E → V)
      =ᵐ[volume.restrict (Ω : Set E)] (u : E → V) + (-(P : E → V)) := by
    filter_upwards [BVA.coeFn_sub u (bvaOfNullPoly hΩb P), coeFn_bvaOfNullPoly hΩb P]
      with x hx1 hx2
    change ((u - bvaOfNullPoly hΩb P).toLp : E → V) x = (u.toLp : E → V) x + -(P : E → V) x
    rw [hx1, Pi.sub_apply, hx2, sub_eq_add_neg]
  have hcd1 : ContDiff ℝ (1 : ℕ∞) (-(P : E → V)) :=
    ((contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)).neg
  rw [aTotalVariationOn_congr_ae hae]
  exact aTotalVariationOn_add_of_firstOrderApply_eq_zero u.integrableOn.locallyIntegrableOn
    hcd1.contDiffOn fun x _ ↦ ((mem_aNullPolySpace_iff A ((-P : aNullPolySpace A) : E → V)).mp
      (-P).2).2 x

end EllipticityAndTraces

/-! ### Section 3.1: Nullspace Projection $\Pi_A$ and $L^1$-Continuity Estimate -/

section NullspaceProjection

/-- **$L^1$-estimate for the nullspace projection (Section 3.1, eq. (1))**:
for a $\mathbb{C}$-elliptic symbol $\mathbb{A}$ and a finite Borel measure $\nu$ supported inside a
closed ball on which restriction from $\mathcal{N}(\mathbb{A})$ to $L^2(\nu; V)$ is injective, the
$L^2(\nu)$-orthogonal projection $\Pi_A$ onto $\mathcal{N}(\mathbb{A})$ extends to a bounded linear
operator on $L^1(\nu; V)$ with $\|\Pi_A u\|_{L^1(\nu)} \le C \|u\|_{L^1(\nu)}$ and fixes
$\mathcal{N}(\mathbb{A})$. -/
theorem l1_estimate_projection {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν]
    (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2)) :
    ∃ (PiA : Lp V 1 ν →ₗ[ℝ] aNullPolySpace A) (C : ℝ),
      0 ≤ C ∧
      (∀ u : Lp V 1 ν, ‖aNullPolySpace.toLpL A ν hsupp 1 (PiA u)‖ ≤ C * ‖u‖) ∧
      (∀ P : aNullPolySpace A, PiA (aNullPolySpace.toLpL A ν hsupp 1 P) = P) := by
  let PiA := nullspaceProjectionL hA ν hsupp hinj 1
  let PiCLM : Lp V 1 ν →L[ℝ] Lp V 1 ν := nullspaceProjectionCLM hA hsupp hinj hsupp 1
  refine ⟨PiA, ‖PiCLM‖, norm_nonneg PiCLM, fun u ↦ ?_,
    fun P ↦ nullspaceProjectionL_self hA ν hsupp hinj 1 P⟩
  rw [← nullspaceProjectionCLM_apply (ν' := ν) hA hsupp hinj hsupp 1 u]
  exact PiCLM.le_opNorm u

/-- Canonical vector-valued gradient symbol `ξ ↦ (c ↦ c • ξ)` identifying `∇u(x)` in `E`
for scalar-valued fields (`V = ℝ`). -/
def gradVecSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] (ℝ →L[ℝ] E) :=
  ContinuousLinearMap.smulRightL ℝ ℝ E (ContinuousLinearMap.id ℝ ℝ)

@[simp] theorem gradVecSymbol_apply (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ξ : E) (c : ℝ) :
    gradVecSymbol E ξ c = c • ξ := by
  simp [gradVecSymbol]

/-- The vector-valued scalar gradient symbol `gradVecSymbol E` is $\mathbb{C}$-elliptic. -/
theorem isCEllipticSymbol_gradVecSymbol (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsCEllipticSymbol (gradVecSymbol E) := by
  rw [isCEllipticSymbol_iff]
  intro ξ hξ
  refine (injective_iff_map_eq_zero (complexSymbol (gradVecSymbol E) ξ)).2 fun v hv ↦ ?_
  have h0 : complexSymbol (fullGradSymbol E ℝ) ξ v = 0 := by
    ext h
    · have hre := congrArg (fun z : Complexification E ↦ ⟪z.re, h⟫_ℝ) hv
      simpa [complexSymbol_apply_re, fullGradSymbol_apply_apply, inner_sub_left,
        real_inner_smul_left, mul_comm] using hre
    · have him := congrArg (fun z : Complexification E ↦ ⟪z.im, h⟫_ℝ) hv
      simpa [complexSymbol_apply_im, fullGradSymbol_apply_apply, inner_add_left,
        real_inner_smul_left, mul_comm] using him
  exact (injective_iff_map_eq_zero _).1
    ((isCEllipticSymbol_iff _).mp (isCEllipticSymbol_fullGradSymbol E ℝ) ξ hξ) v h0

/-- **Consistency with the classical mean-value integral (Section 3.1, unnumbered display)**:
for the gradient symbol $\mathbb{A} = \nabla$ on scalar functions ($V = \mathbb{R}$) and a
bounded open set $\Omega \subset E$ with $\mathrm{vol}(\Omega) > 0$, the nullspace projection
$\Pi_\Omega u$ equals the constant function with value $\fint_\Omega u\,dx$. -/
theorem nullspaceProjection_eq_meanValue_fullGrad {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens E} (hΩb : Bornology.IsBounded (Ω : Set E))
    (hΩpos : 0 < volume (Ω : Set E)) :
    let ν := volume.restrict (Ω : Set E)
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
    let hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R := by
      obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
      exact ⟨R, (ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx ↦ hR hx⟩
    let hinj : Function.Injective (aNullPolySpace.toLpL (gradVecSymbol E) ν hsupp 2) :=
      injective_aNullPolySpace_toLpL_of_volume_pos Ω.isOpen.measurableSet hΩb hΩpos hsupp
    ∀ u : Lp ℝ 1 ν,
      ((nullspaceProjectionL (isCEllipticSymbol_gradVecSymbol E) ν hsupp hinj 1 u :
        aNullPolySpace (gradVecSymbol E)) : E → ℝ) =
        fun _ ↦ ⨍ x in (Ω : Set E), (u : E → ℝ) x := by
  intro ν _ hsupp hinj u
  let hA := isCEllipticSymbol_gradVecSymbol E
  have hconst_of_mem (Q : aNullPolySpace (gradVecSymbol E)) : ∃ c : ℝ, (Q : E → ℝ) = fun _ ↦ c := by
    let bE := stdOrthonormalBasis ℝ E
    have hsol : ∀ x : E, firstOrderApply (gradVecSymbol E) (Q : E → ℝ) x = 0 :=
      ((mem_aNullPolySpace_iff (gradVecSymbol E) (Q : E → ℝ)).mp Q.2).2
    have hfderiv0 : ∀ x : E, fderiv ℝ (Q : E → ℝ) x = 0 := fun x ↦ by
      ext v
      have h0 := hsol x
      rw [firstOrderApply_eq_sum bE] at h0
      have hsum : ∑ i, fderiv ℝ (Q : E → ℝ) x (bE i) • bE i = 0 := by
        simpa [gradVecSymbol_apply] using h0
      calc fderiv ℝ (Q : E → ℝ) x v
          = fderiv ℝ (Q : E → ℝ) x (∑ i, ⟪bE i, v⟫_ℝ • bE i) := by rw [bE.sum_repr' v]
        _ = ∑ i, ⟪bE i, v⟫_ℝ * fderiv ℝ (Q : E → ℝ) x (bE i) := by
            simp [map_sum, map_smul, smul_eq_mul]
        _ = ⟪∑ i, fderiv ℝ (Q : E → ℝ) x (bE i) • bE i, v⟫_ℝ := by
            simp [sum_inner, real_inner_smul_left, mul_comm]
        _ = 0 := by rw [hsum, inner_zero_left]
    refine ⟨(Q : E → ℝ) 0, funext fun x ↦ ?_⟩
    exact is_const_of_fderiv_eq_zero
      ((contDiff_of_mem_aNullPolySpace Q.2).differentiable (by simp)) hfderiv0 x 0
  let onePoly : aNullPolySpace (gradVecSymbol E) :=
    ⟨fun _ ↦ 1, (mem_aNullPolySpace_iff (gradVecSymbol E) (fun _ ↦ (1 : ℝ))).mpr
      ⟨⟨0, const_mem_polyMapSubmodule 1 0⟩,
        fun x ↦ firstOrderApply_const (gradVecSymbol E) 1 x⟩⟩
  let f := nullspaceOrthoPoly hA ν hsupp hinj
  let c₀ : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp)) → ℝ :=
    fun j ↦ Classical.choose (hconst_of_mem (f j))
  have hc₀ (j) : (f j : E → ℝ) = fun _ ↦ c₀ j := Classical.choose_spec (hconst_of_mem (f j))
  let K : ℝ := ∑ j, c₀ j ^ 2
  have hK (w : Lp ℝ 1 ν) :
      ((nullspaceProjectionL hA ν hsupp hinj 1 w : aNullPolySpace (gradVecSymbol E)) : E → ℝ) 0 =
        K * ∫ x, (w : E → ℝ) x ∂ν := by
    rw [nullspaceProjectionL_apply hA ν hsupp hinj 1 w, Submodule.coe_sum,
      Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change ((∫ x, ⟪(w : E → ℝ) x, (f j : E → ℝ) x⟫_ℝ ∂ν) • (f j : E → ℝ)) 0 =
      c₀ j ^ 2 * ∫ x, (w : E → ℝ) x ∂ν
    simp only [Pi.smul_apply, smul_eq_mul, hc₀ j, RCLike.inner_apply, conj_trivial]
    rw [integral_const_mul]
    ring
  let w₁ : Lp ℝ 1 ν := aNullPolySpace.toLpL (gradVecSymbol E) ν hsupp 1 onePoly
  have hw₁_ae : (w₁ : E → ℝ) =ᵐ[ν] fun _ ↦ (1 : ℝ) := aNullPolySpace.coeFn_toLpL hsupp 1 onePoly
  have hw₁_left :
      ((nullspaceProjectionL hA ν hsupp hinj 1 w₁ :
        aNullPolySpace (gradVecSymbol E)) : E → ℝ) 0 = 1 := by
    rw [nullspaceProjectionL_self hA ν hsupp hinj 1 onePoly]
  have hw₁_int : ∫ x, (w₁ : E → ℝ) x ∂ν = (ν Set.univ).toReal := by
    rw [integral_congr_ae hw₁_ae, integral_const, smul_eq_mul, mul_one]
    rfl
  have hK_mul : K * (ν Set.univ).toReal = 1 := by
    have h1 := hK w₁
    rw [hw₁_left, hw₁_int] at h1
    exact h1.symm
  obtain ⟨c, hc⟩ := hconst_of_mem (nullspaceProjectionL hA ν hsupp hinj 1 u)
  rw [hc]
  ext x
  have hc0 : c = ((nullspaceProjectionL hA ν hsupp hinj 1 u :
      aNullPolySpace (gradVecSymbol E)) : E → ℝ) 0 := by
    rw [hc]
  rw [hc0, hK u, MeasureTheory.setAverage_eq]
  have hK_eq : K = (ν Set.univ).toReal⁻¹ := eq_inv_of_mul_eq_one_left hK_mul
  rw [hK_eq, smul_eq_mul, MeasureTheory.measureReal_def]
  simp [ν]

end NullspaceProjection

end Papers.arxiv_2112_06019
