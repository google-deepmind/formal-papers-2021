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

public import Papers.arxiv_2112_06019.TracePoincare
public import Papers.arxiv_2112_06019.Sobolev

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Formal Adjoint Formula & Coercivity of $\mathscr{F}[v]$ (Definition 2 & Section 1)

This module formalizes two complementary parts of Pascal Steinke's *Inequalities for
$\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019`):

1. **Definition 2 (adjoint symbol & operator)**: the matrix representation
   $\mathbb{A}^* = \sum_{j=1}^d \mathbb{A}_j^\top \partial_j$ for
   $\mathbb{A} = \sum_{j=1}^d \mathbb{A}_j \partial_j$
   (`adjointSymbolCLM_symbolFromMatrices`, `firstOrderApply_adjointSymbolCLM_symbolFromMatrices`).
2. **Section 1 variational functional & $W^{\mathbb{A}, 1}(\Omega)$ coercivity (lines 208--216)**:
   for the variational functional
   $$\mathscr{F}[v] \coloneqq \int_\Omega f(x, \mathbb{A} v(x)) \, dx$$
   on $W^{\mathbb{A}, 1}(\Omega)$ with linear growth $f(x, p) \ge c |p|$ ($c > 0$), establishing:
   - the seminorm lower bound $c \|\mathbb{A} v\|_{L^1(\Omega)} \le \mathscr{F}[v]$
     (`energyFunctional_ge_mul_weakDerivLp_norm`);
   - full $W^{\mathbb{A}, 1}(\Omega)$-norm coercivity $c_1 \|v\|_{W^{\mathbb{A}, 1}(\Omega)} - c_2
     \le \mathscr{F}[v]$ under prescribed hypersurface trace nullspace projection
     $\Pi_\Gamma(\mathrm{tr}_\Gamma v) = q_0$ as a direct consequence of Theorem 8
     (`energyFunctional_coercive_wap1_hypersurface`, with $c_2 = 0$ when $q_0 = 0$); and
   - full $W^{\mathbb{A}, 1}(\Omega)$-norm coercivity under prescribed Dirichlet boundary trace
     $\mathrm{tr}_{\partial\Omega}(v) = g$ (`energyFunctional_coercive_wap1_boundary`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section AdjointFormula

/-- **Definition 2 (adjoint symbol)**: for
$\mathbb{A}(\xi) = \sum_{j=1}^d \xi_j \mathbb{A}_j$, the formal adjoint symbol satisfies
$\mathbb{A}^*(\xi) = \sum_{j=1}^d \xi_j \mathbb{A}_j^\top$. -/
theorem adjointSymbolCLM_symbolFromMatrices {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (Amat : Fin d → (V →L[ℝ] W)) :
    adjointSymbolCLM (symbolFromMatrices Amat) =
      symbolFromMatrices (fun j ↦ ContinuousLinearMap.adjoint (Amat j)) := by
  ext ξ w
  rw [adjointSymbolCLM_apply, adjointSymbol_def, symbolFromMatrices_apply,
    symbolFromMatrices_apply, map_sum]
  simp

/-- **Definition 2 (formal adjoint operator)**:
$\mathbb{A}^* \varphi = \sum_{j=1}^d \mathbb{A}_j^\top \partial_j \varphi$. -/
theorem firstOrderApply_adjointSymbolCLM_symbolFromMatrices {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    (Amat : Fin d → (V →L[ℝ] W)) (φ : EuclideanSpace ℝ (Fin d) → W)
    (x : EuclideanSpace ℝ (Fin d)) :
    firstOrderApply (adjointSymbolCLM (symbolFromMatrices Amat)) φ x =
      ∑ j : Fin d, ContinuousLinearMap.adjoint (Amat j)
        (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)) := by
  rw [adjointSymbolCLM_symbolFromMatrices, firstOrderApply_symbolFromMatrices]

end AdjointFormula

section Coercivity

/-- **Section 1 variational functional ($\mathscr{F}[v]$)**: for an integrand
$f : E \times W \to \mathbb{R}$ and $v \in W^{\mathbb{A}, 1}(\Omega)$,
$$\mathscr{F}[v] \coloneqq \int_\Omega f(x, \mathbb{A} v(x)) \, dx.$$ -/
@[expose] def energyFunctional {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E} (f : E → W → ℝ) (v : WAp A volume Ω 1) : ℝ :=
  ∫ x in (Ω : Set E), f x ((v.weakDerivLp : E → W) x)

theorem energyFunctional_def {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E} (f : E → W → ℝ) (v : WAp A volume Ω 1) :
    energyFunctional f v = ∫ x in (Ω : Set E), f x ((v.weakDerivLp : E → W) x) := rfl

/-- Canonical continuous linear embedding $W^{\mathbb{A}, 1}(\Omega) \hookrightarrow
\mathrm{BV}^{\mathbb{A}}(\Omega)$ on an open bounded Lipschitz domain $\Omega$. -/
def wap1ToBVACLM {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    WAp A volume Ω 1 →L[ℝ] BVAOn A Ω :=
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  WAp.toBVACLM

theorem wap1ToBVACLM_toLp {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (v : WAp A volume Ω 1) :
    (wap1ToBVACLM hΩ v).toLp = v.toLp := by
  let _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
    isFiniteMeasure_restrict.mpr (isBoundedLipschitzDomain_iff.mp hΩ).1.measure_lt_top.ne
  dsimp only [wap1ToBVACLM]
  exact Lp.ext (WAp.coeFn_toBVACLM v)

private theorem wap1_weakDerivLp_norm_eq_aTotalVariationOn {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (v : WAp A volume Ω 1) :
    (aTotalVariationOn A volume Ω (v : EuclideanSpace ℝ (Fin d) → V)).toReal =
      ‖v.weakDerivLp‖ := by
  rw [v.hasWeakFirstOrderDerivOn_weakDerivLp.aTotalVariationOn_eq_setLIntegral_enorm,
    Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v.weakDerivLp)]

private theorem integral_norm_weakDerivLp_eq_norm {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E}
    (v : WAp A volume Ω 1) :
    ∫ x in (Ω : Set E), ‖(v.weakDerivLp : E → W) x‖ = ‖v.weakDerivLp‖ := by
  rw [integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable v.weakDerivLp),
    Lp.norm_def, eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable v.weakDerivLp)]

theorem energyFunctional_ge_mul_weakDerivLp_norm {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} {Ω : Opens E} {f : E → W → ℝ} {c : ℝ}
    (hf : ∀ x ∈ (Ω : Set E), ∀ p : W, c * ‖p‖ ≤ f x p)
    (v : WAp A volume Ω 1)
    (hf_int : Integrable (fun x ↦ f x ((v.weakDerivLp : E → W) x))
      (volume.restrict (Ω : Set E))) :
    c * ‖v.weakDerivLp‖ ≤ energyFunctional f v := by
  have hmono : ∫ x in (Ω : Set E), c * ‖(v.weakDerivLp : E → W) x‖ ≤
      ∫ x in (Ω : Set E), f x ((v.weakDerivLp : E → W) x) := by
    have hweak_int : Integrable (fun x ↦ c * ‖(v.weakDerivLp : E → W) x‖)
        (volume.restrict (Ω : Set E)) :=
      ((memLp_one_iff_integrable.mp (Lp.memLp v.weakDerivLp)).norm.const_mul c)
    refine integral_mono_ae hweak_int hf_int ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact hf x hx ((v.weakDerivLp : E → W) x)
  rw [integral_const_mul, integral_norm_weakDerivLp_eq_norm v] at hmono
  exact hmono

/-- **Section 1 coercivity of $\mathscr{F}$ from Theorem 8 (lines 208--216, hypersurface trace
boundary condition)**: let $\Omega \subset \mathbb{R}^d$ be an open bounded connected Lipschitz
domain, $\mathbb{A}$ be $\mathbb{C}$-elliptic, $\omega \subset \mathbb{R}^d$ be open with
$\Omega \cap \omega \neq \emptyset$ bounded Lipschitz, and
$\Gamma \subseteq \partial(\Omega \cap \omega)$ be a nonempty Lipschitz hypersurface. If
$f : \mathbb{R}^d \times W \to \mathbb{R}$ satisfies the linear growth bound
$f(x, p) \ge c \|p\|$ ($c > 0$) on $\Omega$, then for any prescribed nullspace component
$q_0 \in \mathcal{N}(\mathbb{A})$ there exist $c_1 > 0$ and $c_2 \ge 0$ (with $c_2 = 0$ whenever
$q_0 = 0$) such that every $v \in W^{\mathbb{A}, 1}(\Omega)$ with
$\Pi_\Gamma(\mathrm{tr}_\Gamma v) = q_0$ and integrable $x \mapsto f(x, \mathbb{A} v(x))$ satisfies
$$c_1 \|v\|_{W^{\mathbb{A}, 1}(\Omega)} - c_2 \le \mathscr{F}[v].$$ -/
theorem energyFunctional_coercive_wap1_hypersurface {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hΩω : MeasureTheory.IsBoundedLipschitzDomain (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {Γ : Set (EuclideanSpace ℝ (Fin d))} (hΓ : IsLipschitzHypersurface Γ) (hΓne : Γ.Nonempty)
    (hΓsub : Γ ⊆ frontier (↑(Ω ⊓ ω) : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → W → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ p : W, c * ‖p‖ ≤ f x p)
    (q₀ : aNullPolySpace A) :
    let hΓb : Bornology.IsBounded Γ :=
      ((isBoundedLipschitzDomain_iff.mp hΩω).1.closure).subset
        (hΓsub.trans frontier_subset_closure)
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 ≤ c₂ ∧ (q₀ = 0 → c₂ = 0) ∧
      ∀ v : WAp A volume Ω 1,
        hypersurfaceNullspaceProjectionL hA hΓ hΓne hΓb
          (subdomainTraceCLM hA hΩω hΓsub (wap1ToBVACLM hΩ v)) = q₀ →
        Integrable (fun x ↦ f x ((v.weakDerivLp : _ → W) x)) (volume.restrict (Ω : Set _)) →
        c₁ * ‖v‖ - c₂ ≤ energyFunctional f v := by
  intro hΓb
  have hΩb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  obtain ⟨C_tp, hC_tp, htp⟩ :=
    trace_poincare_inequality_for_bva hA hΩ hΩconn hΩω hΓ hΓne hΓsub
  let c₁ : ℝ := c / (C_tp + 1)
  have hden_pos : 0 < C_tp + 1 := by linarith
  have hc₁_pos : 0 < c₁ := div_pos hc hden_pos
  let q₀_lp := (bvaOfNullPoly (A := A) hΩb q₀).toLp
  let c₂ : ℝ := c₁ * ‖q₀_lp‖
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg hc₁_pos.le (norm_nonneg _)
  have hc₂_zero (hq : q₀ = 0) : c₂ = 0 := by
    have hq_lp : q₀_lp = 0 := by
      apply Lp.ext
      filter_upwards [coeFn_bvaOfNullPoly (A := A) hΩb q₀,
        Lp.coeFn_zero V 1 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))] with x hx1 hx0
      rw [hx1, hq, hx0]; rfl
    simp [c₂, hq_lp]
  refine ⟨c₁, c₂, hc₁_pos, hc₂_nn, hc₂_zero, fun v hv_tr hf_int ↦ ?_⟩
  let u : BVAOn A Ω := wap1ToBVACLM hΩ v
  have hpoinc := htp u
  rw [hypersurfaceNullspaceProjectionCLM_eq_bvaOfNullPoly_toLp hA hΓ hΓne hΓb hΩb _, hv_tr,
    wap1ToBVACLM_toLp hΩ v, wap1_weakDerivLp_norm_eq_aTotalVariationOn v] at hpoinc
  have hv_toLp : ‖v.toLp‖ ≤ C_tp * ‖v.weakDerivLp‖ + ‖q₀_lp‖ := by
    calc ‖v.toLp‖
        = ‖(v.toLp - q₀_lp) + q₀_lp‖ := by rw [sub_add_cancel]
      _ ≤ ‖v.toLp - q₀_lp‖ + ‖q₀_lp‖ := norm_add_le _ _
      _ ≤ C_tp * ‖v.weakDerivLp‖ + ‖q₀_lp‖ := add_le_add_left hpoinc _
  have hv_norm : ‖v‖ ≤ (C_tp + 1) * ‖v.weakDerivLp‖ + ‖q₀_lp‖ := by
    rw [WAp.norm_def]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hv_norm hc₁_pos.le
  have hc₁_mul : c₁ * ((C_tp + 1) * ‖v.weakDerivLp‖ + ‖q₀_lp‖) =
      c * ‖v.weakDerivLp‖ + c₂ := by
    have hne : C_tp + 1 ≠ 0 := hden_pos.ne'
    dsimp [c₁, c₂]
    field_simp
  have hge := energyFunctional_ge_mul_weakDerivLp_norm hf v hf_int
  linarith

/-- **Section 1 coercivity of $\mathscr{F}$ under Dirichlet boundary trace on $\partial\Omega$**:
let $\Omega \subset \mathbb{R}^d$ be an open bounded Lipschitz domain and $\mathbb{A}$ be
$\mathbb{C}$-elliptic. If $f : \mathbb{R}^d \times W \to \mathbb{R}$ satisfies
$f(x, p) \ge c \|p\|$ ($c > 0$) on $\Omega$, then for any prescribed boundary trace
$g \in L^1(\partial\Omega; V)$ there exist $c_1 > 0$ and $c_2 \ge 0$ (with $c_2 = 0$ when $g = 0$)
such that every $v \in W^{\mathbb{A}, 1}(\Omega)$ with $\mathrm{tr}_{\partial\Omega}(v) = g$ and
integrable $x \mapsto f(x, \mathbb{A} v(x))$ satisfies
$$c_1 \|v\|_{W^{\mathbb{A}, 1}(\Omega)} - c_2 \le \mathscr{F}[v].$$ -/
theorem energyFunctional_coercive_wap1_boundary {d : ℕ} {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {A : EuclideanSpace ℝ (Fin d) →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {f : EuclideanSpace ℝ (Fin d) → W → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))), ∀ p : W, c * ‖p‖ ≤ f x p)
    (g : Lp V 1 ((μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (frontier (Ω : Set (EuclideanSpace ℝ (Fin d)))))) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 ≤ c₂ ∧ (g = 0 → c₂ = 0) ∧
      ∀ v : WAp A volume Ω 1,
        bvaFrontierTraceCLM hA hΩ (wap1ToBVACLM hΩ v) = g →
        Integrable (fun x ↦ f x ((v.weakDerivLp : _ → W) x)) (volume.restrict (Ω : Set _)) →
        c₁ * ‖v‖ - c₂ ≤ energyFunctional f v := by
  obtain ⟨C_tr, hC_tr, hbd⟩ := l1_norm_le_aTotalVariation_add_trace hA hΩ
  let c₁ : ℝ := c / (C_tr + 1)
  have hden_pos : 0 < C_tr + 1 := by linarith
  have hc₁_pos : 0 < c₁ := div_pos hc hden_pos
  let c₂ : ℝ := c₁ * (C_tr * ‖g‖)
  have hc₂_nn : 0 ≤ c₂ := mul_nonneg hc₁_pos.le (mul_nonneg hC_tr.le (norm_nonneg g))
  have hc₂_zero (hg : g = 0) : c₂ = 0 := by simp [c₂, hg]
  refine ⟨c₁, c₂, hc₁_pos, hc₂_nn, hc₂_zero, fun v hv_tr hf_int ↦ ?_⟩
  have h1 := hbd (wap1ToBVACLM hΩ v)
  rw [wap1ToBVACLM_toLp hΩ v, wap1_weakDerivLp_norm_eq_aTotalVariationOn v, hv_tr] at h1
  have hv_norm : ‖v‖ ≤ (C_tr + 1) * ‖v.weakDerivLp‖ + C_tr * ‖g‖ := by
    rw [WAp.norm_def]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hv_norm hc₁_pos.le
  have hc₁_mul : c₁ * ((C_tr + 1) * ‖v.weakDerivLp‖ + C_tr * ‖g‖) =
      c * ‖v.weakDerivLp‖ + c₂ := by
    have hne : C_tr + 1 ≠ 0 := hden_pos.ne'
    dsimp [c₁, c₂]
    field_simp
  have hge := energyFunctional_ge_mul_weakDerivLp_norm hf v hf_int
  linarith

end Coercivity

end Papers.arxiv_2112_06019
