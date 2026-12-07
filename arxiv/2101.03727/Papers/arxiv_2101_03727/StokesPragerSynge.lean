module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuefeng Liu, Mitsuhiro T. Nakao, Shin'ichi
   Oishi, "Computer-assisted proof for the stationary solution existence of the Navier-Stokes
   equation over 3D domains", arXiv:2101.03727v2, https://arxiv.org/abs/2101.03727v2, DOI:
   https://doi.org/10.1016/j.cnsns.2021.106223. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2101_03727.SolenoidalNavierStokes

/-!
# Extended Prager–Synge Hypercircle Theorem and Stokes A Priori Error Estimates

Formalization in Lean under standard Lean axioms of Section 3.1 (Lemma 5 and Theorem 6,
lines 368–491) and the Stokes eigenvalue–Poincaré relation
of Section 3.2 (lines 536–554) of Xuefeng Liu, Mitsuhiro T. Nakao, and Shin'ichi Oishi,
*Computer-assisted proof for the stationary solution existence of the Navier--Stokes equation over
3D domains* (`arXiv:2101.03727v2`).

## Main declarations

* **`H(div; Ω)³` tensor flux space and weak divergence**:
  `Papers.arxiv_2101_03727.hdivMat3Submodule`,
  `Papers.arxiv_2101_03727.HDivMat3`,
  `Papers.arxiv_2101_03727.HDivMat3.field`,
  `Papers.arxiv_2101_03727.HDivMat3.div`,
  `Papers.arxiv_2101_03727.inner_div_dirichletValueCLM_eq_neg_inner_grad`,
  `Papers.arxiv_2101_03727.sobolevGradVec`.
* **Extended Prager–Synge hypercircle theorem**:
  `Papers.arxiv_2101_03727.extended_prager_synge_inner_eq_zero`,
  `Papers.arxiv_2101_03727.extended_prager_synge_hypercircle`,
  `Papers.arxiv_2101_03727.stokes_best_approx_le_prager_synge`,
  `Papers.arxiv_2101_03727.exists_nondegenerate_hdivMat3_witness`.
* **A priori `H¹` and Aubin–Nitsche `L²` error estimates for Stokes FEM**:
  `Papers.arxiv_2101_03727.stokesAPrioriConst`,
  `Papers.arxiv_2101_03727.stokes_apriori_grad_error_le`,
  `Papers.arxiv_2101_03727.stokes_apriori_l2_error_le`,
  `Papers.arxiv_2101_03727.stokes_viscosity_apriori_grad_error_le`,
  `Papers.arxiv_2101_03727.stokes_viscosity_apriori_l2_error_le`.
* **Stokes eigenvalue–Poincaré relation**:
  `Papers.arxiv_2101_03727.stokesPoincareConstOfEig`,
  `Papers.arxiv_2101_03727.norm_solenoidalToL2CLM_le_of_stokes_eig`.

## Source correspondence

* `manuscript.tex` (`arXiv:2101.03727v2`):
  * Section 3.1, Lemma 5 (lines 391–418): `HDivMat3`, `extended_prager_synge_inner_eq_zero`,
    `extended_prager_synge_hypercircle`, `stokes_best_approx_le_prager_synge`.
  * Section 3.1, Theorem 6 (lines 434–473) & viscosity scaling (lines 476–490):
    `stokesAPrioriConst`, `stokes_apriori_grad_error_le`, `stokes_apriori_l2_error_le`,
    `stokes_viscosity_apriori_grad_error_le`, `stokes_viscosity_apriori_l2_error_le`.
  * Section 3.2 (lines 548–553): `stokesPoincareConstOfEig`,
    `norm_solenoidalToL2CLM_le_of_stokes_eig`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2101_03727

open TauCeti TauCeti.PDE

/-- Local `NormedAddCommGroup` shortcut on `SobolevH10Vec Ω`. -/
local instance instSPSSobolevNormedAddCommGroup
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedAddCommGroup (SobolevH10Vec Ω) := inferInstance

/-- Local `InnerProductSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instSPSSobolevInnerProductSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) :
    InnerProductSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-- Local `NormedSpace` shortcut on `SobolevH10Vec Ω`. -/
local instance instSPSSobolevNormedSpace
    (Ω : Opens (EuclideanSpace ℝ (Fin 3))) : NormedSpace ℝ (SobolevH10Vec Ω) := inferInstance

/-! ### Section 1: `H(div; Ω)³` Tensor Flux Space and Weak Divergence Integration by Parts -/

section HDivSpace

variable (Ω : Opens (EuclideanSpace ℝ (Fin 3)))

/-- Closed graph submodule `H(div; Ω)³ ⊆ (L²(Ω))³ˣ³ × (L²(Ω))³` consisting of matrix flux fields
`p` admitting a rowwise weak divergence `d ∈ (L²(Ω))³` in the sense of distributions on `Ω`. -/
def hdivMat3Submodule : Submodule ℝ (L2Mat3 Ω × L2Vec3 Ω) where
  carrier := {pd | ∀ (i : Fin 3) (φ : 𝓓(Ω, ℝ)),
    ⟪pd.2 i, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      -∑ j : Fin 3, ⟪pd.1 i j, w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ}
  zero_mem' i φ := by simp
  add_mem' {a b} ha hb i φ := by
    simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, inner_add_left, ha i φ, hb i φ,
      Finset.sum_add_distrib, neg_add]
  smul_mem' c {a} ha i φ := by
    simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, real_inner_smul_left,
      ha i φ, Finset.mul_sum, mul_neg]

/-- The tensor flux space `H(div; Ω)³` of square-integrable `3 × 3` matrix fields with
square-integrable rowwise weak divergence on `Ω ⊆ ℝ³`. -/
@[ext]
structure HDivMat3 where
  /-- Underlying matrix field `p ∈ (L²(Ω))³ˣ³`. -/
  field : L2Mat3 Ω
  /-- Rowwise weak divergence `div p ∈ (L²(Ω))³`. -/
  div : L2Vec3 Ω
  /-- Distributional weak divergence identity against test functions `φ ∈ 𝓓(Ω, ℝ)`. -/
  div_eq : ∀ (i : Fin 3) (φ : 𝓓(Ω, ℝ)),
    ⟪div i, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
      -∑ j : Fin 3, ⟪field i j, w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ

variable {Ω}

/-- `hdivMat3Submodule Ω` is closed in `(L²(Ω))³ˣ³ × (L²(Ω))³`. -/
theorem isClosed_hdivMat3Submodule :
    IsClosed (hdivMat3Submodule Ω : Set (L2Mat3 Ω × L2Vec3 Ω)) := by
  have heq : (hdivMat3Submodule Ω : Set (L2Mat3 Ω × L2Vec3 Ω)) =
      ⋂ (i : Fin 3) (φ : 𝓓(Ω, ℝ)), {pd : L2Mat3 Ω × L2Vec3 Ω |
        ⟪pd.2 i, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
          -∑ j : Fin 3,
            ⟪pd.1 i j, w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ} := by
    ext pd; simp [hdivMat3Submodule]
  rw [heq]
  refine isClosed_iInter fun i ↦ isClosed_iInter fun φ ↦ ?_
  let pSnd :
      L2Mat3 Ω × L2Vec3 Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (PiLp.proj 2
      (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) i).comp
      (ContinuousLinearMap.snd ℝ (L2Mat3 Ω) (L2Vec3 Ω))
  let pFst (j : Fin 3) :
      L2Mat3 Ω × L2Vec3 Ω →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
    (PiLp.proj 2
      (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) j).comp
      ((PiLp.proj 2 (fun _ : Fin 3 ↦ PiLp 2
        (fun _ : Fin 3 ↦ Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))))) i).comp
        (ContinuousLinearMap.fst ℝ (L2Mat3 Ω) (L2Vec3 Ω)))
  have h1 : Continuous fun pd : L2Mat3 Ω × L2Vec3 Ω ↦
      ⟪pd.2 i, W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ :=
    Continuous.inner pSnd.continuous continuous_const
  have h2 : Continuous fun pd : L2Mat3 Ω × L2Vec3 Ω ↦
      -∑ j : Fin 3,
        ⟪pd.1 i j, w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ := by
    simp_rw [Fin.sum_univ_three]
    refine Continuous.neg ((Continuous.add ?_ ?_).add ?_)
    · exact Continuous.inner (pFst 0).continuous continuous_const
    · exact Continuous.inner (pFst 1).continuous continuous_const
    · exact Continuous.inner (pFst 2).continuous continuous_const
  exact isClosed_eq h1 h2

instance instCompleteSpaceHDivMat3Submodule : CompleteSpace (hdivMat3Submodule Ω) :=
  (isClosed_hdivMat3Submodule (Ω := Ω)).completeSpace_coe

/-- Density extension of weak divergence integration by parts from test functions to all
`w ∈ DirichletH10Vec Ω = (H¹₀(Ω))³`: `⟪div p, w⟫_{(L²)^3} = -⟪p, ∇w⟫_{(L²)^{3×3}}`. -/
theorem inner_div_dirichletValueCLM_eq_neg_inner_grad
    [Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]
    (p : HDivMat3 Ω) (w : DirichletH10Vec Ω) :
    ⟪p.div, dirichletValueCLM w⟫_ℝ = -⟪p.field, dirichletGradLI w⟫_ℝ := by
  have hcomp : ∀ i : Fin 3,
      ⟪p.div i, W1p.value (w.toSobolev i : W1p volume Ω 2)⟫_ℝ =
        -∑ j : Fin 3,
          ⟪p.field i j, w1pPartialDerivL (Ω := Ω) j (w.toSobolev i : W1p volume Ω 2)⟫_ℝ :=
    fun i ↦ by
      have hcl : IsClosed {u : W1p volume Ω 2 |
          ⟪p.div i, W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u⟫_ℝ =
            -∑ j : Fin 3, ⟪p.field i j, w1pPartialDerivL (Ω := Ω) j u⟫_ℝ} := by
        simp_rw [Fin.sum_univ_three]
        refine isClosed_eq
          (Continuous.inner continuous_const
            (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous)
          (Continuous.neg ((Continuous.add ?_ ?_).add ?_))
        · exact Continuous.inner continuous_const (w1pPartialDerivL (Ω := Ω) 0).continuous
        · exact Continuous.inner continuous_const (w1pPartialDerivL (Ω := Ω) 1).continuous
        · exact Continuous.inner continuous_const (w1pPartialDerivL (Ω := Ω) 2).continuous
      have hmem := TauCeti.w1p0Submodule_subset_of_isClosed hcl
        (fun φ ↦ by
          change ⟪p.div i, W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
              (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ =
            -∑ j : Fin 3, ⟪p.field i j,
              w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)⟫_ℝ
          rw [W1p.valueL_apply]
          exact p.div_eq i φ)
        (w.toSobolev i).2
      change ⟪p.div i, W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
          (w.toSobolev i : W1p volume Ω 2)⟫_ℝ =
        -∑ j : Fin 3, ⟪p.field i j, w1pPartialDerivL (Ω := Ω) j (w.toSobolev i : W1p volume Ω 2)⟫_ℝ
        at hmem
      rwa [W1p.valueL_apply] at hmem
  have h1 : ⟪p.div, dirichletValueCLM w⟫_ℝ =
      ∑ i : Fin 3, ⟪p.div i, W1p.value (w.toSobolev i : W1p volume Ω 2)⟫_ℝ := by
    rw [dirichletValueCLM_apply, PiLp.inner_apply]
    simp only [sobolevH10VecValueL_apply]
  have h2 : ⟪p.field, dirichletGradLI w⟫_ℝ =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ⟪p.field i j, w1pPartialDerivL (Ω := Ω) j (w.toSobolev i : W1p volume Ω 2)⟫_ℝ := by
    rw [dirichletGradLI_apply, PiLp.inner_apply]
    simp only [sobolevH10VecGradL_apply, PiLp.inner_apply]
  rw [h1, h2, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [hcomp]
  ring

/-- Weak gradient vector field `∇φ ∈ (L²(Ω))³` of a scalar Sobolev function `φ ∈ H¹(Ω)`. -/
def sobolevGradVec (φ : W1p volume Ω 2) : L2Vec3 Ω :=
  WithLp.toLp 2 (fun j : Fin 3 ↦ w1pPartialDerivL (Ω := Ω) j φ)

@[simp, grind =]
theorem sobolevGradVec_apply (φ : W1p volume Ω 2) (j : Fin 3) :
    sobolevGradVec φ j = w1pPartialDerivL (Ω := Ω) j φ := by
  unfold sobolevGradVec; rfl

private theorem inner_value_w1pPartialDerivL_eq_neg (j : Fin 3)
    {u : W1p volume Ω 2} (hu : u ∈ w1p0Submodule volume Ω 2) (Q : W1p volume Ω 2) :
    ⟪W1p.value u, w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ =
      -⟪w1pPartialDerivL (Ω := Ω) j u, W1p.value Q⟫_ℝ := by
  have hcl : IsClosed {w : W1p volume Ω 2 |
      ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2) w, w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ =
        -⟪w1pPartialDerivL (Ω := Ω) j w, W1p.value Q⟫_ℝ} :=
    isClosed_eq
      (Continuous.inner
        (W1p.valueL (mu := volume) (Omega := Ω) (p := 2)).continuous continuous_const)
      (Continuous.neg (Continuous.inner
        (w1pPartialDerivL (Ω := Ω) j).continuous continuous_const))
  suffices h : ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2) u,
      w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ =
      -⟪w1pPartialDerivL (Ω := Ω) j u, W1p.value Q⟫_ℝ by
    simpa only [W1p.valueL_apply] using h
  refine TauCeti.w1p0Submodule_subset_of_isClosed hcl (fun φ ↦ ?_) hu
  change ⟪W1p.valueL (mu := volume) (Omega := Ω) (p := 2)
      (W1p.ofTestFunctionₗ volume Ω 2 φ), w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ =
    -⟪w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ), W1p.value Q⟫_ℝ
  rw [W1p.valueL_apply, MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hw := (mem_w1pSubmodule_iff Q.1).mp Q.2 φ (EuclideanSpace.single j 1)
  have hsum_zero :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (W1p.value Q : EuclideanSpace ℝ (Fin 3) → ℝ) x) +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w1pPartialDerivL (Ω := Ω) j Q : EuclideanSpace ℝ (Fin 3) → ℝ) x) = 0 := by
    have hpt :
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (W1p.value Q : EuclideanSpace ℝ (Fin 3) → ℝ) x +
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w1pPartialDerivL (Ω := Ω) j Q : EuclideanSpace ℝ (Fin 3) → ℝ) x) =ᵐ[
          volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))]
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) *
            Sobolev1JetLp.value Q.1 x +
            (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x *
              Sobolev1JetLp.candidateWeakFDeriv Q.1 x (EuclideanSpace.single j 1)) := by
      filter_upwards [W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := Ω) (p := 2) φ,
        w1pPartialDerivL_ofTestFunctionₗ_ae (Ω := Ω) j φ,
        w1pPartialDerivL_apply_ae (Ω := Ω) j Q] with x hval hder hq
      have hld : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) =
          fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x (EuclideanSpace.single j 1) :=
        ((φ.contDiff.differentiable (by simp) x).hasFDerivAt.hasLineDerivAt
          (EuclideanSpace.single j 1)).lineDeriv
      rw [hval, hder, hq, hld, W1p.value_coe, W1p.gradient_coe,
        Sobolev1JetLp.candidateWeakFDeriv_apply, real_inner_comm]
    have hint1 : Integrable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ) :
            EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (W1p.value Q : EuclideanSpace ℝ (Fin 3) → ℝ) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
      MemLp.integrable_mul
        (Lp.memLp (w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ)))
        (Lp.memLp (W1p.value Q))
    have hint2 : Integrable
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin 3) → ℝ) x *
            (w1pPartialDerivL (Ω := Ω) j Q : EuclideanSpace ℝ (Fin 3) → ℝ) x)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :=
      MemLp.integrable_mul
        (Lp.memLp (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ)))
        (Lp.memLp (w1pPartialDerivL (Ω := Ω) j Q))
    rw [← integral_add hint1 hint2, integral_congr_ae hpt]
    exact hw
  refine eq_neg_of_add_eq_zero_right ?_
  have h1 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪(W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin 3) → ℝ) x,
          (w1pPartialDerivL (Ω := Ω) j Q : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (W1p.value (W1p.ofTestFunctionₗ volume Ω 2 φ) : EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (w1pPartialDerivL (Ω := Ω) j Q : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  have h2 :
      (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        ⟪(w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x,
          (W1p.value Q : EuclideanSpace ℝ (Fin 3) → ℝ) x⟫_ℝ) =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin 3))),
        (w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 φ) :
          EuclideanSpace ℝ (Fin 3) → ℝ) x *
          (W1p.value Q : EuclideanSpace ℝ (Fin 3) → ℝ) x :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ mul_comm _ _)
  rw [h1, h2]
  exact hsum_zero

private theorem sum_inner_value_w1pPartialDerivL_eq_zero_of_div_zero
    {u : SobolevH10Vec Ω} (hdiv : sobolevDivH10L (Ω := Ω) u = 0) (Q : W1p volume Ω 2) :
    ∑ j : Fin 3, ⟪W1p.value (u j : W1p volume Ω 2), w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ = 0 := by
  have h1 : ∀ j : Fin 3,
      ⟪W1p.value (u j : W1p volume Ω 2), w1pPartialDerivL (Ω := Ω) j Q⟫_ℝ =
        -⟪w1pPartialDerivL (Ω := Ω) j (u j : W1p volume Ω 2), W1p.value Q⟫_ℝ :=
    fun j ↦ inner_value_w1pPartialDerivL_eq_neg j (u j).2 Q
  have hsum_div : ∑ j : Fin 3, w1pPartialDerivL (Ω := Ω) j (u j : W1p volume Ω 2) = 0 := by
    simpa [sobolevDivH10L_apply, sobolevDivL_apply] using hdiv
  simp_rw [h1, Finset.sum_neg_distrib, ← sum_inner, hsum_div, inner_zero_left, neg_zero]

end HDivSpace

/-! ### Section 2: Extended Prager–Synge Hypercircle Theorem (Lemma 5) -/

section PragerSynge

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instPSPragerSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPSPragerSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instPSPragerSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

private theorem norm_sub_orthogonalProjectionOnto_le
    (Vh : Submodule ℝ (SolenoidalSpace Ω)) [Vh.HasOrthogonalProjection]
    (u : SolenoidalSpace Ω) (vh : Vh) :
    ‖u - (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)‖ ≤ ‖u - vh.1‖ := by
  set y : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)
  have hy_mem : y ∈ Vh := (Vh.orthogonalProjectionOnto u).2
  have horth_u : u - y ∈ Vhᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have horth_v : y - vh.1 ∈ Vh := Vh.sub_mem hy_mem vh.2
  have hip : ⟪u - y, y - vh.1⟫_ℝ = 0 := Submodule.inner_left_of_mem_orthogonal horth_v horth_u
  have hsq : ‖u - y‖ ^ 2 ≤ ‖u - vh.1‖ ^ 2 := by
    have hsplit : u - vh.1 = (u - y) + (y - vh.1) := by abel
    rw [hsplit, norm_add_sq_real, hip, mul_zero, add_zero]
    linarith [sq_nonneg ‖y - vh.1‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- **Cross-term orthogonality in the extended Prager–Synge theorem**: if `u = Δ_s⁻¹ f` solves
the Stokes equation for `f ∈ (L²(Ω))³` and `p ∈ H(div; Ω)³` satisfies `div p + ∇φ + f = 0` for
some `φ ∈ H¹(Ω)`, then `(∇u - p, ∇(u - v))_{(L²)^{3×3}} = 0` for every `v ∈ V(Ω)`. -/
theorem extended_prager_synge_inner_eq_zero (f : L2Vec3 Ω) (p : HDivMat3 Ω)
    (φ : W1p volume Ω 2) (heq : p.div + sobolevGradVec φ + f = 0)
    (v : SolenoidalSpace Ω) :
    ⟪solenoidalGradLI (stokesInvOp Ω f) - p.field,
      solenoidalGradLI (stokesInvOp Ω f - v)⟫_ℝ = 0 := by
  set u := stokesInvOp Ω f
  have h1 : ⟪solenoidalGradLI u, solenoidalGradLI (u - v)⟫_ℝ =
      ⟪f, solenoidalToL2CLM (u - v)⟫_ℝ := by
    rw [solenoidalGradLI.inner_map_map, inner_stokesInvOp_eq]
  have h2 : ⟪p.field, solenoidalGradLI (u - v)⟫_ℝ =
      -⟪p.div, solenoidalToL2CLM (u - v)⟫_ℝ := by
    have hdiv := inner_div_dirichletValueCLM_eq_neg_inner_grad p (u - v).1
    rw [solenoidalToL2CLM_apply, solenoidalGradLI_apply, ← dirichletValueCLM_apply,
      ← dirichletGradLI_apply]
    linarith
  have hsum_fp : f + p.div = -sobolevGradVec φ := by
    have h0 : p.div + sobolevGradVec φ + f = 0 := heq
    exact eq_neg_of_add_eq_zero_left (by
      calc f + p.div + sobolevGradVec φ = p.div + sobolevGradVec φ + f := by abel
        _ = 0 := h0)
  have horth_grad : ⟪sobolevGradVec φ, solenoidalToL2CLM (u - v)⟫_ℝ = 0 := by
    have hdiv0 : sobolevDivH10L (Ω := Ω) (u - v).1.toSobolev = 0 :=
      (mem_solenoidalSpace_iff (u - v).1).mp (u - v).2
    have hsum := sum_inner_value_w1pPartialDerivL_eq_zero_of_div_zero hdiv0 φ
    simpa only [PiLp.inner_apply, solenoidalToL2CLM_apply, sobolevH10VecValueL_apply,
      sobolevGradVec_apply, real_inner_comm (w1pPartialDerivL (Ω := Ω) _ φ)] using hsum
  rw [inner_sub_left, h1, h2, sub_neg_eq_add, ← inner_add_left, hsum_fp, inner_neg_left,
    horth_grad, neg_zero]

/-- **Extended Prager–Synge Hypercircle Theorem (Lemma 5)**: given `f ∈ (L²(Ω))³`, let `u =
Δ_s⁻¹ f ∈ V(Ω)`. If
`p ∈ H(div; Ω)³` satisfies `div p + ∇φ + f = 0` for some `φ ∈ H¹(Ω)`, then for every `v ∈ V(Ω)`,
`‖∇u - ∇v‖² + ‖∇u - p‖² = ‖p - ∇v‖²`. -/
theorem extended_prager_synge_hypercircle (f : L2Vec3 Ω) (p : HDivMat3 Ω)
    (φ : W1p volume Ω 2) (heq : p.div + sobolevGradVec φ + f = 0)
    (v : SolenoidalSpace Ω) :
    ‖solenoidalGradLI (stokesInvOp Ω f) - solenoidalGradLI v‖ ^ 2 +
      ‖solenoidalGradLI (stokesInvOp Ω f) - p.field‖ ^ 2 =
        ‖p.field - solenoidalGradLI v‖ ^ 2 := by
  set u := stokesInvOp Ω f
  have horth : ⟪solenoidalGradLI u - p.field, solenoidalGradLI u - solenoidalGradLI v⟫_ℝ = 0 := by
    rw [← map_sub solenoidalGradLI u v]
    exact extended_prager_synge_inner_eq_zero f p φ heq v
  have hsplit : p.field - solenoidalGradLI v =
      (solenoidalGradLI u - solenoidalGradLI v) - (solenoidalGradLI u - p.field) := by
    abel
  conv_rhs => rw [hsplit, norm_sub_sq_real, real_inner_comm, horth, mul_zero, sub_zero]

/-- **Hypercircle upper bound for the Galerkin Stokes projection `P_h`**: if `Vh ≤ V(Ω)` admits an
orthogonal projection `Ph = Vh.orthogonalProjectionOnto` and `p ∈ H(div; Ω)³` satisfies
`div p + ∇φ + f = 0`, then for every `vh ∈ Vh`,
`‖u - P_h u‖_{V} ≤ ‖u - vh‖_{V} ≤ ‖p - ∇vh‖_{L²(Ω)}`. -/
theorem stokes_best_approx_le_prager_synge (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (f : L2Vec3 Ω) (p : HDivMat3 Ω)
    (φ : W1p volume Ω 2) (heq : p.div + sobolevGradVec φ + f = 0) (vh : Vh) :
    ‖stokesInvOp Ω f - (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖ ≤
      ‖p.field - solenoidalGradLI vh.1‖ := by
  set u := stokesInvOp Ω f
  have hbest : ‖u - (Vh.orthogonalProjectionOnto u : SolenoidalSpace Ω)‖ ≤ ‖u - vh.1‖ :=
    norm_sub_orthogonalProjectionOnto_le Vh u vh
  have hhyp := extended_prager_synge_hypercircle f p φ heq vh.1
  have huv_eq : ‖u - vh.1‖ = ‖solenoidalGradLI u - solenoidalGradLI vh.1‖ := by
    rw [← map_sub solenoidalGradLI u vh.1, solenoidalGradLI.norm_map]
  have hle_sq : ‖u - vh.1‖ ^ 2 ≤ ‖p.field - solenoidalGradLI vh.1‖ ^ 2 := by
    rw [huv_eq]
    linarith [sq_nonneg ‖solenoidalGradLI u - p.field‖]
  exact hbest.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq)

/-- **Non-degenerate witness for `HDivMat3` and `extended_prager_synge_hypercircle`**: on any
nonempty bounded open domain `Ω ⊆ ℝ³`, there exist a tensor flux `p : HDivMat3 Ω` with
`p.field ≠ 0` and `p.div ≠ 0`, a forcing `f ≠ 0`, and `φ ∈ H¹(Ω)` satisfying
`p.div + sobolevGradVec φ + f = 0` together with the Prager–Synge hypercircle identity. -/
theorem exists_nondegenerate_hdivMat3_witness
    (hneb : (Ω : Set (EuclideanSpace ℝ (Fin 3))).Nonempty) :
    ∃ (p : HDivMat3 Ω) (f : L2Vec3 Ω) (φ : W1p volume Ω 2),
      p.field ≠ 0 ∧ p.div ≠ 0 ∧ f ≠ 0 ∧ p.div + sobolevGradVec φ + f = 0 ∧
        ∀ v : SolenoidalSpace Ω,
          ‖solenoidalGradLI (stokesInvOp Ω f) - solenoidalGradLI v‖ ^ 2 +
            ‖solenoidalGradLI (stokesInvOp Ω f) - p.field‖ ^ 2 =
              ‖p.field - solenoidalGradLI v‖ ^ 2 := by
  obtain ⟨v₀, hv₀⟩ := @exists_ne (SolenoidalSpace Ω) (nontrivial_solenoidalSpace hneb) 0
  have hgrad_ne : solenoidalGradLI v₀ ≠ 0 :=
    fun h ↦ hv₀ (solenoidalGradLI.injective (by simpa using h))
  have hex : ∃ i₀ j₀ : Fin 3,
      w1pPartialDerivL (Ω := Ω) j₀ (v₀.1.toSobolev i₀ : W1p volume Ω 2) ≠ 0 := by
    by_contra hnone
    simp only [not_exists, not_ne_iff] at hnone
    apply hgrad_ne
    refine PiLp.ext fun i ↦ PiLp.ext fun j ↦ ?_
    simpa [solenoidalGradLI_apply] using hnone i j
  rcases hex with ⟨i₀, j₀, hpd_ne⟩
  set w : W1p volume Ω 2 := (v₀.1.toSobolev i₀ : W1p volume Ω 2)
  have hw_mem : w ∈ w1p0Submodule volume Ω 2 := (v₀.1.toSobolev i₀).2
  have hval_ne : W1p.value w ≠ 0 := by
    intro hval0
    have hw0 : w = 0 := W1p.ext_value (by simpa using hval0)
    exact hpd_ne (by simp [w] at hw0; simp [w, hw0])
  let p : HDivMat3 Ω :=
    { field := WithLp.toLp 2 (fun _ : Fin 3 ↦
        WithLp.toLp 2 (fun j : Fin 3 ↦ if j = j₀ then W1p.value w else 0))
      div := WithLp.toLp 2 (fun _ : Fin 3 ↦ w1pPartialDerivL (Ω := Ω) j₀ w)
      div_eq := fun i ψ ↦ by
        change ⟪w1pPartialDerivL (Ω := Ω) j₀ w,
            W1p.value (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
          -∑ j : Fin 3, ⟪if j = j₀ then W1p.value w else 0,
            w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ
        have hite : ∀ j : Fin 3,
            ⟪if j = j₀ then W1p.value w else 0,
              w1pPartialDerivL (Ω := Ω) j (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ =
            if j = j₀ then
              ⟪W1p.value w, w1pPartialDerivL (Ω := Ω) j₀ (W1p.ofTestFunctionₗ volume Ω 2 ψ)⟫_ℝ
            else 0 := fun j ↦ by
          by_cases hj : j = j₀
          · subst hj; simp
          · simp [hj]
        simp_rw [hite, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          inner_value_w1pPartialDerivL_eq_neg j₀ hw_mem (W1p.ofTestFunctionₗ volume Ω 2 ψ),
          neg_neg] }
  have hp_field : p.field ≠ 0 := by
    intro hf
    have h0 := congrArg (fun M : L2Mat3 Ω ↦ M 0 j₀) hf
    exact hval_ne (by simpa [p] using h0)
  have hp_div : p.div ≠ 0 := by
    intro hd
    have h0 := congrArg (fun d : L2Vec3 Ω ↦ d 0) hd
    exact hpd_ne (by simpa [p] using h0)
  refine ⟨p, -p.div, 0, hp_field, hp_div, neg_ne_zero.mpr hp_div, ?_, ?_⟩
  · have hg0 : sobolevGradVec (Ω := Ω) 0 = 0 := by
      ext j; simp [sobolevGradVec_apply]
    simp [hg0]
  · intro v
    exact extended_prager_synge_hypercircle (-p.div) p 0 (by
      have hg0 : sobolevGradVec (Ω := Ω) 0 = 0 := by ext j; simp [sobolevGradVec_apply]
      simp [hg0]) v

end PragerSynge

/-! ### Section 3: Stokes A Priori Error Estimates (Theorem 6 & Viscosity Rescaling) -/

section StokesAPriori

variable {Ω : Opens (EuclideanSpace ℝ (Fin 3))}
  [hΩ : Fact (IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))]

/-- Local `NormedAddCommGroup` shortcut on `SolenoidalSpace Ω`. -/
local instance instSPSEstSolenoidalNormedAddCommGroup :
    NormedAddCommGroup (SolenoidalSpace Ω) := Submodule.normedAddCommGroup _

/-- Local `InnerProductSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instSPSEstSolenoidalInnerProductSpace :
    InnerProductSpace ℝ (SolenoidalSpace Ω) := Submodule.innerProductSpace _

/-- Local `NormedSpace` shortcut on `SolenoidalSpace Ω`. -/
local instance instSPSEstSolenoidalNormedSpace :
    NormedSpace ℝ (SolenoidalSpace Ω) := InnerProductSpace.toNormedSpace

/-- Combined a priori Stokes error constant `C_h = √(κ_h² + C_{0,h}²)`
(Theorem 6, line 445). -/
def stokesAPrioriConst (κh C0h : ℝ) : ℝ :=
  Real.sqrt (κh ^ 2 + C0h ^ 2)

/-- Unfolding formula for `stokesAPrioriConst`. -/
theorem stokesAPrioriConst_def (κh C0h : ℝ) :
    stokesAPrioriConst κh C0h = Real.sqrt (κh ^ 2 + C0h ^ 2) := by
  unfold stokesAPrioriConst; rfl

/-- Nonnegativity of `stokesAPrioriConst κh C0h`. -/
theorem stokesAPrioriConst_nonneg (κh C0h : ℝ) :
    0 ≤ stokesAPrioriConst κh C0h :=
  Real.sqrt_nonneg _

/-- **Stokes `H¹`-seminorm a priori error bound (Theorem 6, second inequality,
line 440)**: if `π_h` is an `L²`-orthogonal projection on `(L²(Ω))³` satisfying
`‖v - π_h v‖_{L²} ≤ C_{0,h} ‖v‖_{V}` for all `v ∈ V(Ω)` and
`‖(I - P_h)(Δ_s⁻¹(π_h g))‖_{V} ≤ κ_h ‖π_h g‖_{L²}` for all `g ∈ (L²(Ω))³`, then for every
`f ∈ (L²(Ω))³`, `‖(I - P_h)(Δ_s⁻¹ f)‖_{V} ≤ √(κ_h² + C_{0,h}²) ‖f‖_{L²}`. -/
theorem stokes_apriori_grad_error_le (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    {κh C0h : ℝ} (hκh : 0 ≤ κh) (hC0h : 0 ≤ C0h)
    (hπ_orth : ∀ g h : L2Vec3 Ω, ⟪g - πh g, πh h⟫_ℝ = 0)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hκ_est : ∀ g : L2Vec3 Ω,
      ‖stokesInvOp Ω (πh g) -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh g)) : SolenoidalSpace Ω)‖ ≤
        κh * ‖πh g‖)
    (f : L2Vec3 Ω) :
    ‖stokesInvOp Ω f -
      (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖ ≤
      stokesAPrioriConst κh C0h * ‖f‖ := by
  set u := stokesInvOp Ω f
  set fh := πh f
  set ubar := stokesInvOp Ω fh
  set Ph : SolenoidalSpace Ω →L[ℝ] Vh := Vh.orthogonalProjectionOnto
  -- Step 1: `‖u - ubar‖_V ≤ C_{0,h} ‖f - π_h f‖_{L²}` (eq. 16, line 464)
  have hu_ubar : ‖u - ubar‖ ≤ C0h * ‖f - fh‖ := by
    have hinner : ⟪u - ubar, u - ubar⟫_ℝ =
        ⟪f - fh, solenoidalToL2CLM (u - ubar) - πh (solenoidalToL2CLM (u - ubar))⟫_ℝ := by
      have hid : ⟪u - ubar, u - ubar⟫_ℝ = ⟪f - fh, solenoidalToL2CLM (u - ubar)⟫_ℝ := by
        rw [inner_sub_left, inner_sub_left, inner_stokesInvOp_eq, inner_stokesInvOp_eq]
      rw [hid]
      have h0 : ⟪f - fh, πh (solenoidalToL2CLM (u - ubar))⟫_ℝ = 0 :=
        hπ_orth f (solenoidalToL2CLM (u - ubar))
      rw [inner_sub_right, h0, sub_zero]
    rcases eq_or_lt_of_le (norm_nonneg (u - ubar)) with hd0 | hd_pos
    · rw [← hd0]; positivity
    · have hsq : ‖u - ubar‖ ^ 2 ≤ (C0h * ‖f - fh‖) * ‖u - ubar‖ := by
        rw [← real_inner_self_eq_norm_sq, hinner]
        calc ⟪f - fh, solenoidalToL2CLM (u - ubar) - πh (solenoidalToL2CLM (u - ubar))⟫_ℝ
            ≤ |⟪f - fh, solenoidalToL2CLM (u - ubar) - πh (solenoidalToL2CLM (u - ubar))⟫_ℝ| :=
              le_abs_self _
          _ ≤ ‖f - fh‖ * ‖solenoidalToL2CLM (u - ubar) - πh (solenoidalToL2CLM (u - ubar))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ ‖f - fh‖ * (C0h * ‖u - ubar‖) :=
              mul_le_mul_of_nonneg_left (hπ_err (u - ubar)) (norm_nonneg _)
          _ = (C0h * ‖f - fh‖) * ‖u - ubar‖ := by ring
      exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hd_pos
  -- Step 2: Best approximation & triangle inequality (eq. 17, line 469)
  have hbest : ‖u - (Ph u : SolenoidalSpace Ω)‖ ≤ ‖u - (Ph ubar : SolenoidalSpace Ω)‖ :=
    norm_sub_orthogonalProjectionOnto_le Vh u (Ph ubar)
  have htri : ‖u - (Ph u : SolenoidalSpace Ω)‖ ≤ κh * ‖fh‖ + C0h * ‖f - fh‖ := by
    calc ‖u - (Ph u : SolenoidalSpace Ω)‖
        ≤ ‖u - (Ph ubar : SolenoidalSpace Ω)‖ := hbest
      _ ≤ ‖u - ubar‖ + ‖ubar - (Ph ubar : SolenoidalSpace Ω)‖ := by
          simpa using norm_add_le (u - ubar) (ubar - (Ph ubar : SolenoidalSpace Ω))
      _ ≤ C0h * ‖f - fh‖ + κh * ‖fh‖ := add_le_add hu_ubar (hκ_est f)
      _ = κh * ‖fh‖ + C0h * ‖f - fh‖ := add_comm _ _
  -- Step 3: Cauchy–Schwarz & L² orthogonality `‖f‖² = ‖fh‖² + ‖f - fh‖²`
  have hf_pyth : ‖f‖ ^ 2 = ‖fh‖ ^ 2 + ‖f - fh‖ ^ 2 := by
    have horth : ⟪fh, f - fh⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hπ_orth f f
    conv_lhs => rw [show f = fh + (f - fh) by abel]
    rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hcs : (κh * ‖fh‖ + C0h * ‖f - fh‖) ^ 2 ≤
      (stokesAPrioriConst κh C0h * ‖f‖) ^ 2 := by
    rw [mul_pow, stokesAPrioriConst_def, Real.sq_sqrt (by positivity), hf_pyth]
    have hsq_diff : 0 ≤ (κh * ‖f - fh‖ - C0h * ‖fh‖) ^ 2 := sq_nonneg _
    nlinarith
  have hrhs_nonneg : 0 ≤ stokesAPrioriConst κh C0h * ‖f‖ :=
    mul_nonneg (stokesAPrioriConst_nonneg κh C0h) (norm_nonneg f)
  exact htri.trans ((sq_le_sq₀ (by positivity) hrhs_nonneg).mp hcs)

/-- **Aubin–Nitsche `L²` a priori error bound (Theorem 6, first inequality, line 440)**:
under the hypotheses of `stokes_apriori_grad_error_le`, for every `f ∈ (L²(Ω))³`,
`‖u - P_h u‖_{L²(Ω)} ≤ C_h ‖u - P_h u‖_{V}` where `u = Δ_s⁻¹ f` and `C_h = √(κ_h² + C_{0,h}²)`. -/
theorem stokes_apriori_l2_error_le (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    {κh C0h : ℝ} (hκh : 0 ≤ κh) (hC0h : 0 ≤ C0h)
    (hπ_orth : ∀ g h : L2Vec3 Ω, ⟪g - πh g, πh h⟫_ℝ = 0)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hκ_est : ∀ g : L2Vec3 Ω,
      ‖stokesInvOp Ω (πh g) -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh g)) : SolenoidalSpace Ω)‖ ≤
        κh * ‖πh g‖)
    (f : L2Vec3 Ω) :
    ‖solenoidalToL2CLM (stokesInvOp Ω f -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω))‖ ≤
      stokesAPrioriConst κh C0h *
        ‖stokesInvOp Ω f -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖ := by
  set err : SolenoidalSpace Ω :=
    stokesInvOp Ω f - (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)
  set eL2 : L2Vec3 Ω := solenoidalToL2CLM err
  set w : SolenoidalSpace Ω := stokesInvOp Ω eL2
  set wh : SolenoidalSpace Ω := (Vh.orthogonalProjectionOnto w : SolenoidalSpace Ω)
  rcases eq_or_lt_of_le (norm_nonneg eL2) with he0 | he_pos
  · rw [← he0]
    exact mul_nonneg (stokesAPrioriConst_nonneg κh C0h) (norm_nonneg err)
  · have herr_orth : err ∈ Vhᗮ := Submodule.sub_starProjection_mem_orthogonal (stokesInvOp Ω f)
    have hwh_orth : ⟪wh, err⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Vh.orthogonalProjectionOnto w).2 herr_orth
    have heL2_sq : ‖eL2‖ ^ 2 = ⟪w - wh, err⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_stokesInvOp_eq eL2 err, inner_sub_left,
        hwh_orth, sub_zero]
    have hw_est : ‖w - wh‖ ≤ stokesAPrioriConst κh C0h * ‖eL2‖ :=
      stokes_apriori_grad_error_le Vh πh hκh hC0h hπ_orth hπ_err hκ_est eL2
    have hmul : ‖eL2‖ ^ 2 ≤ (stokesAPrioriConst κh C0h * ‖err‖) * ‖eL2‖ := by
      calc ‖eL2‖ ^ 2 = ⟪w - wh, err⟫_ℝ := heL2_sq
        _ ≤ |⟪w - wh, err⟫_ℝ| := le_abs_self _
        _ ≤ ‖w - wh‖ * ‖err‖ := abs_real_inner_le_norm _ _
        _ ≤ (stokesAPrioriConst κh C0h * ‖eL2‖) * ‖err‖ :=
            mul_le_mul_of_nonneg_right hw_est (norm_nonneg err)
        _ = (stokesAPrioriConst κh C0h * ‖err‖) * ‖eL2‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hmul) he_pos

/-- **Viscosity-scaled `H¹` projection error bound (Section 3.1, line 483)**:
for `ε > 0` and `𝒜 = stokesLinearEquiv hε`,
`‖(I - P_h)(𝒜⁻¹ f)‖_{V} ≤ (C_h / ε) ‖f‖_{L²(Ω)}`. -/
theorem stokes_viscosity_apriori_grad_error_le (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    {ε κh C0h : ℝ} (hε : 0 < ε) (hκh : 0 ≤ κh) (hC0h : 0 ≤ C0h)
    (hπ_orth : ∀ g h : L2Vec3 Ω, ⟪g - πh g, πh h⟫_ℝ = 0)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hκ_est : ∀ g : L2Vec3 Ω,
      ‖stokesInvOp Ω (πh g) -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh g)) : SolenoidalSpace Ω)‖ ≤
        κh * ‖πh g‖)
    (f : L2Vec3 Ω) :
    ‖Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (l2ToSolenoidalDualCLM f))‖ ≤
      (stokesAPrioriConst κh C0h / ε) * ‖f‖ := by
  have hproj_eq :
      (Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (l2ToSolenoidalDualCLM f)) : SolenoidalSpace Ω) =
      ε⁻¹ • (stokesInvOp Ω f -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)) := by
    rw [stokesLinearEquiv_symm_l2ToSolenoidalDualCLM, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, map_smul, smul_sub]
    rfl
  rw [← Submodule.norm_coe, hproj_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  calc ε⁻¹ * ‖stokesInvOp Ω f -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖
      ≤ ε⁻¹ * (stokesAPrioriConst κh C0h * ‖f‖) :=
        mul_le_mul_of_nonneg_left
          (stokes_apriori_grad_error_le Vh πh hκh hC0h hπ_orth hπ_err hκ_est f)
          (inv_nonneg.mpr hε.le)
    _ = (stokesAPrioriConst κh C0h / ε) * ‖f‖ := by ring

/-- **Viscosity-scaled `L²` projection error bound (line 489)**:
`‖(I - P_h)(𝒜⁻¹ f)‖_{L²(Ω)} ≤ (C_h² / ε) ‖f‖_{L²(Ω)}`. -/
theorem stokes_viscosity_apriori_l2_error_le (Vh : Submodule ℝ (SolenoidalSpace Ω))
    [Vh.HasOrthogonalProjection] (πh : L2Vec3 Ω →L[ℝ] L2Vec3 Ω)
    {ε κh C0h : ℝ} (hε : 0 < ε) (hκh : 0 ≤ κh) (hC0h : 0 ≤ C0h)
    (hπ_orth : ∀ g h : L2Vec3 Ω, ⟪g - πh g, πh h⟫_ℝ = 0)
    (hπ_err : ∀ v : SolenoidalSpace Ω,
      ‖solenoidalToL2CLM v - πh (solenoidalToL2CLM v)‖ ≤ C0h * ‖v‖)
    (hκ_est : ∀ g : L2Vec3 Ω,
      ‖stokesInvOp Ω (πh g) -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω (πh g)) : SolenoidalSpace Ω)‖ ≤
        κh * ‖πh g‖)
    (f : L2Vec3 Ω) :
    ‖solenoidalToL2CLM (Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (l2ToSolenoidalDualCLM f)) :
        SolenoidalSpace Ω)‖ ≤
      (stokesAPrioriConst κh C0h ^ 2 / ε) * ‖f‖ := by
  have hproj_eq :
      (Vhᗮ.orthogonalProjectionOnto
        ((stokesLinearEquiv (Ω := Ω) hε.ne').symm (l2ToSolenoidalDualCLM f)) : SolenoidalSpace Ω) =
      ε⁻¹ • (stokesInvOp Ω f -
        (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)) := by
    rw [stokesLinearEquiv_symm_l2ToSolenoidalDualCLM, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, map_smul, smul_sub]
    rfl
  rw [hproj_eq, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le)]
  have hl2 := stokes_apriori_l2_error_le Vh πh hκh hC0h hπ_orth hπ_err hκ_est f
  have hgrad := stokes_apriori_grad_error_le Vh πh hκh hC0h hπ_orth hπ_err hκ_est f
  calc ε⁻¹ * ‖solenoidalToL2CLM (stokesInvOp Ω f -
          (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω))‖
      ≤ ε⁻¹ * (stokesAPrioriConst κh C0h *
          ‖stokesInvOp Ω f -
            (Vh.orthogonalProjectionOnto (stokesInvOp Ω f) : SolenoidalSpace Ω)‖) :=
        mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * (stokesAPrioriConst κh C0h * (stokesAPrioriConst κh C0h * ‖f‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hgrad (stokesAPrioriConst_nonneg κh C0h))
          (inv_nonneg.mpr hε.le)
    _ = (stokesAPrioriConst κh C0h ^ 2 / ε) * ‖f‖ := by ring

/-- Stokes Poincaré constant `C_P(Ω) = 1 / √λ₁` associated with the first Stokes eigenvalue `λ₁ > 0`
(Section 3.2, lines 548–553). -/
def stokesPoincareConstOfEig (lam1 : ℝ) : ℝ :=
  1 / Real.sqrt lam1

/-- Unfolding formula for `stokesPoincareConstOfEig`. -/
theorem stokesPoincareConstOfEig_def (lam1 : ℝ) :
    stokesPoincareConstOfEig lam1 = 1 / Real.sqrt lam1 := by
  unfold stokesPoincareConstOfEig; rfl

/-- Nonnegativity of `stokesPoincareConstOfEig`. -/
theorem stokesPoincareConstOfEig_nonneg (lam1 : ℝ) :
    0 ≤ stokesPoincareConstOfEig lam1 := by
  rw [stokesPoincareConstOfEig_def]
  positivity

/-- **Solenoidal Poincaré inequality from the first Stokes eigenvalue (lines 548–553)**: if
`0 < lam1` satisfies `lam1 * ‖v‖_{L²(Ω)}² ≤ ‖v‖_{V}²` for all `v ∈ V(Ω)`, then
`‖v‖_{L²(Ω)} ≤ (1 / √lam1) ‖v‖_{V}`. -/
theorem norm_solenoidalToL2CLM_le_of_stokes_eig {lam1 : ℝ} (hlam : 0 < lam1)
    (heig : ∀ v : SolenoidalSpace Ω, lam1 * ‖solenoidalToL2CLM v‖ ^ 2 ≤ ‖v‖ ^ 2)
    (v : SolenoidalSpace Ω) :
    ‖solenoidalToL2CLM v‖ ≤ stokesPoincareConstOfEig lam1 * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (by rw [stokesPoincareConstOfEig_def]; positivity)
  rw [stokesPoincareConstOfEig_def, mul_pow, div_pow, one_pow, Real.sq_sqrt hlam.le,
    one_div_mul_eq_div, le_div_iff₀' hlam]
  exact heig v

end StokesAPriori

end Papers.arxiv_2101_03727
