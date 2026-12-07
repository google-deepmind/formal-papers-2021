module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haixia Li, "Finite time blow-up for the
   heat flow of H-surface with constant mean curvature", arXiv:2104.01513v1,
   https://arxiv.org/abs/2104.01513v1. Original paper copyright (c) 2021 Haixia Li, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01513.Defs

import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.ClassicalSolution
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary

/-!
# Spatial Integration by Parts Identities on `H¹₀(Ω; ℝ³)`

This module establishes the spatial integration-by-parts identities on a bounded open planar domain
`Ω ⊆ ℝ²` used in Section 2 of arXiv:2104.01513v1:

1. **Green's first identity against `u` itself**: for `u ∈ H¹₀(Ω; ℝ³) ∩ C²(Ω; ℝ³)` with
   `D²u ∈ L²(Ω)`, `∫_Ω ⟪u, Δ u⟫ = -dirichletNormSq uSob`.
2. **Green's first identity against a `C¹` zero-boundary test field**:
   for `w ∈ C¹(Ω; ℝ³) ∩ C(Ω̄; ℝ³)` vanishing on `∂Ω` with `Dw ∈ C(Ω̄)`,
   `∫_Ω ⟪w, Δ u⟫ = -∫_Ω (⟪u_x, w_x⟫ + ⟪u_y, w_y⟫)`.
3. **Triple-product integration by parts**:
   `∫_Ω (⟪u, w_x ∧ u_y⟫ + ⟪u, u_x ∧ w_y⟫) = 2 ∫_Ω ⟪w, u_x ∧ u_y⟫`.

## Main declarations

* `Papers.arxiv_2104_01513.memLp_laplacian_coord_of_memLp_iteratedFDeriv`: `L²` integrability of
  coordinate Laplacians from `D²w ∈ L²(Ω)`.
* `Papers.arxiv_2104_01513.integral_inner_laplacian_self`: Green's identity
  `∫_Ω ⟪u, Δ u⟫ = -‖u‖²`.
* `Papers.arxiv_2104_01513.integral_inner_laplacian_test`: Green's identity
  `∫_Ω ⟪w, Δ u⟫ = -∫_Ω (⟪u_x, w_x⟫ + ⟪u_y, w_y⟫)`.
* `Papers.arxiv_2104_01513.integral_tripleVolume_ibp`: triple-product integration by parts.

## Source correspondence

* Section 2, Lemma 1 and Theorem 1 Step I ((2.5)).
-/

public section

noncomputable section

namespace Papers.arxiv_2104_01513

open Bornology Filter InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace Topology

private def basisX2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1

private def basisY2 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1

private lemma norm_basisX2 : ‖basisX2‖ = 1 := by
  simp [basisX2, PiLp.norm_single]

private lemma norm_basisY2 : ‖basisY2‖ = 1 := by
  simp [basisY2, PiLp.norm_single]

private def partialXReal (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f x basisX2

private def partialYReal (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  fderiv ℝ f x basisY2

/-- If `w ∈ C²(Ω; ℝ³)` has `D²w ∈ L²(Ω)`, then each coordinate Laplacian `Δ(wᵢ)` lies in `L²(Ω)`. -/
theorem memLp_laplacian_coord_of_memLp_iteratedFDeriv
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hw_cd : ContDiffOn ℝ 2 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (h2 : MemLp (iteratedFDeriv ℝ 2 w) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (i : Fin 3) :
    MemLp (Δ (fun y ↦ w y i)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hwi : ContDiffOn ℝ 2 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
  have hmeas : AEStronglyMeasurable (Δ (fun y ↦ w y i)) μ :=
    (hwi.continuousOn_laplacian hO).aestronglyMeasurable hO.measurableSet
  refine (h2.norm.const_mul (2 : ℝ)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem hO.measurableSet] with x hx
  have hx_cd : ContDiffAt ℝ 2 w x := (hw_cd x hx).contDiffAt (hO.mem_nhds hx)
  have hlap_eq : Δ (fun y ↦ w y i) x = Δ w x i := (laplacian_apply hx_cd i).symm
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hlap_sum : Δ w x =
      iteratedFDeriv ℝ 2 w x ![b 0, b 0] + iteratedFDeriv ℝ 2 w x ![b 1, b 1] := by
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis w b]
    exact Fin.sum_univ_two _
  have hterm (j : Fin 2) : ‖iteratedFDeriv ℝ 2 w x ![b j, b j]‖ ≤ ‖iteratedFDeriv ℝ 2 w x‖ := by
    calc ‖iteratedFDeriv ℝ 2 w x ![b j, b j]‖
        ≤ ‖iteratedFDeriv ℝ 2 w x‖ * ∏ k : Fin 2, ‖(![b j, b j] : Fin 2 → _) k‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ = ‖iteratedFDeriv ℝ 2 w x‖ := by
          rw [Fin.prod_univ_two]
          simp [b.orthonormal.1 j]
  rw [hlap_eq, Real.norm_eq_abs]
  calc |(Δ w x).ofLp i| ≤ ‖Δ w x‖ := PiLp.norm_apply_le (Δ w x) i
    _ ≤ ‖iteratedFDeriv ℝ 2 w x ![b 0, b 0]‖ + ‖iteratedFDeriv ℝ 2 w x ![b 1, b 1]‖ := by
        rw [hlap_sum]; exact norm_add_le _ _
    _ ≤ 2 * ‖iteratedFDeriv ℝ 2 w x‖ := by linarith [hterm 0, hterm 1]

private lemma exists_w1p0_of_contDiffOn_one
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
    (hdw_cont : ContinuousOn dw (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdw_eq : EqOn (fderiv ℝ w) dw (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ v : TauCeti.W1p0 volume Omega 2,
      (TauCeti.W1p.value (v : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] w ∧
      (TauCeti.W1p.gradient (v : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[volume.restrict Omega] ∇ w := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hOm := hO.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  obtain ⟨Sw, hSw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hw_cont
  obtain ⟨Sdw, hSdw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdw_cont
  have hv : MemLp w 2 μ := by
    refine MemLp.of_bound (hw_cd.continuousOn.aestronglyMeasurable hOm) (max Sw 0) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs]
    exact (hSw x (subset_closure hx)).trans (le_max_left _ _)
  have hg : MemLp (∇ w) 2 μ := by
    have hgm : AEStronglyMeasurable (∇ w) μ :=
      (TauCeti.measurable_gradient w).aestronglyMeasurable
    refine MemLp.of_bound hgm (max Sdw 0) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    have hgn : ‖∇ w x‖ = ‖fderiv ℝ w x‖ := by simp [gradient]
    rw [hgn, hdw_eq hx]
    exact (hSdw x (subset_closure hx)).trans (le_max_left _ _)
  obtain ⟨U, hUv, hUg⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn hw_cd hv hg
  refine ⟨⟨U, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure
    ENNReal.ofNat_ne_top hOmega_bdd hw_cont hw_zero hUv⟩, hUv, hUg⟩

private lemma inner_gradient_eq_partialX_add_partialY
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) :
    ∑ i : Fin 3, ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ =
      ⟪partialX u x, partialX w x⟫_ℝ + ⟪partialY u x, partialY w x⟫_ℝ := by
  have hcomp (i : Fin 3) :
      ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ =
        partialX u x i * partialX w x i + partialY u x i * partialY w x i := by
    have hu0 : ∇ (fun y ↦ u y i) x 0 = partialX u x i := by
      have hi : ⟪basisX2, ∇ (fun y ↦ u y i) x⟫_ℝ = (∇ (fun y ↦ u y i) x).ofLp 0 := by
        simpa [basisX2, one_mul] using
          EuclideanSpace.inner_single_left 0 (1 : ℝ) (∇ (fun y ↦ u y i) x)
      dsimp only [basisX2] at hi
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialX_apply hu i]
    have hu1 : ∇ (fun y ↦ u y i) x 1 = partialY u x i := by
      have hi : ⟪basisY2, ∇ (fun y ↦ u y i) x⟫_ℝ = (∇ (fun y ↦ u y i) x).ofLp 1 := by
        simpa [basisY2, one_mul] using
          EuclideanSpace.inner_single_left 1 (1 : ℝ) (∇ (fun y ↦ u y i) x)
      dsimp only [basisY2] at hi
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialY_apply hu i]
    have hw0 : ∇ (fun y ↦ w y i) x 0 = partialX w x i := by
      have hi : ⟪basisX2, ∇ (fun y ↦ w y i) x⟫_ℝ = (∇ (fun y ↦ w y i) x).ofLp 0 := by
        simpa [basisX2, one_mul] using
          EuclideanSpace.inner_single_left 0 (1 : ℝ) (∇ (fun y ↦ w y i) x)
      dsimp only [basisX2] at hi
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialX_apply hw i]
    have hw1 : ∇ (fun y ↦ w y i) x 1 = partialY w x i := by
      have hi : ⟪basisY2, ∇ (fun y ↦ w y i) x⟫_ℝ = (∇ (fun y ↦ w y i) x).ofLp 1 := by
        simpa [basisY2, one_mul] using
          EuclideanSpace.inner_single_left 1 (1 : ℝ) (∇ (fun y ↦ w y i) x)
      dsimp only [basisY2] at hi
      rw [← hi, real_inner_comm, ← toDual_apply_apply, toDual_gradient, partialY_apply hw i]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
      hu0, hu1, hw0, hw1]
    ring
  simp_rw [hcomp, Finset.sum_add_distrib, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  ring

/-- Green's first identity for the vector Laplacian against `u ∈ H¹₀(Ω; ℝ³) ∩ C²(Ω; ℝ³)`
assuming `Δ(uᵢ) ∈ L²(Ω)`: `∫_Ω ⟪u, Δ u⟫ = -dirichletNormSq uSob`. -/
theorem integral_inner_laplacian_self_of_memLp_laplacian
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {uSob : H10Vec3 Omega} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u x i)
    (hu_Δ : ∀ i : Fin 3, MemLp (Δ (fun y ↦ u y i)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u x, Δ u x⟫_ℝ =
      -dirichletNormSq uSob := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hterm (i : Fin 3) :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), u x i * Δ u x i =
        -‖TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
    have hgreen : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (uSob i : TauCeti.W1p volume Omega 2) (uSob i : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          -Δ (fun y ↦ u y i) x *
            TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) x :=
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
        (u := (uSob i : TauCeti.W1p volume Omega 2))
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd)
        (hu_ae i) (hu_Δ i) (uSob i)
    have hleft : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (uSob i : TauCeti.W1p volume Omega 2) (uSob i : TauCeti.W1p volume Omega 2) =
        ‖TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2)‖ ^ 2 := by
      rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply,
        ← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    have hright : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        -Δ (fun y ↦ u y i) x *
          TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) x =
        -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), u x i * Δ u x i) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae i, ae_restrict_mem hO.measurableSet] with x hval hxΩ
      have hx_cd : ContDiffAt ℝ 2 u x := (hu_cd x hxΩ).contDiffAt (hO.mem_nhds hxΩ)
      rw [hval, laplacian_apply hx_cd i]
      ring
    linarith [hgreen, hleft, hright]
  have hint (i : Fin 3) : Integrable (fun x ↦ u x i * Δ u x i) μ := by
    have h1 : MemLp (fun x ↦ u x i) 2 μ :=
      (Lp.memLp (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2))).ae_eq (hu_ae i)
    have h2 : MemLp (fun x ↦ Δ u x i) 2 μ := by
      refine (hu_Δ i).ae_eq ?_
      filter_upwards [ae_restrict_mem hO.measurableSet] with x hxΩ
      exact (laplacian_apply ((hu_cd x hxΩ).contDiffAt (hO.mem_nhds hxΩ)) i).symm
    exact h1.integrable_mul h2
  have hsum : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u x, Δ u x⟫_ℝ =
      ∑ i : Fin 3, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), u x i * Δ u x i := by
    have hpt : (fun x ↦ ⟪u x, Δ u x⟫_ℝ) =
        fun x ↦ (u x 0 * Δ u x 0 + u x 1 * Δ u x 1) + u x 2 * Δ u x 2 := by
      ext x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [hpt,
      MeasureTheory.integral_add
        (f := fun x ↦ u x 0 * Δ u x 0 + u x 1 * Δ u x 1) (g := fun x ↦ u x 2 * Δ u x 2)
        ((hint 0).add (hint 1)) (hint 2),
      MeasureTheory.integral_add
        (f := fun x ↦ u x 0 * Δ u x 0) (g := fun x ↦ u x 1 * Δ u x 1)
        (hint 0) (hint 1),
      Fin.sum_univ_three]
  rw [hsum, dirichletNormSq_def]
  simp_rw [hterm, Finset.sum_neg_distrib]

/-- Green's first identity for the vector Laplacian against `u ∈ H¹₀(Ω; ℝ³) ∩ C²(Ω; ℝ³)`:
`∫_Ω ⟪u, Δ u⟫ = -dirichletNormSq uSob`. -/
theorem integral_inner_laplacian_self
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {uSob : H10Vec3 Omega} {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u x i)
    (hu_h2 : MemLp (iteratedFDeriv ℝ 2 u) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪u x, Δ u x⟫_ℝ =
      -dirichletNormSq uSob :=
  integral_inner_laplacian_self_of_memLp_laplacian hu_cd hu_ae
    (fun i ↦ memLp_laplacian_coord_of_memLp_iteratedFDeriv hu_cd hu_h2 i)

/-- Green's first identity for the vector Laplacian against a `C¹` zero-boundary test field
`w ∈ H¹₀(Ω; ℝ³)` assuming `Δ(uᵢ) ∈ L²(Ω)`:
`∫_Ω ⟪w, Δ u⟫ = -∫_Ω (⟪u_x, w_x⟫ + ⟪u_y, w_y⟫)`. -/
theorem integral_inner_laplacian_test_of_memLp_laplacian
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {uSob : H10Vec3 Omega} {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u x i)
    (hu_Δ : ∀ i : Fin 3, MemLp (Δ (fun y ↦ u y i)) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
    (hdw_cont : ContinuousOn dw (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdw_eq : EqOn (fderiv ℝ w) dw (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪w x, Δ u x⟫_ℝ =
      -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪partialX u x, partialX w x⟫_ℝ + ⟪partialY u x, partialY w x⟫_ℝ)) := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hOm := hO.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  obtain ⟨Sw, hSw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hw_cont
  obtain ⟨Sdw, hSdw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdw_cont
  have hu_diff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ u x :=
    fun x hx ↦ (hu_cd.differentiableOn two_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hw_diff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w x :=
    fun x hx ↦ (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hgrad_u (i : Fin 3) :
      (TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] ∇ (fun y ↦ u y i) := by
    have hui : ContDiffOn ℝ 1 (fun y ↦ u y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
        (hu_cd.of_le one_le_two)
    have hf : ContinuousOn (fderiv ℝ (fun y ↦ u y i)) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      hui.continuousOn_fderiv_of_isOpen hO le_rfl
    have hdi : ∀ y ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (fun z ↦ u z i) y :=
      fun y hy ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).differentiableAt.comp
        y (hu_diff y hy)
    have heq := ((TauCeti.W1p.hasWeakFDerivOn (uSob i : TauCeti.W1p volume Omega 2)).congr_ae
      (hu_ae i)).ae_eq_fderiv (hf.locallyIntegrableOn hOm) hdi
    filter_upwards [heq] with y hy
    exact (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by rw [toDual_gradient]; exact hy)
  have hcoord (i : Fin 3) :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i * Δ u x i =
        -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ) := by
    have hwi_cd : ContDiffOn ℝ 1 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
    have hwi_cont : ContinuousOn (fun y ↦ w y i)
        (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
        hw_cont
    have hwi_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i = 0 :=
      fun x hx ↦ by simp [hw_zero x hx]
    let dwi : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      fun x ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (dw x)
    have hdwi_cont : ContinuousOn dwi (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
      have hL : Continuous (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp A) :=
        (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) ℝ
          (EuclideanSpace.proj i)).continuous
      exact hL.comp_continuousOn hdw_cont
    have hdwi_eq :
        EqOn (fderiv ℝ (fun y ↦ w y i)) dwi (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
      intro x hx
      have hfd : fderiv ℝ (fun y ↦ w y i) x =
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ w x) :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
          (hw_diff x hx).hasFDerivAt).fderiv
      rw [hfd]
      dsimp only [dwi]
      rw [hdw_eq hx]
    obtain ⟨vi, hvi_val, hvi_grad⟩ :=
      exists_w1p0_of_contDiffOn_one hOmega_bdd hwi_cd hwi_cont hwi_zero hdwi_cont hdwi_eq
    have hgreen : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (uSob i : TauCeti.W1p volume Omega 2) (vi : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          -Δ (fun y ↦ u y i) x *
            TauCeti.W1p.value (vi : TauCeti.W1p volume Omega 2) x :=
      TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
        (u := (uSob i : TauCeti.W1p volume Omega 2))
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hu_cd)
        (hu_ae i) (hu_Δ i) vi
    have hleft : TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        (uSob i : TauCeti.W1p volume Omega 2) (vi : TauCeti.W1p volume Omega 2) =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ := by
      rw [TauCeti.PDE.energyFormH1_one_zero_zero_apply]
      refine integral_congr_ae ?_
      filter_upwards [hgrad_u i, hvi_grad] with x hgu hgv
      rw [hgu, hgv, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      simp only [dotProduct, Fin.sum_univ_two]
      ring
    have hright : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        -Δ (fun y ↦ u y i) x * TauCeti.W1p.value (vi : TauCeti.W1p volume Omega 2) x =
        -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i * Δ u x i) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [hvi_val, ae_restrict_mem hOm] with x hval hxΩ
      rw [hval, laplacian_apply ((hu_cd x hxΩ).contDiffAt (hO.mem_nhds hxΩ)) i]
      ring
    linarith [hgreen, hleft, hright]
  have hint1 (i : Fin 3) : Integrable (fun x ↦ w x i * Δ u x i) μ := by
    have hwi : MemLp (fun x ↦ w x i) 2 μ := by
      have hm : AEStronglyMeasurable (fun x ↦ w x i) μ :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
          hw_cd.continuousOn).aestronglyMeasurable hOm
      refine MemLp.of_bound hm (max Sw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      exact (PiLp.norm_apply_le (w x) i).trans ((hSw x (subset_closure hx)).trans (le_max_left _ _))
    have hΔi : MemLp (fun x ↦ Δ u x i) 2 μ := by
      refine (hu_Δ i).ae_eq ?_
      filter_upwards [ae_restrict_mem hOm] with x hxΩ
      exact (laplacian_apply ((hu_cd x hxΩ).contDiffAt (hO.mem_nhds hxΩ)) i).symm
    exact hwi.integrable_mul hΔi
  have hint2 (i : Fin 3) :
      Integrable (fun x ↦ ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ) μ := by
    have hgu : MemLp (fun x ↦ ∇ (fun y ↦ u y i) x) 2 μ :=
      (Lp.memLp (TauCeti.W1p.gradient (uSob i : TauCeti.W1p volume Omega 2))).ae_eq (hgrad_u i)
    have hgw : MemLp (fun x ↦ ∇ (fun y ↦ w y i) x) 2 μ := by
      refine MemLp.of_bound (TauCeti.measurable_gradient _).aestronglyMeasurable (max Sdw 0) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      have hfd : fderiv ℝ (fun y ↦ w y i) x =
          (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ w x) :=
        ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
          (hw_diff x hx).hasFDerivAt).fderiv
      have hn : ‖∇ (fun y ↦ w y i) x‖ ≤ ‖dw x‖ := by
        calc ‖∇ (fun y ↦ w y i) x‖ = ‖fderiv ℝ (fun y ↦ w y i) x‖ := by simp [gradient]
          _ = ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ w x)‖ := by
              rw [hfd]
          _ ≤ ‖(EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)‖ * ‖fderiv ℝ w x‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * ‖dw x‖ := by
              rw [hdw_eq hx]
              exact mul_le_mul_of_nonneg_right
                (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                  simpa [one_mul] using PiLp.norm_apply_le v i) (norm_nonneg _)
          _ = ‖dw x‖ := one_mul _
      exact hn.trans ((hSdw x (subset_closure hx)).trans (le_max_left _ _))
    refine (hgu.norm.integrable_mul hgw.norm).mono'
      (hgu.aestronglyMeasurable.inner hgw.aestronglyMeasurable) ?_
    filter_upwards with x
    exact abs_real_inner_le_norm _ _
  have hsum1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪w x, Δ u x⟫_ℝ =
      ∑ i : Fin 3, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i * Δ u x i := by
    have hpt : (fun x ↦ ⟪w x, Δ u x⟫_ℝ) =
        fun x ↦ (w x 0 * Δ u x 0 + w x 1 * Δ u x 1) + w x 2 * Δ u x 2 := by
      ext x
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        Fin.sum_univ_three]
      ring
    rw [hpt,
      MeasureTheory.integral_add
        (f := fun x ↦ w x 0 * Δ u x 0 + w x 1 * Δ u x 1) (g := fun x ↦ w x 2 * Δ u x 2)
        ((hint1 0).add (hint1 1)) (hint1 2),
      MeasureTheory.integral_add
        (f := fun x ↦ w x 0 * Δ u x 0) (g := fun x ↦ w x 1 * Δ u x 1)
        (hint1 0) (hint1 1),
      Fin.sum_univ_three]
  have hsum2 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪partialX u x, partialX w x⟫_ℝ + ⟪partialY u x, partialY w x⟫_ℝ) =
      ∑ i : Fin 3, ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ := by
    have hae : (fun x ↦ ⟪partialX u x, partialX w x⟫_ℝ + ⟪partialY u x, partialY w x⟫_ℝ) =ᵐ[μ]
        fun x ↦ (⟪∇ (fun y ↦ u y 0) x, ∇ (fun y ↦ w y 0) x⟫_ℝ +
          ⟪∇ (fun y ↦ u y 1) x, ∇ (fun y ↦ w y 1) x⟫_ℝ) +
          ⟪∇ (fun y ↦ u y 2) x, ∇ (fun y ↦ w y 2) x⟫_ℝ := by
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [← inner_gradient_eq_partialX_add_partialY (hu_diff x hx) (hw_diff x hx),
        Fin.sum_univ_three]
    rw [integral_congr_ae hae,
      MeasureTheory.integral_add
        (f := fun x ↦ ⟪∇ (fun y ↦ u y 0) x, ∇ (fun y ↦ w y 0) x⟫_ℝ +
          ⟪∇ (fun y ↦ u y 1) x, ∇ (fun y ↦ w y 1) x⟫_ℝ)
        (g := fun x ↦ ⟪∇ (fun y ↦ u y 2) x, ∇ (fun y ↦ w y 2) x⟫_ℝ)
        ((hint2 0).add (hint2 1)) (hint2 2),
      MeasureTheory.integral_add
        (f := fun x ↦ ⟪∇ (fun y ↦ u y 0) x, ∇ (fun y ↦ w y 0) x⟫_ℝ)
        (g := fun x ↦ ⟪∇ (fun y ↦ u y 1) x, ∇ (fun y ↦ w y 1) x⟫_ℝ)
        (hint2 0) (hint2 1),
      Fin.sum_univ_three]
  rw [hsum1, hsum2]
  simp_rw [hcoord, Finset.sum_neg_distrib]

/-- Green's first identity for the vector Laplacian against a `C¹` zero-boundary test field
`w ∈ H¹₀(Ω; ℝ³)`: `∫_Ω ⟪w, Δ u⟫ = -∫_Ω (⟪u_x, w_x⟫ + ⟪u_y, w_y⟫)`. -/
theorem integral_inner_laplacian_test
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {uSob : H10Vec3 Omega} {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_ae : ∀ i : Fin 3,
      (TauCeti.W1p.value (uSob i : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict Omega] fun x ↦ u x i)
    (hu_h2 : MemLp (iteratedFDeriv ℝ 2 u) 2
      (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
    (hdw_cont : ContinuousOn dw (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdw_eq : EqOn (fderiv ℝ w) dw (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), ⟪w x, Δ u x⟫_ℝ =
      -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (⟪partialX u x, partialX w x⟫_ℝ + ⟪partialY u x, partialY w x⟫_ℝ)) :=
  integral_inner_laplacian_test_of_memLp_laplacian hOmega_bdd hu_cd hu_ae
    (fun i ↦ memLp_laplacian_coord_of_memLp_iteratedFDeriv hu_cd hu_h2 i)
    hw_cd hw_cont hw_zero hdw_cont hdw_eq

private lemma hasFDerivAt_inner_vec3Cross_of_contDiffOn
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiffOn ℝ 1 f (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hg : ContDiffOn ℝ 1 g (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (c : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    HasFDerivAt (fun y ↦ ⟪c, vec3Cross (f y) (g y)⟫_ℝ)
      ((innerSL ℝ c).comp
        (vec3CrossBilinL.precompR (EuclideanSpace ℝ (Fin 2)) (f x) (fderiv ℝ g x) +
          vec3CrossBilinL.precompL (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ f x) (g x))) x := by
  have hO := Omega.isOpen
  have hdf : HasFDerivAt f (fderiv ℝ f x) x :=
    ((hf.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
  have hdg : HasFDerivAt g (fderiv ℝ g x) x :=
    ((hg.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)).hasFDerivAt
  simpa only [Function.comp_def, innerSL_apply_apply, vec3CrossBilinL_apply] using
    (innerSL ℝ c).hasFDerivAt.comp x (vec3CrossBilinL.hasFDerivAt_of_bilinear hdf hdg)

private lemma continuousOn_inner_vec3Cross
    {s : Set (EuclideanSpace ℝ (Fin 2))}
    {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) (c : EuclideanSpace ℝ (Fin 3)) :
    ContinuousOn (fun x ↦ ⟪c, vec3Cross (f x) (g x)⟫_ℝ) s := by
  have h := (innerSL ℝ c).continuous.comp_continuousOn
    (vec3CrossBilinL.continuous₂.comp_continuousOn (hf.prodMk hg))
  simpa only [Function.comp_def, Function.uncurry_apply_pair, vec3CrossBilinL_apply,
    innerSL_apply_apply] using h

private lemma l2_inner_toLp
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : MemLp f 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (g : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2))))) :
    ⟪hf.toLp f, g⟫_ℝ =
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), g x * f x := by
  rw [L2.inner_def]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun x hx ↦ by
    dsimp only
    rw [hx, RCLike.inner_apply, conj_trivial])

private lemma integral_add_sub_two_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    ∫ x, (f x + g x - 2 * h x) ∂μ = ∫ x, f x ∂μ + (∫ x, g x ∂μ - 2 * ∫ x, h x ∂μ) := by
  rw [MeasureTheory.integral_sub (f := fun x ↦ f x + g x) (g := fun x ↦ 2 * h x)
      (hf.add hg) (hh.const_mul 2),
    MeasureTheory.integral_add (f := f) (g := g) hf hg,
    MeasureTheory.integral_const_mul]
  ring

private lemma integral_sum_three {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f0 f1 f2 : α → ℝ} (h0 : Integrable f0 μ) (h1 : Integrable f1 μ) (h2 : Integrable f2 μ) :
    ∫ x, (f0 x + f1 x + f2 x) ∂μ = ∫ x, f0 x ∂μ + ∫ x, f1 x ∂μ + ∫ x, f2 x ∂μ := by
  rw [MeasureTheory.integral_add (f := fun x ↦ f0 x + f1 x) (g := f2) (h0.add h1) h2,
    MeasureTheory.integral_add (f := f0) (g := f1) h0 h1]

private lemma integral_sub_three_ae_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a1 b1 a2 b2 a3 b3 ψ1 ψ2 ρ : α → ℝ}
    (ha1 : a1 =ᵐ[μ] b1) (ha2 : a2 =ᵐ[μ] b2) (ha3 : a3 =ᵐ[μ] b3)
    (hzero : ∫ x, (a1 x * ψ1 x + a2 x * ψ2 x - 2 * a3 x * ρ x) ∂μ = 0) :
    ∫ x, (b1 x * ψ1 x + b2 x * ψ2 x - 2 * b3 x * ρ x) ∂μ = 0 := by
  refine (integral_congr_ae ?_).symm.trans hzero
  filter_upwards [ha1, ha2, ha3] with x h1 h2 h3
  rw [h1, h2, h3]

private lemma integral_tripleVolume_ibp_coord
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
    (hdw_cont : ContinuousOn dw (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdw_eq : EqOn (fderiv ℝ w) dw (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {ψ1 ψ2 ρ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {dψ1 dψ2 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)}
    (hψ1_mem : MemLp ψ1 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hψ2_mem : MemLp ψ2 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hρ_mem : MemLp ρ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hd1_on : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt ψ1 (dψ1 x) x)
    (hd2_on : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt ψ2 (dψ2 x) x)
    (hc1 : ContinuousOn dψ1 (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hc2 : ContinuousOn dψ2 (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hdiv_pt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      dψ1 x basisX2 + dψ2 x basisY2 = -2 * ρ x)
    (i : Fin 3) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      (partialXReal (fun y ↦ w y i) x * ψ1 x + partialYReal (fun y ↦ w y i) x * ψ2 x) =
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i * ρ x := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hOm := hO.measurableSet
  have : IsFiniteMeasure μ := ⟨by simp [μ, hOmega_bdd.measure_lt_top]⟩
  have hw_diff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w x :=
    fun x hx ↦ (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  let g1 : Lp ℝ 2 μ := hψ1_mem.toLp ψ1
  let g2 : Lp ℝ 2 μ := hψ2_mem.toLp ψ2
  let g3 : Lp ℝ 2 μ := hρ_mem.toLp ρ
  let L : TauCeti.W1p volume Omega 2 → ℝ := fun z ↦
    ⟪g1, TauCeti.PDE.w1pPartialDerivL 0 z⟫_ℝ +
    (⟪g2, TauCeti.PDE.w1pPartialDerivL 1 z⟫_ℝ -
      2 * ⟪g3, TauCeti.W1p.valueL z⟫_ℝ)
  have hL_cont : Continuous L :=
    ((innerSL ℝ g1).continuous.comp (TauCeti.PDE.w1pPartialDerivL 0).continuous).add
      (((innerSL ℝ g2).continuous.comp (TauCeti.PDE.w1pPartialDerivL 1).continuous).sub
        (continuous_const.mul ((innerSL ℝ g3).continuous.comp TauCeti.W1p.valueL.continuous)))
  have hL_apply (z : TauCeti.W1p volume Omega 2) :
      L z = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x +
          TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x -
          2 * TauCeti.W1p.value z x * ρ x) := by
    have h1 : ⟪g1, TauCeti.PDE.w1pPartialDerivL 0 z⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x :=
      l2_inner_toLp hψ1_mem _
    have h2 : ⟪g2, TauCeti.PDE.w1pPartialDerivL 1 z⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x :=
      l2_inner_toLp hψ2_mem _
    have h3 : ⟪g3, TauCeti.W1p.valueL z⟫_ℝ =
        ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          TauCeti.W1p.value z x * ρ x := by
      rw [TauCeti.W1p.valueL_apply]
      exact l2_inner_toLp hρ_mem _
    have hint_a : Integrable (fun x ↦ TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x) μ :=
      (Lp.memLp (TauCeti.PDE.w1pPartialDerivL 0 z)).integrable_mul hψ1_mem
    have hint_b : Integrable (fun x ↦ TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x) μ :=
      (Lp.memLp (TauCeti.PDE.w1pPartialDerivL 1 z)).integrable_mul hψ2_mem
    have hint_c : Integrable (fun x ↦ TauCeti.W1p.value z x * ρ x) μ :=
      (Lp.memLp (TauCeti.W1p.value z)).integrable_mul hρ_mem
    dsimp only [L]
    calc ⟪g1, TauCeti.PDE.w1pPartialDerivL 0 z⟫_ℝ +
            (⟪g2, TauCeti.PDE.w1pPartialDerivL 1 z⟫_ℝ - 2 * ⟪g3, TauCeti.W1p.valueL z⟫_ℝ)
        = (∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x) +
            ((∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
              TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x) -
              2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
                TauCeti.W1p.value z x * ρ x) :=
          congrArg₂ (· + ·) h1 (congrArg₂ (· - ·) h2 (congrArg (2 * ·) h3))
      _ = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x +
              TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x -
              2 * (TauCeti.W1p.value z x * ρ x)) :=
          (integral_add_sub_two_mul hint_a hint_b hint_c).symm
      _ = ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
            (TauCeti.PDE.w1pPartialDerivL 0 z x * ψ1 x +
              TauCeti.PDE.w1pPartialDerivL 1 z x * ψ2 x -
              2 * TauCeti.W1p.value z x * ρ x) := by
          simp_rw [mul_assoc (2 : ℝ)]
  have hL_test : ∀ φ : 𝓓(Omega, ℝ),
      L (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) = 0 := by
    intro φ
    have hw1 : TauCeti.HasWeakFDerivOn volume Omega ψ1 (fderiv ℝ ψ1) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hc1.congr fun x hx ↦ (hd1_on x hx).fderiv).locallyIntegrableOn hOm)
        fun x hx ↦ (hd1_on x hx).differentiableAt
    have hw2 : TauCeti.HasWeakFDerivOn volume Omega ψ2 (fderiv ℝ ψ2) :=
      TauCeti.hasWeakFDerivOn_of_differentiableOn
        ((hc2.congr fun x hx ↦ (hd2_on x hx).fderiv).locallyIntegrableOn hOm)
        fun x hx ↦ (hd2_on x hx).differentiableAt
    have hibp1 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 * ψ1 x =
        -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ1 x basisX2 := by
      have h :=
        (TauCeti.hasWeakFDerivOn_iff.1 hw1 basisX2).integral_lineDeriv_smul_eq_neg_integral_smul φ
      simp only [smul_eq_mul] at h
      simp_rw [← smul_eq_mul]
      rw [TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      simp only [smul_eq_mul]
      rw [h]
      congr 1
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2)))
        · dsimp only
          rw [(hd1_on x hxΩ).fderiv]
        · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hxt ↦ hxΩ (φ.tsupport_subset hxt)
          simp [h0]
      · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (φ.tsupport_subset hxt)
        simp [h0]
    have hibp2 : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 * ψ2 x =
        -∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ2 x basisY2 := by
      have h :=
        (TauCeti.hasWeakFDerivOn_iff.1 hw2 basisY2).integral_lineDeriv_smul_eq_neg_integral_smul φ
      simp only [smul_eq_mul] at h
      simp_rw [← smul_eq_mul]
      rw [TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul]
      simp only [smul_eq_mul]
      rw [h]
      congr 1
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_]
      · refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        by_cases hxΩ : x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2)))
        · dsimp only
          rw [(hd2_on x hxΩ).fderiv]
        · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport fun hxt ↦ hxΩ (φ.tsupport_subset hxt)
          simp [h0]
      · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hxt ↦ hx (φ.tsupport_subset hxt)
        simp [h0]
    have hpd0_ae :
        (TauCeti.PDE.w1pPartialDerivL 0 (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
          fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 := by
      filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae 0
          (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ),
        TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
      rw [hx1, TauCeti.W1p.gradient_ofTestFunctionₗ, hx2, ← toDual_apply_apply, toDual_gradient,
        DifferentiableAt.lineDeriv_eq_fderiv (φ.contDiff.differentiable (by simp) x)]
      rfl
    have hpd1_ae :
        (TauCeti.PDE.w1pPartialDerivL 1 (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ]
          fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 := by
      filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae 1
          (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ),
        TauCeti.gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x hx1 hx2
      rw [hx1, TauCeti.W1p.gradient_ofTestFunctionₗ, hx2, ← toDual_apply_apply, toDual_gradient,
        DifferentiableAt.lineDeriv_eq_fderiv (φ.contDiff.differentiable (by simp) x)]
      rfl
    have hval_ae :
        (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) :
          EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] (φ : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      rw [TauCeti.W1p.value_ofTestFunctionₗ]
      exact TauCeti.testFunctionLp_apply_ae (mu := volume) 2 φ
    rw [hL_apply]
    have hae_eq :
        (fun x ↦ TauCeti.PDE.w1pPartialDerivL 0 (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x *
            ψ1 x +
          TauCeti.PDE.w1pPartialDerivL 1 (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x *
            ψ2 x -
          2 * TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ) x * ρ x) =ᵐ[μ]
        fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 * ψ1 x +
          lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 * ψ2 x -
          2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ρ x := by
      filter_upwards [hpd0_ae, hpd1_ae, hval_ae] with x h0 h1 hv
      rw [h0, h1, hv]
    rw [integral_congr_ae hae_eq]
    have hφ_mem : MemLp (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x) 2 μ :=
      (Lp.memLp (TauCeti.W1p.value
        (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ))).ae_eq hval_ae
    have hint_a : Integrable
        (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 * ψ1 x) μ :=
      ((Lp.memLp (TauCeti.PDE.w1pPartialDerivL 0
        (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ))).ae_eq hpd0_ae).integrable_mul hψ1_mem
    have hint_b : Integrable
        (fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 * ψ2 x) μ :=
      ((Lp.memLp (TauCeti.PDE.w1pPartialDerivL 1
        (TauCeti.W1p.ofTestFunctionₗ volume Omega 2 φ))).ae_eq hpd1_ae).integrable_mul hψ2_mem
    have hint_c : Integrable (fun x ↦ 2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ρ x) μ := by
      have h' := (hφ_mem.integrable_mul hρ_mem).const_mul 2
      refine h'.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Pi.mul_apply]
      ring
    have hint_d1 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ1 x basisX2) μ := by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn
        (((ContinuousLinearMap.apply ℝ ℝ basisX2).continuous.comp_continuousOn hc1).mono
          φ.tsupport_subset)
      have hmeas : AEStronglyMeasurable
          (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ1 x basisX2) μ :=
        (φ.contDiff.continuous.continuousOn.mul
          ((ContinuousLinearMap.apply ℝ ℝ basisX2).continuous.comp_continuousOn
            hc1)).aestronglyMeasurable hOm
      refine ((hφ_mem.norm.const_mul (max B 0)).integrable one_le_two).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hOm] with x _
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB x hxK).trans (le_max_left _ _)) (abs_nonneg _)
      · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport hxK
        simp [h0]
    have hint_d2 : Integrable (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ2 x basisY2) μ := by
      obtain ⟨B, hB⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn
        (((ContinuousLinearMap.apply ℝ ℝ basisY2).continuous.comp_continuousOn hc2).mono
          φ.tsupport_subset)
      have hmeas : AEStronglyMeasurable
          (fun x ↦ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ2 x basisY2) μ :=
        (φ.contDiff.continuous.continuousOn.mul
          ((ContinuousLinearMap.apply ℝ ℝ basisY2).continuous.comp_continuousOn
            hc2)).aestronglyMeasurable hOm
      refine ((hφ_mem.norm.const_mul (max B 0)).integrable one_le_two).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hOm] with x _
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hxK : x ∈ tsupport (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_right ((hB x hxK).trans (le_max_left _ _)) (abs_nonneg _)
      · have h0 : (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport hxK
        simp [h0]
    rw [MeasureTheory.integral_sub
          (f := fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 * ψ1 x +
            lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 * ψ2 x)
          (g := fun x ↦ 2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ρ x)
          (hint_a.add hint_b) hint_c,
      MeasureTheory.integral_add
          (f := fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisX2 * ψ1 x)
          (g := fun x ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x basisY2 * ψ2 x)
          hint_a hint_b,
      hibp1, hibp2, ← neg_add, ← integral_add hint_d1 hint_d2]
    have hcomb_int : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ((φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ1 x basisX2 +
          (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ2 x basisY2) =
        -(∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ρ x) := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem hOm] with x hxΩ
      calc (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ1 x basisX2 +
            (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * dψ2 x basisY2
          = (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (dψ1 x basisX2 + dψ2 x basisY2) := by ring
        _ = (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * (-2 * ρ x) := by rw [hdiv_pt x hxΩ]
        _ = -(2 * (φ : EuclideanSpace ℝ (Fin 2) → ℝ) x * ρ x) := by ring
    rw [hcomb_int]
    ring
  have hwi_cd : ContDiffOn ℝ 1 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
  have hwi_cont : ContinuousOn (fun y ↦ w y i)
      (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp_continuousOn
      hw_cont
  have hwi_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x i = 0 :=
    fun x hx ↦ by simp [hw_zero x hx]
  let dwi : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    fun x ↦ (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (dw x)
  have hdwi_cont : ContinuousOn dwi (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))) := by
    have hL : Continuous (fun A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) ↦
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp A) :=
      (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 3)) ℝ
        (EuclideanSpace.proj i)).continuous
    exact hL.comp_continuousOn hdw_cont
  have hdwi_eq :
      EqOn (fderiv ℝ (fun y ↦ w y i)) dwi (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro x hx
    have hfd : fderiv ℝ (fun y ↦ w y i) x =
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp (fderiv ℝ w x) :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp x
        (hw_diff x hx).hasFDerivAt).fderiv
    rw [hfd]
    dsimp only [dwi]
    rw [hdw_eq hx]
  obtain ⟨vi, hvi_val, hvi_grad⟩ :=
    exists_w1p0_of_contDiffOn_one hOmega_bdd hwi_cd hwi_cont hwi_zero hdwi_cont hdwi_eq
  have hL_vi : L (vi : TauCeti.W1p volume Omega 2) = 0 := by
    have hsub := TauCeti.w1p0Submodule_subset_of_isClosed
      (mu := volume) (Omega := Omega) (p := 2)
      (isClosed_singleton.preimage hL_cont) hL_test
    exact hsub vi.2
  have hvi_px :
      (TauCeti.PDE.w1pPartialDerivL 0 (vi : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] partialXReal (fun y ↦ w y i) := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae 0 (vi : TauCeti.W1p volume Omega 2),
      hvi_grad] with x hx1 hx2
    rw [hx1, hx2, ← toDual_apply_apply, toDual_gradient, partialXReal]
    rfl
  have hvi_py :
      (TauCeti.PDE.w1pPartialDerivL 1 (vi : TauCeti.W1p volume Omega 2) :
        EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[μ] partialYReal (fun y ↦ w y i) := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae 1 (vi : TauCeti.W1p volume Omega 2),
      hvi_grad] with x hx1 hx2
    rw [hx1, hx2, ← toDual_apply_apply, toDual_gradient, partialYReal]
    rfl
  have hL_vi' : ∫ x,
      (partialXReal (fun y ↦ w y i) x * ψ1 x +
        partialYReal (fun y ↦ w y i) x * ψ2 x - 2 * w x i * ρ x) ∂μ = 0 :=
    integral_sub_three_ae_zero hvi_px hvi_py hvi_val ((hL_apply vi).symm.trans hL_vi)
  have hint1 : Integrable (fun x ↦ partialXReal (fun y ↦ w y i) x * ψ1 x +
      partialYReal (fun y ↦ w y i) x * ψ2 x) μ := by
    have h0 : MemLp (partialXReal (fun y ↦ w y i)) 2 μ :=
      (Lp.memLp (TauCeti.PDE.w1pPartialDerivL 0 (vi : TauCeti.W1p volume Omega 2))).ae_eq hvi_px
    have h1 : MemLp (partialYReal (fun y ↦ w y i)) 2 μ :=
      (Lp.memLp (TauCeti.PDE.w1pPartialDerivL 1 (vi : TauCeti.W1p volume Omega 2))).ae_eq hvi_py
    exact (h0.integrable_mul hψ1_mem).add (h1.integrable_mul hψ2_mem)
  have hint2 : Integrable (fun x ↦ w x i * ρ x) μ := by
    have hv : MemLp (fun x ↦ w x i) 2 μ :=
      (Lp.memLp (TauCeti.W1p.value (vi : TauCeti.W1p volume Omega 2))).ae_eq hvi_val
    exact hv.integrable_mul hρ_mem
  have hsub_eq :
      (fun x ↦ partialXReal (fun y ↦ w y i) x * ψ1 x +
        partialYReal (fun y ↦ w y i) x * ψ2 x - 2 * w x i * ρ x) =
      fun x ↦ (partialXReal (fun y ↦ w y i) x * ψ1 x +
        partialYReal (fun y ↦ w y i) x * ψ2 x) - 2 * (w x i * ρ x) := by
    ext x; ring
  rw [hsub_eq,
    MeasureTheory.integral_sub
      (f := fun x ↦ partialXReal (fun y ↦ w y i) x * ψ1 x +
        partialYReal (fun y ↦ w y i) x * ψ2 x)
      (g := fun x ↦ 2 * (w x i * ρ x))
      hint1 (hint2.const_mul 2),
    MeasureTheory.integral_const_mul] at hL_vi'
  linarith

/-- Triple-product integration by parts on `Ω ⊆ ℝ²`: for `u ∈ C²(Ω; ℝ³) ∩ C(Ω̄; ℝ³)` with
`Du ∈ C(Ω̄)` and `w ∈ C¹(Ω; ℝ³) ∩ C(Ω̄; ℝ³)` vanishing on `∂Ω` with `Dw ∈ C(Ω̄)`,
`∫_Ω (⟪u, w_x ∧ u_y⟫ + ⟪u, u_x ∧ w_y⟫) = 2 ∫_Ω ⟪w, u_x ∧ u_y⟫`. -/
theorem integral_tripleVolume_ibp
    {Omega : Opens (EuclideanSpace ℝ (Fin 2))}
    (hOmega_bdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    {u w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {du dw : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3))}
    (hu_cd : ContDiffOn ℝ 2 u (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hu_cont : ContinuousOn u (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdu_cont : ContinuousOn du (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdu_eq : EqOn (fderiv ℝ u) du (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cd : ContDiffOn ℝ 1 w (Omega : Set (EuclideanSpace ℝ (Fin 2))))
    (hw_cont : ContinuousOn w (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hw_zero : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin 2))), w x = 0)
    (hdw_cont : ContinuousOn dw (closure (Omega : Set (EuclideanSpace ℝ (Fin 2)))))
    (hdw_eq : EqOn (fderiv ℝ w) dw (Omega : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      (⟪u x, vec3Cross (partialX w x) (partialY u x)⟫_ℝ +
        ⟪u x, vec3Cross (partialX u x) (partialY w x)⟫_ℝ) =
      2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        ⟪w x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ := by
  let μ := volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 2)))
  have hO := Omega.isOpen
  have hOm := hO.measurableSet
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hOmega_bdd.measure_lt_top.ne
  obtain ⟨Su, hSu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hu_cont
  obtain ⟨Sdu, hSdu⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdu_cont
  obtain ⟨Sw, hSw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hw_cont
  obtain ⟨Sdw, hSdw⟩ := hOmega_bdd.isCompact_closure.exists_bound_of_continuousOn hdw_cont
  let Mu : ℝ := max Su 0
  let Mdu : ℝ := max Sdu 0
  let Mw : ℝ := max Sw 0
  let Mdw : ℝ := max Sdw 0
  have hMu : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖u x‖ ≤ Mu := fun x hx ↦
    (hSu x (subset_closure hx)).trans (le_max_left _ _)
  have hMduX : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖partialX u x‖ ≤ Mdu := fun x hx ↦ by
    calc ‖partialX u x‖ = ‖du x basisX2‖ := by simp [partialX_def, basisX2, hdu_eq hx]
      _ ≤ ‖du x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdu := mul_one _
  have hMduY : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖partialY u x‖ ≤ Mdu := fun x hx ↦ by
    calc ‖partialY u x‖ = ‖du x basisY2‖ := by simp [partialY_def, basisY2, hdu_eq hx]
      _ ≤ ‖du x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdu * 1 := mul_le_mul ((hSdu x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdu := mul_one _
  have hMw : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖w x‖ ≤ Mw := fun x hx ↦
    (hSw x (subset_closure hx)).trans (le_max_left _ _)
  have hMdwX : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖partialX w x‖ ≤ Mdw := fun x hx ↦ by
    calc ‖partialX w x‖ = ‖dw x basisX2‖ := by simp [partialX_def, basisX2, hdw_eq hx]
      _ ≤ ‖dw x‖ * ‖basisX2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdw * 1 := mul_le_mul ((hSdw x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisX2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdw := mul_one _
  have hMdwY : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), ‖partialY w x‖ ≤ Mdw := fun x hx ↦ by
    calc ‖partialY w x‖ = ‖dw x basisY2‖ := by simp [partialY_def, basisY2, hdw_eq hx]
      _ ≤ ‖dw x‖ * ‖basisY2‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Mdw * 1 := mul_le_mul ((hSdw x (subset_closure hx)).trans (le_max_left _ _))
          norm_basisY2.le (norm_nonneg _) (le_max_right _ _)
      _ = Mdw := mul_one _
  have hpx_cd : ContDiffOn ℝ 1 (partialX u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [partialX_def]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).contDiff.comp_contDiffOn
      (hu_cd.fderiv_of_isOpen hO le_rfl)
  have hpy_cd : ContDiffOn ℝ 1 (partialY u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [partialY_def]
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).contDiff.comp_contDiffOn
      (hu_cd.fderiv_of_isOpen hO le_rfl)
  have hw_diff : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), DifferentiableAt ℝ w x :=
    fun x hx ↦ (hw_cd.differentiableOn one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
  have hcoord (i : Fin 3) :
      ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        (partialXReal (fun y ↦ w y i) x * ⟪EuclideanSpace.single i 1,
            vec3Cross (partialY u x) (u x)⟫_ℝ +
          partialYReal (fun y ↦ w y i) x * ⟪EuclideanSpace.single i 1,
            vec3Cross (u x) (partialX u x)⟫_ℝ) =
        2 * ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 2))),
          w x i * ⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ := by
    let ei : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
    let ψ1 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪ei, vec3Cross (partialY u x) (u x)⟫_ℝ
    let ψ2 : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪ei, vec3Cross (u x) (partialX u x)⟫_ℝ
    let ρ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪ei, vec3Cross (partialX u x) (partialY u x)⟫_ℝ
    have hei : ‖ei‖ = 1 := by simp [ei, PiLp.norm_single]
    have hψ1_mem : MemLp ψ1 2 μ := by
      have hm : AEStronglyMeasurable ψ1 μ :=
        (continuousOn_inner_vec3Cross hpy_cd.continuousOn hu_cd.continuousOn ei
          |>.aestronglyMeasurable hOm)
      refine MemLp.of_bound hm (Mdu * Mu) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      calc |ψ1 x| ≤ ‖ei‖ * ‖vec3Cross (partialY u x) (u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖partialY u x‖ * ‖u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mdu * Mu := by
            rw [one_mul]
            exact mul_le_mul (hMduY x hx) (hMu x hx) (norm_nonneg _) (le_max_right _ _)
    have hψ2_mem : MemLp ψ2 2 μ := by
      have hm : AEStronglyMeasurable ψ2 μ :=
        (continuousOn_inner_vec3Cross hu_cd.continuousOn hpx_cd.continuousOn ei
          |>.aestronglyMeasurable hOm)
      refine MemLp.of_bound hm (Mu * Mdu) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      calc |ψ2 x| ≤ ‖ei‖ * ‖vec3Cross (u x) (partialX u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖u x‖ * ‖partialX u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mu * Mdu := by
            rw [one_mul]
            exact mul_le_mul (hMu x hx) (hMduX x hx) (norm_nonneg _) (le_max_right _ _)
    have hρ_mem : MemLp ρ 2 μ := by
      have hm : AEStronglyMeasurable ρ μ :=
        (continuousOn_inner_vec3Cross hpx_cd.continuousOn hpy_cd.continuousOn ei
          |>.aestronglyMeasurable hOm)
      refine MemLp.of_bound hm (Mdu * Mdu) ?_
      filter_upwards [ae_restrict_mem hOm] with x hx
      rw [Real.norm_eq_abs]
      calc |ρ x| ≤ ‖ei‖ * ‖vec3Cross (partialX u x) (partialY u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖partialX u x‖ * ‖partialY u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mdu * Mdu := by
            rw [one_mul]; exact mul_le_mul (hMduX x hx) (hMduY x hx) (norm_nonneg _)
              (le_max_right _ _)
    let dψ1 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      fun x ↦ (innerSL ℝ ei).comp
        (vec3CrossBilinL.precompR (EuclideanSpace ℝ (Fin 2)) (partialY u x) (fderiv ℝ u x) +
          vec3CrossBilinL.precompL (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ (partialY u) x) (u x))
    let dψ2 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      fun x ↦ (innerSL ℝ ei).comp
        (vec3CrossBilinL.precompR (EuclideanSpace ℝ (Fin 2)) (u x) (fderiv ℝ (partialX u) x) +
          vec3CrossBilinL.precompL (EuclideanSpace ℝ (Fin 2)) (fderiv ℝ u x) (partialX u x))
    have hd1_on : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt ψ1 (dψ1 x) x :=
      fun x hx ↦ hasFDerivAt_inner_vec3Cross_of_contDiffOn hpy_cd (hu_cd.of_le one_le_two) ei hx
    have hd2_on : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))), HasFDerivAt ψ2 (dψ2 x) x :=
      fun x hx ↦ hasFDerivAt_inner_vec3Cross_of_contDiffOn (hu_cd.of_le one_le_two) hpx_cd ei hx
    have hc1 : ContinuousOn dψ1 (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
      have h1 : ContinuousOn (fun x ↦ vec3CrossBilinL (partialY u x))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        vec3CrossBilinL.continuous.comp_continuousOn hpy_cd.continuousOn
      have h2 : ContinuousOn (fun x ↦ vec3CrossBilinL.flip (u x))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        vec3CrossBilinL.flip.continuous.comp_continuousOn hu_cd.continuousOn
      have h3 : ContinuousOn (fderiv ℝ (partialY u))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        hpy_cd.continuousOn_fderiv_of_isOpen hO le_rfl
      have h4 : ContinuousOn (fderiv ℝ u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        (hu_cd.of_le one_le_two).continuousOn_fderiv_of_isOpen hO le_rfl
      have hcomp1 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).continuous₂).comp_continuousOn
          (h1.prodMk h4)
      have hcomp2 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).continuous₂).comp_continuousOn
          (h2.prodMk h3)
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) ℝ (innerSL ℝ ei)).continuous.comp_continuousOn
          (hcomp1.add hcomp2)
    have hc2 : ContinuousOn dψ2 (Omega : Set (EuclideanSpace ℝ (Fin 2))) := by
      have h1 : ContinuousOn (fun x ↦ vec3CrossBilinL (u x))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        vec3CrossBilinL.continuous.comp_continuousOn hu_cd.continuousOn
      have h2 : ContinuousOn (fun x ↦ vec3CrossBilinL.flip (partialX u x))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        vec3CrossBilinL.flip.continuous.comp_continuousOn hpx_cd.continuousOn
      have h3 : ContinuousOn (fderiv ℝ u) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        (hu_cd.of_le one_le_two).continuousOn_fderiv_of_isOpen hO le_rfl
      have h4 : ContinuousOn (fderiv ℝ (partialX u))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        hpx_cd.continuousOn_fderiv_of_isOpen hO le_rfl
      have hcomp1 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).continuous₂).comp_continuousOn
          (h1.prodMk h4)
      have hcomp2 := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))).continuous₂).comp_continuousOn
          (h2.prodMk h3)
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2))
        (EuclideanSpace ℝ (Fin 3)) ℝ (innerSL ℝ ei)).continuous.comp_continuousOn
          (hcomp1.add hcomp2)
    have hdiv_pt : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
        dψ1 x basisX2 + dψ2 x basisY2 = -2 * ρ x := by
      intro x hx
      have hx_cd : ContDiffAt ℝ 2 u x := (hu_cd x hx).contDiffAt (hO.mem_nhds hx)
      have hsymm : fderiv ℝ (fderiv ℝ u) x basisX2 basisY2 =
          fderiv ℝ (fderiv ℝ u) x basisY2 basisX2 :=
        (hx_cd.isSymmSndFDerivAt
          (by simp [minSmoothness_of_isRCLikeNormedField])).eq basisX2 basisY2
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ u) x :=
        ((hu_cd.fderiv_of_isOpen hO (by norm_num)).differentiableOn
          one_ne_zero x hx).differentiableAt (hO.mem_nhds hx)
      have hfd_py : fderiv ℝ (partialY u) x basisX2 =
          fderiv ℝ (fderiv ℝ u) x basisX2 basisY2 := by
        have h1 : fderiv ℝ (partialY u) x =
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).comp
              (fderiv ℝ (fderiv ℝ u) x) := by
          rw [partialY_def]
          exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisY2).hasFDerivAt.comp x
            hfd_diff.hasFDerivAt).fderiv
        rw [h1]
        rfl
      have hfd_px : fderiv ℝ (partialX u) x basisY2 =
          fderiv ℝ (fderiv ℝ u) x basisY2 basisX2 := by
        have h1 : fderiv ℝ (partialX u) x =
            (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).comp
              (fderiv ℝ (fderiv ℝ u) x) := by
          rw [partialX_def]
          exact ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) basisX2).hasFDerivAt.comp x
            hfd_diff.hasFDerivAt).fderiv
        rw [h1]
        rfl
      have hanti1 : vec3Cross (fderiv ℝ (partialY u) x basisX2) (u x) +
          vec3Cross (u x) (fderiv ℝ (partialX u) x basisY2) = 0 := by
        rw [hfd_py, hfd_px, hsymm,
          ← vec3Cross_anticomm (((fderiv ℝ (fderiv ℝ u) x) basisY2) basisX2) (u x),
          add_neg_cancel]
      have hanti2 : vec3Cross (partialY u x) (partialX u x) =
          -vec3Cross (partialX u x) (partialY u x) :=
        (vec3Cross_anticomm (partialX u x) (partialY u x)).symm
      dsimp only [dψ1, dψ2, ρ]
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        add_apply, ContinuousLinearMap.precompR_apply,
        ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply,
        vec3CrossBilinL_apply, basisX2, basisY2]
      rw [← inner_add_right]
      have hpx_eq : fderiv ℝ u x (EuclideanSpace.single 0 1) = partialX u x := by
        rw [partialX_def]
      have hpy_eq : fderiv ℝ u x (EuclideanSpace.single 1 1) = partialY u x := by
        rw [partialY_def]
      have hanti1' :
          vec3Cross (fderiv ℝ (partialY u) x (EuclideanSpace.single 0 1)) (u x) +
            vec3Cross (u x) (fderiv ℝ (partialX u) x (EuclideanSpace.single 1 1)) = 0 := hanti1
      have hvec :
          (vec3Cross (partialY u x) (partialX u x) +
            vec3Cross (fderiv ℝ (partialY u) x (EuclideanSpace.single 0 1)) (u x)) +
          (vec3Cross (u x) (fderiv ℝ (partialX u) x (EuclideanSpace.single 1 1)) +
            vec3Cross (partialY u x) (partialX u x)) =
          (-2 : ℝ) • vec3Cross (partialX u x) (partialY u x) := by
        calc (vec3Cross (partialY u x) (partialX u x) +
                vec3Cross (fderiv ℝ (partialY u) x (EuclideanSpace.single 0 1)) (u x)) +
              (vec3Cross (u x) (fderiv ℝ (partialX u) x (EuclideanSpace.single 1 1)) +
                vec3Cross (partialY u x) (partialX u x))
            = (vec3Cross (fderiv ℝ (partialY u) x (EuclideanSpace.single 0 1)) (u x) +
                vec3Cross (u x) (fderiv ℝ (partialX u) x (EuclideanSpace.single 1 1))) +
              (vec3Cross (partialY u x) (partialX u x) +
                vec3Cross (partialY u x) (partialX u x)) := by abel
          _ = 0 + (-vec3Cross (partialX u x) (partialY u x) +
                -vec3Cross (partialX u x) (partialY u x)) := by rw [hanti1', hanti2]
          _ = (-2 : ℝ) • vec3Cross (partialX u x) (partialY u x) := by module
      rw [hpx_eq, hpy_eq, hvec, inner_smul_right]
    exact integral_tripleVolume_ibp_coord hOmega_bdd hw_cd hw_cont hw_zero hdw_cont hdw_eq
      hψ1_mem hψ2_mem hρ_mem hd1_on hd2_on hc1 hc2 hdiv_pt i
  have hpt_sum : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪u x, vec3Cross (partialX w x) (partialY u x)⟫_ℝ +
        ⟪u x, vec3Cross (partialX u x) (partialY w x)⟫_ℝ =
      ∑ i : Fin 3,
        (partialXReal (fun y ↦ w y i) x *
            ⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ +
          partialYReal (fun y ↦ w y i) x *
            ⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ) := by
    intro x hx
    have h1 : ⟪u x, vec3Cross (partialX w x) (partialY u x)⟫_ℝ =
        ⟪partialX w x, vec3Cross (partialY u x) (u x)⟫_ℝ :=
      inner_vec3Cross_comm (u x) (partialX w x) (partialY u x)
    have h2 : ⟪u x, vec3Cross (partialX u x) (partialY w x)⟫_ℝ =
        ⟪partialY w x, vec3Cross (u x) (partialX u x)⟫_ℝ := by
      rw [inner_vec3Cross_comm (partialY w x) (u x) (partialX u x)]
    have hpx_w (i : Fin 3) : partialXReal (fun y ↦ w y i) x = partialX w x i := by
      dsimp only [partialXReal, basisX2]
      rw [partialX_apply (hw_diff x hx) i]
    have hpy_w (i : Fin 3) : partialYReal (fun y ↦ w y i) x = partialY w x i := by
      dsimp only [partialYReal, basisY2]
      rw [partialY_apply (hw_diff x hx) i]
    rw [h1, h2]
    simp_rw [hpx_w, hpy_w, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    simp
    ring
  have hpt_rhs : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ (Fin 2))),
      ⟪w x, vec3Cross (partialX u x) (partialY u x)⟫_ℝ =
      ∑ i : Fin 3,
        w x i * ⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ := by
    intro x _
    simp_rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp
    ring
  have hint_lhs (i : Fin 3) :
      Integrable (fun x ↦
        partialXReal (fun y ↦ w y i) x *
          ⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ +
        partialYReal (fun y ↦ w y i) x *
          ⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ) μ := by
    have hm : AEStronglyMeasurable (fun x ↦
        partialXReal (fun y ↦ w y i) x *
          ⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ +
        partialYReal (fun y ↦ w y i) x *
          ⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ) μ := by
      have hwi_cd : ContDiffOn ℝ 1 (fun y ↦ w y i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn hw_cd
      have hfd := hwi_cd.continuousOn_fderiv_of_isOpen hO le_rfl
      have hpxc : ContinuousOn (partialXReal (fun y ↦ w y i))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((ContinuousLinearMap.apply ℝ ℝ basisX2).continuous.comp_continuousOn hfd)
      have hpyc : ContinuousOn (partialYReal (fun y ↦ w y i))
          (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        ((ContinuousLinearMap.apply ℝ ℝ basisY2).continuous.comp_continuousOn hfd)
      have hc1 := continuousOn_inner_vec3Cross hpy_cd.continuousOn hu_cd.continuousOn
        (EuclideanSpace.single i 1)
      have hc2 := continuousOn_inner_vec3Cross hu_cd.continuousOn hpx_cd.continuousOn
        (EuclideanSpace.single i 1)
      exact ((hpxc.mul hc1).add (hpyc.mul hc2)).aestronglyMeasurable hOm
    refine Integrable.of_bound hm (Mdw * (Mdu * Mu) + Mdw * (Mu * Mdu)) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs]
    have hei : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have hpx_le : |partialXReal (fun y ↦ w y i) x| ≤ Mdw := by
      dsimp only [partialXReal, basisX2]
      rw [← partialX_apply (hw_diff x hx) i]
      exact (PiLp.norm_apply_le (partialX w x) i).trans (hMdwX x hx)
    have hpy_le : |partialYReal (fun y ↦ w y i) x| ≤ Mdw := by
      dsimp only [partialYReal, basisY2]
      rw [← partialY_apply (hw_diff x hx) i]
      exact (PiLp.norm_apply_le (partialY w x) i).trans (hMdwY x hx)
    have h1_le : |⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ| ≤ Mdu * Mu := by
      calc |⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ|
          ≤ ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ *
              ‖vec3Cross (partialY u x) (u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖partialY u x‖ * ‖u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mdu * Mu := by
            rw [one_mul]
            exact mul_le_mul (hMduY x hx) (hMu x hx) (norm_nonneg _) (le_max_right _ _)
    have h2_le : |⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ| ≤ Mu * Mdu := by
      calc |⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ|
          ≤ ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ *
              ‖vec3Cross (u x) (partialX u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖u x‖ * ‖partialX u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mu * Mdu := by
            rw [one_mul]
            exact mul_le_mul (hMu x hx) (hMduX x hx) (norm_nonneg _) (le_max_right _ _)
    calc |partialXReal (fun y ↦ w y i) x *
            ⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ +
          partialYReal (fun y ↦ w y i) x *
            ⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ|
        ≤ |partialXReal (fun y ↦ w y i) x| *
            |⟪EuclideanSpace.single i 1, vec3Cross (partialY u x) (u x)⟫_ℝ| +
          |partialYReal (fun y ↦ w y i) x| *
            |⟪EuclideanSpace.single i 1, vec3Cross (u x) (partialX u x)⟫_ℝ| :=
          (abs_add_le _ _).trans_eq (by simp only [abs_mul])
      _ ≤ Mdw * (Mdu * Mu) + Mdw * (Mu * Mdu) :=
          add_le_add (mul_le_mul hpx_le h1_le (abs_nonneg _) (le_max_right _ _))
            (mul_le_mul hpy_le h2_le (abs_nonneg _) (le_max_right _ _))
  have hint_rhs (i : Fin 3) :
      Integrable (fun x ↦
        w x i * ⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ) μ := by
    have hm : AEStronglyMeasurable (fun x ↦
        w x i * ⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ) μ := by
      have hwc : ContinuousOn (fun x ↦ w x i) (Omega : Set (EuclideanSpace ℝ (Fin 2))) :=
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i).comp_continuousOn hw_cd.continuousOn
      have hc := continuousOn_inner_vec3Cross hpx_cd.continuousOn hpy_cd.continuousOn
        (EuclideanSpace.single i 1)
      exact (hwc.mul hc).aestronglyMeasurable hOm
    refine Integrable.of_bound hm (Mw * (Mdu * Mdu)) ?_
    filter_upwards [ae_restrict_mem hOm] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    have hei : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp [PiLp.norm_single]
    have hw_le : |w x i| ≤ Mw := (PiLp.norm_apply_le (w x) i).trans (hMw x hx)
    have hcr_le : |⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ| ≤
        Mdu * Mdu := by
      calc |⟪EuclideanSpace.single i 1, vec3Cross (partialX u x) (partialY u x)⟫_ℝ|
          ≤ ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ *
              ‖vec3Cross (partialX u x) (partialY u x)‖ := abs_real_inner_le_norm _ _
        _ ≤ 1 * (‖partialX u x‖ * ‖partialY u x‖) := by
            rw [hei]; exact mul_le_mul_of_nonneg_left (norm_vec3Cross_le _ _) zero_le_one
        _ ≤ Mdu * Mdu := by
            rw [one_mul]; exact mul_le_mul (hMduX x hx) (hMduY x hx) (norm_nonneg _)
              (le_max_right _ _)
    exact mul_le_mul hw_le hcr_le (abs_nonneg _) (le_max_right _ _)
  rw [integral_congr_ae ((ae_restrict_iff' hOm).2 (ae_of_all _ hpt_sum)),
    integral_congr_ae ((ae_restrict_iff' hOm).2 (ae_of_all _ hpt_rhs))]
  simp_rw [Fin.sum_univ_three]
  rw [integral_sum_three (hint_lhs 0) (hint_lhs 1) (hint_lhs 2),
    integral_sum_three (hint_rhs 0) (hint_rhs 1) (hint_rhs 2),
    hcoord 0, hcoord 1, hcoord 2]
  ring

end Papers.arxiv_2104_01513
