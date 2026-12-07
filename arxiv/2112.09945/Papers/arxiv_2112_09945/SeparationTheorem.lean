module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Štěpán Hudeček and Svatopluk Krýsl,
   "Separation and symmetry on two dimensional manifolds", arXiv:2112.09945 (v2),
   https://arxiv.org/abs/2112.09945. Original paper copyright (c) 2021 Štěpán Hudeček and
   Svatopluk Krýsl, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2112_09945.ChartSeparation

import Papers.arxiv_2112_09945.LinearODE
import TauCeti.Geometry.Manifold.Flow.Straightening

/-!
# Separation Theorem on Two-Dimensional Manifolds (Theorem 3)

Formalizes Theorem 3 and Remark 2 of Štěpán Hudeček and Svatopluk Krýsl,
*"Separation and symmetry on two dimensional manifolds"*, `arXiv:2112.09945v2`.

## Main declarations

* `theorem3_separation_of_vectorField`: vector-field formulation of Theorem 3 on a smooth
  2-dimensional Hausdorff manifold `M` for a non-vanishing smooth real vector field `X` whose
  associated differential operator `vectorFieldDiffOp X` is a simple symmetry of `D` not generating
  `D`.
* `theorem3_separation`: operator formulation of Theorem 3 (`main.tex`, lines 350–401) for any
  non-zero real-preserving first-order homogeneous simple symmetry operator `L` of `D` which does
  not generate `D`.
* `theorem3_remark2_nonconstant_factors`: Remark 2 to Theorem 3 (`main.tex`, lines 410–414),
  showing that whenever a non-vanishing coefficient `f^{(i₀, j₀)}(m₁) ≠ 0` occurs at `j₀ ≥ 2` in
  straightened coordinates `(x¹, x²)`, choosing a maximal non-vanishing `∂_{x²}`-order produces a
  nonempty open subchart `ψ` on which both separated factors `g(x²)` and `h(x¹)` are non-constant.

## Source correspondence

* Source paper: Štěpán Hudeček and Svatopluk Krýsl, *Separation and symmetry on two dimensional
  manifolds*, `arXiv:2112.09945v2`.
* Section 2, Theorem 3 (`main.tex`, lines 350–401): `theorem3_separation_of_vectorField`,
  `theorem3_separation`.
* Section 2, Remark 2 to Theorem 3 (`main.tex`, lines 410–414):
  `theorem3_remark2_nonconstant_factors`.

## Formalization notes

* Section 2 (`main.tex`, lines 86–97, 136, 357–362): `DO(M)` is defined over `ℂ` (`C^∞(M, ℂ)`),
  so a first-order homogeneous operator `L ∈ DO(M)` is a `ℂ`-derivation rather than necessarily a
  real vector field; `theorem3_separation` includes `IsRealPreserving L`, alongside the paper's
  non-zero condition `L ≠ 0` (`main.tex`, line 357) and standard Hausdorff manifold assumption
  `T2Space M` (see `README.md#formalization-notes`).
-/

public section

open scoped Manifold ContDiff Topology

namespace Papers.arxiv_2112_09945

section TheoremThree

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]

private noncomputable def chartTargetOpens2
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2))) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2)) :=
  ⟨e.target, e.open_target⟩

private noncomputable def chartPullbackSymm2
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (f : SmoothCFun 2 (chartOpens e)) : SmoothCFun 2 (chartTargetOpens2 e) :=
  (⟨fun z ↦ f ⟨e.symm z.1, e.map_target z.2⟩, by
    have hcomp := f.contMDiff.comp (e.toDiffeomorphSourceTarget he).symm.contMDiff
    refine hcomp.congr fun z ↦ ?_
    congr 1
    exact Subtype.ext (e.toDiffeomorphSourceTarget_symm_apply_coe he z).symm⟩ :
    SmoothCFun 2 (chartTargetOpens2 e))

@[simp]
private theorem chartPullbackSymm2_apply
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (f : SmoothCFun 2 (chartOpens e)) (z : chartTargetOpens2 e) :
    chartPullbackSymm2 e he f z = f ⟨e.symm z.1, e.map_target z.2⟩ := rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] in
private theorem extend_contDiffOn_target2
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (g : SmoothCFun 2 (chartTargetOpens2 e)) :
    ContDiffOn ℝ ∞ (Function.extend Subtype.val g 0) e.target := by
  rw [← contMDiffOn_iff_contDiffOn]
  intro w hw
  refine ((contMDiffAt_subtype_iff (x := (⟨w, hw⟩ : chartTargetOpens2 e))).mp ?_).contMDiffWithinAt
  rw [show (fun z : chartTargetOpens2 e ↦ Function.extend Subtype.val g 0 z) = g from
    Function.extend_comp Subtype.val_injective _ _]
  exact g.contMDiff _

private theorem extend_contMDiffOn_chart2
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (f : SmoothCFun 2 (chartOpens e)) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ (Function.extend Subtype.val f 0) (chartOpens e) := by
  intro x hx
  refine ((contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : chartOpens e))).mp ?_).contMDiffWithinAt
  rw [show (fun y : chartOpens e ↦ Function.extend Subtype.val f 0 y) = f from
    Function.extend_comp Subtype.val_injective _ _]
  exact f.contMDiff _

/-- Rectify any nonzero vector `u ∈ ℝ²` to `EuclideanSpace.single 0 1` by a continuous linear
equivalence of `EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def rectifyVec2 (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) := by
  classical
  refine if hu0 : u 0 ≠ 0 then
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![(u 0)⁻¹ * z 0, z 1 - (u 1 / u 0) * z 0]
        invFun := fun w ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm
          ![u 0 * w 0, w 1 + u 1 * w 0]
        map_add' := fun z₁ z₂ ↦ by
          ext i
          fin_cases i <;> simp [mul_add, sub_add_sub_comm]
        map_smul' := fun r z ↦ by
          ext i
          fin_cases i <;> simp <;> ring
        left_inv := fun z ↦ by
          ext i
          fin_cases i
          · simp [mul_inv_cancel_left₀ hu0]
          · simp [div_eq_mul_inv]
            ring
        right_inv := fun w ↦ by
          ext i
          fin_cases i
          · simp [inv_mul_cancel_left₀ hu0]
          · simp
            field_simp [hu0]
            ring }
  else
    have hu1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i
      · exact not_ne_iff.mp hu0
      · exact h1
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![(u 1)⁻¹ * z 1, z 0]
        invFun := fun w ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![w 1, u 1 * w 0]
        map_add' := fun z₁ z₂ ↦ by
          ext i
          fin_cases i <;> simp [mul_add]
        map_smul' := fun r z ↦ by
          ext i
          fin_cases i
          · simp
            ring
          · simp
        left_inv := fun z ↦ by
          ext i
          fin_cases i
          · simp
          · simp [mul_inv_cancel_left₀ hu1]
        right_inv := fun w ↦ by
          ext i
          fin_cases i
          · simp [inv_mul_cancel_left₀ hu1]
          · simp }

private theorem rectifyVec2_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) :
    rectifyVec2 u hu u = EuclideanSpace.single 0 1 := by
  classical
  simp only [rectifyVec2]
  split_ifs with hu0
  · ext i
    fin_cases i
    · simp [inv_mul_cancel₀ hu0]
    · simp [div_mul_cancel₀ _ hu0]
  · have hu1 : u 1 ≠ 0 := by
      intro h1
      apply hu
      ext i
      fin_cases i
      · exact not_ne_iff.mp hu0
      · exact h1
    ext i
    fin_cases i
    · simp [inv_mul_cancel₀ hu1]
    · simp [not_ne_iff.mp hu0]

/-- Post-composing a chart `e₀` in the maximal atlas with a continuous linear equivalence `A`
yields a chart in the maximal atlas. -/
private theorem trans_cle_mem_maximalAtlas [IsManifold (𝓡 2) ∞ M]
    (e₀ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (A : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) :
    e₀.trans A.toHomeomorph.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    (e₀.trans A.toHomeomorph.toOpenPartialHomeomorph) ?_ ?_
  · have he₀_on := contMDiffOn_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞) he₀
    have hcomp : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun x ↦ A (e₀ x)) e₀.source :=
      A.toContinuousLinearMap.contMDiff.comp_contMDiffOn he₀_on
    exact hcomp.mono Set.inter_subset_left
  · have he₀_symm := contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞) he₀
    have hA_symm : ContMDiffOn (𝓡 2) (𝓡 2) ∞ (fun z ↦ A.symm z)
        ((e₀.trans A.toHomeomorph.toOpenPartialHomeomorph).target) :=
      A.symm.toContinuousLinearMap.contMDiff.contMDiffOn
    have hmaps : Set.MapsTo (fun z ↦ A.symm z)
        (e₀.trans A.toHomeomorph.toOpenPartialHomeomorph).target e₀.target := by
      intro z hz
      simp only [OpenPartialHomeomorph.trans_target, Homeomorph.toOpenPartialHomeomorph_target,
        Homeomorph.toOpenPartialHomeomorph_symm_apply,
        Set.mem_inter_iff, Set.mem_preimage] at hz
      exact hz.2
    exact he₀_symm.comp hA_symm hmaps

/-- Restriction of a differential operator `D` on `M` to `chartOpens (e.restrOpen V hV)` coincides
with restricting `restrictDiffOp (chartOpens e) D` via `restrictChartFun`. -/
private theorem restrictDiffOp_restrOpen_apply [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (D : DiffOp 2 M)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    {V : Set M} (hV : IsOpen V)
    (F : SmoothCFun 2 (chartOpens e))
    (x : chartOpens (e.restrOpen V hV)) :
    (restrictDiffOp (chartOpens (e.restrOpen V hV)) D).1 (restrictChartFun e hV F) x =
      (restrictDiffOp (chartOpens e) D).1 F
        ⟨x.1, ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1⟩ := by
  have hx_e : x.1 ∈ e.source := ((e.restrOpen_source V hV ▸ x.2 : x.1 ∈ e.source ∩ V)).1
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      ((e.restrOpen V hV).open_source.mem_nhds x.2)
  have hF_M_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val F 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hy_e : y ∈ (chartOpens e : Set M) := by
      apply hβ.trans (fun w hw ↦ ((e.restrOpen_source V hV ▸ hw : w ∈ e.source ∩ V)).1)
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc := extend_contMDiffOn_chart2 e F
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt ((chartOpens e).isOpen.mem_nhds hy_e))
  let F_M : SmoothCFun 2 M :=
    ⟨fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val F 0 y, hF_M_cont⟩
  obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one ((e.restrOpen V hV).open_source.mem_nhds x.2))
  have h1 : (restrictFun (chartOpens e) F_M : chartOpens e → ℂ) =ᶠ[𝓝 ⟨x.1, hx_e⟩] F := by
    have hnhds : {y : chartOpens e | y.1 ∈ W} ∈ 𝓝 ⟨x.1, hx_e⟩ :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val F 0 y.1 = F y
    rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply F 0 y]
  have h2 : (restrictFun (chartOpens (e.restrOpen V hV)) F_M :
      chartOpens (e.restrOpen V hV) → ℂ) =ᶠ[𝓝 x] restrictChartFun e hV F := by
    have hnhds : {y : chartOpens (e.restrOpen V hV) | y.1 ∈ W} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply, restrictChartFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val F 0 y.1 =
      F ⟨y.1, ((e.restrOpen_source V hV ▸ y.2 : y.1 ∈ e.source ∩ V)).1⟩
    rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply F 0
        ⟨y.1, ((e.restrOpen_source V hV ▸ y.2 : y.1 ∈ e.source ∩ V)).1⟩]
  have heq1 := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp (chartOpens e) D)
    (f := restrictFun (chartOpens e) F_M - F) (x := ⟨x.1, hx_e⟩) (by
      filter_upwards [h1] with y hy; simp [hy])
  have heq2 := diffOp_apply_eq_zero_of_eventuallyEq
    (restrictDiffOp (chartOpens (e.restrOpen V hV)) D)
    (f := restrictFun (chartOpens (e.restrOpen V hV)) F_M - restrictChartFun e hV F) (x := x) (by
      filter_upwards [h2] with y hy; simp [hy])
  rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero,
    restrictDiffOp_restrictFun_apply] at heq1 heq2
  rw [← heq2, heq1]

/-- If a smooth real vector field `X` satisfies `mfderiv e x (X x) = EuclideanSpace.single 0 1` on
`e.source`, then `(restrictDiffOp (chartOpens e) (vectorFieldDiffOp X)).1` equals
`(coordPartial e he 0).toLinearMap`. -/
private theorem restrictDiffOp_vectorField_eq_coordPartial [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (X : Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), (TangentSpace (𝓡 2) : M → Type _)⟯)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    (hX : ∀ y ∈ e.source, mfderiv (𝓡 2) (𝓡 2) e y (X y) = EuclideanSpace.single 0 1) :
    (restrictDiffOp (chartOpens e) (vectorFieldDiffOp X)).1 =
      (coordPartial e he 0).toLinearMap := by
  ext f x
  obtain ⟨β, -, hβ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
      (e.open_source.mem_nhds x.2)
  have hβ' : tsupport β ⊆ (chartOpens e : Set M) := hβ
  have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
      (fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val f 0 y) := by
    refine contMDiff_of_tsupport fun y hy ↦ ?_
    have hyU : y ∈ (chartOpens e : Set M) := by
      apply hβ'
      refine closure_mono (fun w hw ↦ ?_) hy
      rw [Function.mem_support] at hw ⊢
      intro h0
      exact hw (by simp [h0])
    have hfc := extend_contMDiffOn_chart2 e f
    exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
      (β.contMDiffAt.of_le (mod_cast le_top))).mul
      (hfc.contMDiffAt ((chartOpens e).isOpen.mem_nhds hyU))
  let F : SmoothCFun 2 M :=
    ⟨fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val f 0 y, hF_cont⟩
  obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
    (Filter.inter_mem β.eventuallyEq_one (e.open_source.mem_nhds x.2))
  have hrest_ev : (restrictFun (chartOpens e) F : chartOpens e → ℂ) =ᶠ[𝓝 x] f := by
    have hnhds : {y : chartOpens e | y.1 ∈ W} ∈ 𝓝 x :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
    filter_upwards [hnhds] with y hy
    rw [restrictFun_apply]
    change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
    rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply f 0 y]
  have hL_eq : (restrictDiffOp (chartOpens e) (vectorFieldDiffOp X)).1 f x =
      (vectorFieldDiffOp X).1 F x.1 := by
    have hsub := diffOp_apply_eq_zero_of_eventuallyEq
      (restrictDiffOp (chartOpens e) (vectorFieldDiffOp X))
      (f := restrictFun (chartOpens e) F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy
        simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
    rw [← hsub, restrictDiffOp_restrictFun_apply]
  rw [hL_eq, Derivation.coeFn_coe, coordPartial_apply]
  let G := Function.extend Subtype.val (chartPullbackSymm2 e he f) 0
  have hFG_ev : ((F : M → ℂ) ∘ e.symm) =ᶠ[𝓝 (e x.1)] G := by
    have hnhds_x : W ∩ e.source ∈ 𝓝 (e.symm (e x.1)) := by
      rw [e.left_inv x.2]
      exact Filter.inter_mem (hWo.mem_nhds hxW) (e.open_source.mem_nhds x.2)
    have hpre : e.symm ⁻¹' (W ∩ e.source) ∈ 𝓝 (e x.1) :=
      (e.continuousOn_symm.continuousAt
        (e.open_target.mem_nhds (e.map_source x.2))).preimage_mem_nhds hnhds_x
    filter_upwards [e.open_target.mem_nhds (e.map_source x.2), hpre] with z hz hzw
    simp only [Function.comp_apply, F, G]
    change (β (e.symm z) : ℂ) * Function.extend Subtype.val f 0 (e.symm z) =
      Function.extend Subtype.val (chartPullbackSymm2 e he f) 0 z
    rw [show β (e.symm z) = 1 from (hW_eq (e.symm z) hzw.1).1, Complex.ofReal_one, one_mul,
      Subtype.val_injective.extend_apply f 0 ⟨e.symm z, hzw.2⟩,
      Subtype.val_injective.extend_apply (chartPullbackSymm2 e he f) 0 ⟨z, hz⟩,
      chartPullbackSymm2_apply]
  have he_diff : MDifferentiableAt (𝓡 2) (𝓡 2) e x.1 :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞) he).contMDiffAt
      (e.open_source.mem_nhds x.2)).mdifferentiableAt (by simp)
  have hG_diff : DifferentiableAt ℝ G (e x.1) :=
    (((extend_contDiffOn_target2 e (chartPullbackSymm2 e he f)).contDiffAt
      (e.open_target.mem_nhds (e.map_source x.2))).differentiableAt (by simp))
  have hcomp_ev : (F : M → ℂ) =ᶠ[𝓝 x.1] G ∘ e := by
    filter_upwards [e.open_source.mem_nhds x.2,
      (e.continuousOn.continuousAt (e.open_source.mem_nhds x.2)).preimage_mem_nhds
        hFG_ev] with y hy hyG
    simpa [Function.comp_apply, e.left_inv hy] using hyG
  have hre_ev : (F.re : M → ℝ) =ᶠ[𝓝 x.1] (Complex.reCLM ∘ G) ∘ e := by
    filter_upwards [hcomp_ev] with y hy
    simp [ContMDiffMap.re_apply, Function.comp_apply, hy]
  have him_ev : (F.im : M → ℝ) =ᶠ[𝓝 x.1] (Complex.imCLM ∘ G) ∘ e := by
    filter_upwards [hcomp_ev] with y hy
    simp [ContMDiffMap.im_apply, Function.comp_apply, hy]
  have hre_G_diff : DifferentiableAt ℝ (Complex.reCLM ∘ G) (e x.1) :=
    Complex.reCLM.differentiableAt.comp (e x.1) hG_diff
  have him_G_diff : DifferentiableAt ℝ (Complex.imCLM ∘ G) (e x.1) :=
    Complex.imCLM.differentiableAt.comp (e x.1) hG_diff
  have hre_val : mvfderiv (𝓡 2) (F.re : M → ℝ) x.1 (X x.1) =
      Complex.reCLM (fderiv ℝ G (e x.1) (EuclideanSpace.single 0 1)) := by
    rw [hre_ev.mvfderiv_eq, mvfderiv_comp_apply x.1 hre_G_diff.mdifferentiableAt he_diff,
      mvfderiv_eq_fderiv]
    change (fderiv ℝ (Complex.reCLM ∘ G) (e x.1)) (mfderiv (𝓡 2) (𝓡 2) e x.1 (X x.1)) =
      Complex.reCLM (fderiv ℝ G (e x.1) (EuclideanSpace.single 0 1))
    rw [hX x.1 x.2, fderiv_comp (e x.1) Complex.reCLM.differentiableAt hG_diff,
      Complex.reCLM.fderiv, ContinuousLinearMap.comp_apply, Complex.reCLM_apply]
  have him_val : mvfderiv (𝓡 2) (F.im : M → ℝ) x.1 (X x.1) =
      Complex.imCLM (fderiv ℝ G (e x.1) (EuclideanSpace.single 0 1)) := by
    rw [him_ev.mvfderiv_eq, mvfderiv_comp_apply x.1 him_G_diff.mdifferentiableAt he_diff,
      mvfderiv_eq_fderiv]
    change (fderiv ℝ (Complex.imCLM ∘ G) (e x.1)) (mfderiv (𝓡 2) (𝓡 2) e x.1 (X x.1)) =
      Complex.imCLM (fderiv ℝ G (e x.1) (EuclideanSpace.single 0 1))
    rw [hX x.1 x.2, fderiv_comp (e x.1) Complex.imCLM.differentiableAt hG_diff,
      Complex.imCLM.fderiv, ContinuousLinearMap.comp_apply, Complex.imCLM_apply]
  rw [vectorFieldDiffOp_apply, Derivation.complexify_apply]
  simp only [ContMDiffMap.coe_add, ContMDiffMap.complex_smul_apply, ContMDiffMap.ofReal_apply,
    Pi.add_apply, ContMDiffSection.vectorFieldDerivation_apply_apply, hre_val, him_val,
    Complex.reCLM_apply, Complex.imCLM_apply]
  rw [mul_comm]
  have hG_def : G = Function.extend Subtype.val
      (fun z : e.target ↦ f ⟨e.symm z.1, e.map_target z.2⟩) 0 := rfl
  rw [← hG_def]
  exact Complex.re_add_im (fderiv ℝ G (e x.1) (EuclideanSpace.single 0 1))

/-- Shared ODE-reduction step on a ball chart `e` whose coefficients are independent of `x¹`:
given `c ![i₀, j₀] m₁ ≠ 0` with `1 ≤ j₀` and `c ![i, k] = 0` for all `k > j₀`, constructs an open
sub-rectangle `V` around `m₁` and separated factors `g(x²)` and `h(x¹) = e^{λ₀ x¹}` annihilated by
`coordDiffOp`, with `g` non-constant whenever `2 ≤ j₀`. -/
private theorem solveStraightenedBallODE [IsManifold (𝓡 2) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (htgt : e.target = Metric.ball z₀ r)
    (d : ℕ) (c : (Fin 2 → ℕ) → SmoothCFun 2 (chartOpens e))
    (hc_indep : ∀ I : Fin 2 → ℕ, ∑ j, I j ≤ d → NotChartDependFirst e 1 (c I))
    {i₀ j₀ : ℕ} {m₁ : chartOpens e} (hj₀ : 1 ≤ j₀) (hij₀ : i₀ + j₀ ≤ d)
    (hm₁_ne : c ![i₀, j₀] m₁ ≠ 0)
    (hc_top : ∀ i k : ℕ, j₀ < k → i + k ≤ d → c ![i, k] = 0) :
    ∃ (V : Set M) (hV : IsOpen V) (g h : SmoothCFun 2 (chartOpens (e.restrOpen V hV))),
      m₁.1 ∈ (e.restrOpen V hV).source ∧
      NotChartDependFirst (e.restrOpen V hV) 1 g ∧
      NotChartDependLast (e.restrOpen V hV) 1 h ∧
      (coordDiffOp (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV) d
        (fun I ↦ restrictChartFun e hV (c I))).1 (g * h) = 0 ∧
      (∃ x y : chartOpens (e.restrOpen V hV), (g * h) x ≠ (g * h) y) ∧
      (∃ x y : chartOpens (e.restrOpen V hV), h x ≠ h y) ∧
      ¬ NotChartDependFirst (e.restrOpen V hV) 1 h ∧
      (2 ≤ j₀ → ∃ x y : chartOpens (e.restrOpen V hV), g x ≠ g y) ∧
      (2 ≤ j₀ → ¬ NotChartDependLast (e.restrOpen V hV) 1 g) := by
  let P : Polynomial ℂ :=
    ∑ i ∈ Finset.range (d + 1 - j₀), Polynomial.monomial i (c ![i, j₀] m₁)
  have hP_ne : P ≠ 0 := by
    intro hP0
    have hcoeff : P.coeff i₀ = 0 := by
      rw [hP0, Polynomial.coeff_zero]
    have hsum_coeff : ∀ s : Finset ℕ,
        (∑ i ∈ s, Polynomial.monomial i (c ![i, j₀] m₁)).coeff i₀ =
          ∑ i ∈ s, (Polynomial.monomial i (c ![i, j₀] m₁)).coeff i₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
    dsimp only [P] at hcoeff
    rw [hsum_coeff, Finset.sum_eq_single i₀] at hcoeff
    · simp only [Polynomial.coeff_monomial, Finsupp.single_eq_same] at hcoeff
      exact hm₁_ne hcoeff
    · intro i _ hi
      simp [Polynomial.coeff_monomial, hi]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  obtain ⟨lam₀, hlam₀_not⟩ := (insert (0 : ℂ) P.roots.toFinset).exists_notMem
  simp only [Finset.mem_insert, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
    Polynomial.IsRoot.def, not_or] at hlam₀_not
  obtain ⟨hlam₀_ne, hP_eval_ne⟩ := hlam₀_not
  let z₁ : EuclideanSpace ℝ (Fin 2) := e m₁.1
  have hz₁_ball : z₁ ∈ Metric.ball z₀ r := htgt ▸ e.map_source m₁.2
  obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
    Metric.nhds_basis_ball.mem_iff.mp (Metric.isOpen_ball.mem_nhds hz₁_ball)
  let δ' : ℝ := δ / 4
  have hδ'_pos : 0 < δ' := by positivity
  have hrect_mem : ∀ s t : ℝ,
      s ∈ Set.Ioo (z₁ 0 - δ') (z₁ 0 + δ') →
      t ∈ Set.Ioo (z₁ 1 - δ') (z₁ 1 + δ') →
      ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t] : EuclideanSpace ℝ (Fin 2)) ∈ e.target := by
    intro s t hs ht
    rw [htgt]
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    have hs_abs : |s - z₁ 0| < δ' := abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht_abs : |t - z₁ 1| < δ' := abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    have h0 : (((EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t] - z₁).ofLp 0) = s - z₁ 0 := by simp
    have h1 : (((EuclideanSpace.equiv (Fin 2) ℝ).symm ![s, t] - z₁).ofLp 1) = t - z₁ 1 := by simp
    rw [h0, h1]
    have hsq1 : (s - z₁ 0) ^ 2 < δ' ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ'_pos])
    have hsq2 : (t - z₁ 1) ^ 2 < δ' ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hδ'_pos])
    have hsum_sq : (s - z₁ 0) ^ 2 + (t - z₁ 1) ^ 2 < δ ^ 2 := by
      have hδ'_sq : δ' ^ 2 = δ ^ 2 / 16 := by dsimp only [δ']; ring
      linarith [sq_nonneg δ]
    rw [Real.sqrt_lt' hδ_pos]
    exact hsum_sq
  let I₂ : Set ℝ := Set.Ioo (z₁ 1 - δ') (z₁ 1 + δ')
  have hz₁_I₂ : z₁ 1 ∈ I₂ := ⟨by linarith, by linarith⟩
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z₁ 0, t]
  have hγ₂_mem : ∀ t ∈ I₂, γ₂ t ∈ e.target :=
    fun t ht ↦ hrect_mem (z₁ 0) t ⟨by linarith, by linarith⟩ ht
  let a : ℕ → ℝ → ℂ := fun j t ↦
    if ht : j ≤ d ∧ t ∈ I₂ then
      ∑ i ∈ Finset.range (d + 1 - j),
        (lam₀ ^ i) * c ![i, j] ⟨e.symm (γ₂ t), e.map_target (hγ₂_mem t ht.2)⟩
    else 0
  have ha_cont : ∀ j ≤ d, ContDiffOn ℝ ∞ (a j) I₂ := by
    intro j hj
    refine ContDiffOn.congr (f := fun t : ℝ ↦
        ∑ i ∈ Finset.range (d + 1 - j),
          (lam₀ ^ i) * Function.extend Subtype.val (chartPullbackSymm2 e he (c ![i, j])) 0 (γ₂ t))
      ?_ (fun t ht ↦ ?_)
    · refine ContDiffOn.sum fun i _ ↦ ContDiffOn.mul contDiffOn_const ?_
      have hext_cont := extend_contDiffOn_target2 e (chartPullbackSymm2 e he (c ![i, j]))
      have hγ₂_cont : ContDiff ℝ ∞ γ₂ := by
        have hlin : γ₂ = fun t : ℝ ↦
            (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z₁ 0, 0] +
              t • (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1] := by
          ext t k
          fin_cases k <;> simp [γ₂]
        rw [hlin]
        exact contDiff_const.add (contDiff_id.smul contDiff_const)
      exact hext_cont.comp hγ₂_cont.contDiffOn hγ₂_mem
    · dsimp only [a]
      rw [dite_eq_left_of_eq_true (eq_true ⟨hj, ht⟩)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Subtype.val_injective.extend_apply
        (chartPullbackSymm2 e he (c ![i, j])) 0 ⟨γ₂ t, hγ₂_mem t ht⟩,
        chartPullbackSymm2_apply]
  have ha_j₀_ne : a j₀ (z₁ 1) ≠ 0 := by
    dsimp only [a]
    rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, hz₁_I₂⟩)]
    have hγ_z₁ : γ₂ (z₁ 1) = z₁ := by
      ext k
      fin_cases k <;> simp [γ₂]
    have hsymm_z₁ : (⟨e.symm (γ₂ (z₁ 1)), e.map_target (hγ₂_mem (z₁ 1) hz₁_I₂)⟩ :
        chartOpens e) = m₁ := by
      apply Subtype.ext
      simp only [hγ_z₁]
      exact e.left_inv m₁.2
    have hP_val : P.eval lam₀ =
        ∑ i ∈ Finset.range (d + 1 - j₀), (lam₀ ^ i) * c ![i, j₀] m₁ := by
      dsimp only [P]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Polynomial.eval_monomial]
      ring
    simp_rw [hsymm_z₁]
    rw [← hP_val]
    exact hP_eval_ne
  let c_ode : Fin (j₀ + 1) → ℝ → ℂ := fun j t ↦ a (j : ℕ) t
  have hc_ode_cont : ∀ j : Fin (j₀ + 1), ContDiffOn ℝ ∞ (c_ode j) I₂ :=
    fun j ↦ ha_cont (j : ℕ) (by omega)
  have hc_ode_last : c_ode (Fin.last j₀) (z₁ 1) ≠ 0 := ha_j₀_ne
  have hex_ode : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ' ∧ ∃ u_sol : ℝ → ℂ,
      ContDiffOn ℝ ∞ u_sol (Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε)) ∧
      u_sol (z₁ 1) ≠ 0 ∧
      (2 ≤ j₀ → ∃ t₂ ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε), u_sol t₂ ≠ u_sol (z₁ 1)) ∧
      ∀ t ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε), complexLinearODEOp j₀ c_ode u_sol t = 0 := by
    by_cases hj2 : 2 ≤ j₀
    · obtain ⟨ε, hε, hεδ', u_sol, hu_cont, hu0, _, hu_nc, hu_ode⟩ :=
        exists_nonconstant_sol_complexLinearODEOp hj2 hδ'_pos hc_ode_cont hc_ode_last
      refine ⟨ε, hε, hεδ', u_sol, hu_cont, hu0 ▸ one_ne_zero, fun _ ↦ ?_, hu_ode⟩
      push Not at hu_nc
      exact hu_nc (u_sol (z₁ 1))
    · obtain ⟨ε, hε, hεδ', u_sol, hu_cont, _, hu_ne0, hu_ode⟩ :=
        exists_nonzero_sol_complexLinearODEOp hj₀ hδ'_pos hc_ode_cont hc_ode_last
      exact ⟨ε, hε, hεδ', u_sol, hu_cont, hu_ne0, fun h ↦ absurd h hj2, hu_ode⟩
  obtain ⟨ε, hε_pos, hεδ', u_sol, hu_cont, hu_ne0, hu_nc_of_ge2, hu_ode⟩ := hex_ode
  have hab' : Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε) ⊆ I₂ :=
    fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  let V : Set M := e.source ∩
    e ⁻¹' {z : EuclideanSpace ℝ (Fin 2) |
      z 0 ∈ Set.Ioo (z₁ 0 - δ') (z₁ 0 + δ') ∧ z 1 ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε)}
  have hV_open : IsOpen V :=
    e.continuousOn.isOpen_inter_preimage e.open_source
      ((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous))
  let ψ := e.restrOpen V hV_open
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    restrOpen_mem_maximalAtlas e he hV_open
  have hz₁_ab' : z₁ 1 ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε) := ⟨by linarith, by linarith⟩
  have hm₁_ψ : m₁.1 ∈ ψ.source := by
    dsimp only [ψ]
    rw [e.restrOpen_source V hV_open]
    refine ⟨m₁.2, m₁.2, ⟨by linarith, by linarith⟩, hz₁_ab'⟩
  have hh_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x : chartOpens ψ ↦ u_sol (ψ x.1 1)) := by
    have hc1 : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun x : chartOpens ψ ↦ (ψ x.1).ofLp 1) :=
      Complex.reCLM.contDiff.contMDiff.comp (coordFun ψ hψ (1 : Fin 2)).contMDiff
    have hmaps : ∀ x : chartOpens ψ, (ψ x.1).ofLp 1 ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε) := by
      intro x
      have hxV : x.1 ∈ V := ((e.restrOpen_source V hV_open ▸ x.2 : x.1 ∈ e.source ∩ V)).2
      simpa [ψ, OpenPartialHomeomorph.coe_restrOpen] using hxV.2.2
    exact hu_cont.contMDiffOn.comp_contMDiff hc1 hmaps
  let g : SmoothCFun 2 (chartOpens ψ) := ⟨fun x : chartOpens ψ ↦ u_sol (ψ x.1 1), hh_cont⟩
  let h : SmoothCFun 2 (chartOpens ψ) := chartExpFirst ψ hψ (by decide) lam₀
  have hg_indep : NotChartDependFirst ψ 1 g := by
    intro x y hagree
    have h1 : (ψ x.1).ofLp 1 = (ψ y.1).ofLp 1 := hagree (1 : Fin 2) le_rfl
    change u_sol ((ψ x.1).ofLp 1) = u_sol ((ψ y.1).ofLp 1)
    rw [h1]
  have hh_indep : NotChartDependLast ψ 1 h := by
    simpa using chartExpFirst_notChartDependLast ψ hψ (by decide) lam₀
  have hg_iter : ∀ (j : ℕ) (x : chartOpens ψ),
      (((coordPartial ψ hψ (1 : Fin 2)).toLinearMap ^ j) g) x =
        iteratedDeriv j u_sol (ψ x.1 1) := by
    intro j
    induction j with
    | zero =>
      intro x
      dsimp only [g]
      rw [pow_zero]
      rfl
    | succ j ih =>
      intro x
      rw [pow_succ', mul_apply_eq_comp, Derivation.coeFn_coe, coordPartial_apply,
        iteratedDeriv_succ]
      have hx_tgt : ψ x.1 ∈ ψ.target := ψ.map_source x.2
      have hx_coord1 : ψ x.1 1 ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε) := by
        have hxV : x.1 ∈ V := ((e.restrOpen_source V hV_open ▸ x.2 : x.1 ∈ e.source ∩ V)).2
        simpa [ψ, OpenPartialHomeomorph.coe_restrOpen] using hxV.2.2
      have hev :
          Function.extend Subtype.val
              (fun z : ψ.target ↦
                (((coordPartial ψ hψ (1 : Fin 2)).toLinearMap ^ j) g)
                  ⟨ψ.symm z.1, ψ.map_target z.2⟩) 0 =ᶠ[𝓝 (ψ x.1)]
            fun z : EuclideanSpace ℝ (Fin 2) ↦ iteratedDeriv j u_sol (z 1) := by
        filter_upwards [ψ.open_target.mem_nhds hx_tgt] with z hz
        rw [Subtype.val_injective.extend_apply
              (fun w : ψ.target ↦
                (((coordPartial ψ hψ (1 : Fin 2)).toLinearMap ^ j) g)
                  ⟨ψ.symm w.1, ψ.map_target w.2⟩) 0 ⟨z, hz⟩,
          ih, ψ.right_inv hz]
      rw [hev.fderiv_eq]
      have hd_within : DifferentiableAt ℝ
          (iteratedDerivWithin j u_sol (Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε))) (ψ x.1 1) :=
        ((hu_cont.differentiableOn_iteratedDerivWithin (m := j)
          (by exact_mod_cast WithTop.coe_lt_top j)
          isOpen_Ioo.uniqueDiffOn) _ hx_coord1).differentiableAt (isOpen_Ioo.mem_nhds hx_coord1)
      have hev_iter : iteratedDerivWithin j u_sol (Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε)) =ᶠ[
          𝓝 (ψ x.1 1)] iteratedDeriv j u_sol := by
        filter_upwards [isOpen_Ioo.mem_nhds hx_coord1] with t ht
        exact iteratedDerivWithin_eq_iteratedDeriv isOpen_Ioo.uniqueDiffOn
          ((hu_cont.contDiffAt (isOpen_Ioo.mem_nhds ht)).of_le (by exact_mod_cast le_top)) ht
      let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
      have hd_u : DifferentiableAt ℝ (iteratedDeriv j u_sol) (p1 (ψ x.1)) :=
        hd_within.congr_of_eventuallyEq hev_iter.symm
      have hcomp := (hd_u.hasDerivAt.hasFDerivAt).comp (ψ x.1) p1.hasFDerivAt
      change (fderiv ℝ (iteratedDeriv j u_sol ∘ p1) (ψ x.1)) (EuclideanSpace.single 1 1) = _
      rw [hcomp.fderiv]
      simp [p1]
  have hsol : (coordDiffOp ψ hψ d (fun I ↦ restrictChartFun e hV_open (c I))).1 (g * h) = 0 := by
    ext x
    rw [mul_comm g h, coordDiffOp_apply]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      ContMDiffMap.coe_zero, Pi.zero_apply]
    have hx_e : x.1 ∈ e.source := ((e.restrOpen_source V hV_open ▸ x.2 : x.1 ∈ e.source ∩ V)).1
    have hx_coord1 : ψ x.1 1 ∈ Set.Ioo (z₁ 1 - ε) (z₁ 1 + ε) := by
      have hxV : x.1 ∈ V := ((e.restrOpen_source V hV_open ▸ x.2 : x.1 ∈ e.source ∩ V)).2
      simpa [ψ, OpenPartialHomeomorph.coe_restrOpen] using hxV.2.2
    have hx_I₂ : ψ x.1 1 ∈ I₂ := hab' hx_coord1
    have ha_zero_gt : ∀ k : ℕ, j₀ < k → a k (ψ x.1 1) = 0 := by
      intro k hk
      simp only [a]
      split_ifs with hkd
      · refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [hc_top i k hk (by omega)]
        simp
      · rfl
    have hsum_d_j₀ :
        (∑ k ∈ Finset.range (d + 1), a k (ψ x.1 1) * iteratedDeriv k u_sol (ψ x.1 1)) =
          complexLinearODEOp j₀ c_ode u_sol (ψ x.1 1) := by
      rw [complexLinearODEOp_apply,
        Fin.sum_univ_eq_sum_range (fun k ↦ a k (ψ x.1 1) * iteratedDeriv k u_sol (ψ x.1 1))
          (j₀ + 1)]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk_d hk_not ↦ ?_
      rw [Finset.mem_range] at hk_d hk_not
      rw [ha_zero_gt k (by omega), zero_mul]
    have hterm_eq : ∀ (k : ℕ) (_ : k ∈ Finset.range (d + 1))
        (I : Fin 2 → ℕ) (_ : I ∈ Finset.univ.piAntidiag k),
        (TauCeti.multiIndexDeriv (coordPartial ψ hψ) (commute_coordPartial ψ hψ) I) (h * g) x *
          restrictChartFun e hV_open (c I) x =
        h x * (lam₀ ^ I 0 * restrictChartFun e hV_open (c I) x *
          iteratedDeriv (I 1) u_sol (ψ x.1 1)) := by
      intro k _ I _
      rw [multiIndexDeriv_chartExpFirst_mul ψ hψ (by decide) lam₀ I hg_indep]
      have hupd_single : Function.update I ⟨0, by decide⟩ 0 = Pi.single 1 (I 1) := by
        ext j
        fin_cases j <;> simp
      rw [hupd_single, TauCeti.multiIndexDeriv_single]
      simp only [ContMDiffMap.coe_mul, Pi.mul_apply, ContMDiffMap.complex_smul_apply]
      rw [hg_iter (I 1) x]
      have hI0 : I ⟨0, by decide⟩ = I 0 := rfl
      rw [hI0]
      dsimp only [h]
      ring
    have hswap :
        (∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
          lam₀ ^ I 0 * restrictChartFun e hV_open (c I) x *
            iteratedDeriv (I 1) u_sol (ψ x.1 1)) =
        ∑ k ∈ Finset.range (d + 1), a k (ψ x.1 1) * iteratedDeriv k u_sol (ψ x.1 1) := by
      have hpair :
          (∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
            lam₀ ^ I 0 * restrictChartFun e hV_open (c I) x *
              iteratedDeriv (I 1) u_sol (ψ x.1 1)) =
          ∑ p ∈ (Finset.range (d + 1)).biUnion (fun k ↦ Finset.univ.piAntidiag k),
            lam₀ ^ p 0 * restrictChartFun e hV_open (c p) x *
              iteratedDeriv (p 1) u_sol (ψ x.1 1) := by
        rw [Finset.sum_biUnion]
        intro k₁ _ k₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro I hI₁ hI₂
        rw [Finset.mem_piAntidiag] at hI₁ hI₂
        exact hne (hI₁.1.symm.trans hI₂.1)
      have hpair2 :
          (∑ k ∈ Finset.range (d + 1), a k (ψ x.1 1) * iteratedDeriv k u_sol (ψ x.1 1)) =
          ∑ k ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1 - k),
            lam₀ ^ i * restrictChartFun e hV_open (c ![i, k]) x *
              iteratedDeriv k u_sol (ψ x.1 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        simp only [a]
        rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, hx_I₂⟩), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [restrictChartFun_apply]
        have hc_eq : (c ![i, k]) ⟨x.1, hx_e⟩ =
            (c ![i, k]) ⟨e.symm (γ₂ (ψ x.1 1)), e.map_target (hγ₂_mem (ψ x.1 1) hx_I₂)⟩ := by
          refine hc_indep ![i, k] (by simp [Fin.sum_univ_two]; omega)
            ⟨x.1, hx_e⟩ ⟨e.symm (γ₂ (ψ x.1 1)), e.map_target (hγ₂_mem (ψ x.1 1) hx_I₂)⟩
            fun j hj ↦ ?_
          have hj1 : j = 1 := Fin.ext (by omega)
          subst hj1
          rw [e.right_inv (hγ₂_mem (ψ x.1 1) hx_I₂)]
          simp [γ₂, ψ, OpenPartialHomeomorph.coe_restrOpen]
        rw [hc_eq]
      rw [hpair, hpair2, Finset.sum_sigma']
      refine Finset.sum_nbij' (fun I ↦ ⟨I 1, I 0⟩) (fun p ↦ ![p.2, p.1])
        (fun I hI ↦ ?_) (fun p hp ↦ ?_) (fun I _ ↦ ?_) (fun p _ ↦ ?_) (fun I _ ↦ ?_)
      · rw [Finset.mem_biUnion] at hI
        obtain ⟨k, hk, hIk⟩ := hI
        rw [Finset.mem_range] at hk
        rw [Finset.mem_piAntidiag] at hIk
        have hsum2 : I 0 + I 1 = k := by simpa [Fin.sum_univ_two] using hIk.1
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range]
        dsimp only
        exact ⟨by omega, by omega⟩
      · rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_range] at hp
        rw [Finset.mem_biUnion]
        refine ⟨p.2 + p.1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Finset.mem_piAntidiag]
        exact ⟨by simp [Fin.sum_univ_two], fun _ _ ↦ Finset.mem_univ _⟩
      · ext j
        fin_cases j <;> simp
      · ext
        · simp
        · simp
      · have hI_eq : (![I 0, I 1] : Fin 2 → ℕ) = I := by
          ext j
          fin_cases j <;> simp
        simp [hI_eq]
    calc
      ∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
          (TauCeti.multiIndexDeriv (coordPartial ψ hψ) (commute_coordPartial ψ hψ) I) (h * g) x *
            restrictChartFun e hV_open (c I) x
        = ∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
            h x * (lam₀ ^ I 0 * restrictChartFun e hV_open (c I) x *
              iteratedDeriv (I 1) u_sol (ψ x.1 1)) := by
          refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun I hI ↦ ?_
          exact hterm_eq k hk I hI
      _ = h x * ∑ k ∈ Finset.range (d + 1), ∑ I ∈ Finset.univ.piAntidiag k,
            lam₀ ^ I 0 * restrictChartFun e hV_open (c I) x *
              iteratedDeriv (I 1) u_sol (ψ x.1 1) := by
          simp_rw [← Finset.mul_sum]
      _ = h x * (∑ k ∈ Finset.range (d + 1), a k (ψ x.1 1) * iteratedDeriv k u_sol (ψ x.1 1)) := by
          rw [hswap]
      _ = h x * complexLinearODEOp j₀ c_ode u_sol (ψ x.1 1) := by
          rw [hsum_d_j₀]
      _ = 0 := by
          rw [hu_ode (ψ x.1 1) hx_coord1, mul_zero]
  let s₂ : ℝ := z₁ 0 + min (δ' / 2) (Real.pi / ‖lam₀‖)
  have hnorm_pos : 0 < ‖lam₀‖ := norm_pos_iff.mpr hlam₀_ne
  have hmin_pos : 0 < min (δ' / 2) (Real.pi / ‖lam₀‖) :=
    lt_min (by positivity) (div_pos Real.pi_pos hnorm_pos)
  have hs₂_mem : s₂ ∈ Set.Ioo (z₁ 0 - δ') (z₁ 0 + δ') := by
    refine ⟨by linarith, ?_⟩
    have hle : min (δ' / 2) (Real.pi / ‖lam₀‖) ≤ δ' / 2 := min_le_left _ _
    linarith
  let w₂ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![s₂, z₁ 1]
  have hw₂_tgt : w₂ ∈ ψ.target := by
    rw [restrOpen_target]
    have hw₂_e : w₂ ∈ e.target := hrect_mem s₂ (z₁ 1) hs₂_mem ⟨by linarith, by linarith⟩
    refine ⟨hw₂_e, e.map_target hw₂_e, ?_⟩
    rw [Set.mem_preimage, e.right_inv hw₂_e]
    simp [w₂, hs₂_mem.1, hs₂_mem.2, hz₁_ab'.1, hz₁_ab'.2]
  have hexp_ne : Complex.exp (lam₀ * (z₁ 0 : ℂ)) ≠ Complex.exp (lam₀ * (s₂ : ℂ)) := by
    intro hexp_eq
    have hdiff_eq : Complex.exp (lam₀ * ((s₂ - z₁ 0 : ℝ) : ℂ)) = 1 := by
      have hsplit : lam₀ * (s₂ : ℂ) = lam₀ * (z₁ 0 : ℂ) + lam₀ * ((s₂ - z₁ 0 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hsplit, Complex.exp_add] at hexp_eq
      exact mul_left_cancel₀ (Complex.exp_ne_zero (lam₀ * (z₁ 0 : ℂ)))
        (by simpa using hexp_eq.symm)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hdiff_eq
    have hnorm_eq : ‖lam₀ * ((s₂ - z₁ 0 : ℝ) : ℂ)‖ = ‖(k : ℂ) * (2 * Real.pi * Complex.I)‖ :=
      congrArg norm hk
    have hs₂_sub : 0 < s₂ - z₁ 0 := by
      simp only [s₂, add_sub_cancel_left]
      exact hmin_pos
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₂_sub,
      norm_mul, norm_mul, Complex.norm_intCast, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one] at hnorm_eq
    have hk0 : k = 0 := by
      by_contra hk_ne
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
      have hle_pi : ‖lam₀‖ * (s₂ - z₁ 0) ≤ Real.pi := by
        have h1 : s₂ - z₁ 0 ≤ Real.pi / ‖lam₀‖ := by
          simp [s₂]
        exact (mul_le_mul_of_nonneg_left h1 hnorm_pos.le).trans
          (by rw [mul_div_cancel₀ _ hnorm_pos.ne'])
      nlinarith [Real.pi_pos]
    rw [hk0] at hnorm_eq
    simp only [Int.cast_zero, abs_zero, zero_mul, mul_eq_zero, norm_eq_zero, hlam₀_ne,
      false_or] at hnorm_eq
    linarith
  have hg_eval : ∀ y : chartOpens ψ, g y = u_sol (ψ y.1 1) := fun _ ↦ rfl
  have hh_nc : ∃ x y : chartOpens ψ, h x ≠ h y := by
    refine ⟨⟨m₁.1, hm₁_ψ⟩, ⟨ψ.symm w₂, ψ.map_target hw₂_tgt⟩, ?_⟩
    simp only [h, chartExpFirst_apply]
    have hψ_m₁ : ψ m₁.1 = z₁ := by simp [ψ, OpenPartialHomeomorph.coe_restrOpen, z₁]
    rw [hψ_m₁, ψ.right_inv hw₂_tgt]
    simpa [w₂] using hexp_ne
  have hgh_nc : ∃ x y : chartOpens ψ, (g * h) x ≠ (g * h) y := by
    refine ⟨⟨m₁.1, hm₁_ψ⟩, ⟨ψ.symm w₂, ψ.map_target hw₂_tgt⟩, ?_⟩
    rw [ContMDiffMap.coe_mul, Pi.mul_apply, Pi.mul_apply, hg_eval, hg_eval]
    simp only [h, chartExpFirst_apply]
    have hψ_m₁ : ψ m₁.1 = z₁ := by simp [ψ, OpenPartialHomeomorph.coe_restrOpen, z₁]
    rw [hψ_m₁, ψ.right_inv hw₂_tgt]
    have hw₂_0 : w₂ ⟨0, by decide⟩ = s₂ := by simp [w₂]
    have hw₂_1 : w₂ 1 = z₁ 1 := by simp [w₂]
    rw [hw₂_0, hw₂_1]
    exact fun heq ↦ hexp_ne (mul_left_cancel₀ hu_ne0 heq)
  have hh_dep0 : ¬ NotChartDependFirst ψ 1 h := by
    intro hdep
    have hψ_m₁ : ψ m₁.1 = z₁ := by simp [ψ, OpenPartialHomeomorph.coe_restrOpen, z₁]
    have heq : h ⟨m₁.1, hm₁_ψ⟩ = h ⟨ψ.symm w₂, ψ.map_target hw₂_tgt⟩ := by
      refine hdep ⟨m₁.1, hm₁_ψ⟩ ⟨ψ.symm w₂, ψ.map_target hw₂_tgt⟩ fun j hj ↦ ?_
      have hj1 : j = 1 := Fin.ext (by omega)
      subst hj1
      rw [hψ_m₁, ψ.right_inv hw₂_tgt]
      simp [w₂]
    simp only [h, chartExpFirst_apply] at heq
    rw [hψ_m₁, ψ.right_inv hw₂_tgt] at heq
    exact hexp_ne (by simpa [w₂] using heq)
  have hg_nc_of_ge2 : 2 ≤ j₀ → ∃ x y : chartOpens ψ, g x ≠ g y := by
    intro hj2
    obtain ⟨t₂, ht₂, hut₂⟩ := hu_nc_of_ge2 hj2
    let wg : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z₁ 0, t₂]
    have hwg_tgt : wg ∈ ψ.target := by
      rw [restrOpen_target]
      have hwg_e : wg ∈ e.target := hrect_mem (z₁ 0) t₂ ⟨by linarith, by linarith⟩ (hab' ht₂)
      refine ⟨hwg_e, e.map_target hwg_e, ?_⟩
      rw [Set.mem_preimage, e.right_inv hwg_e]
      simp [wg, ht₂.1, ht₂.2, hδ'_pos]
    refine ⟨⟨ψ.symm wg, ψ.map_target hwg_tgt⟩, ⟨m₁.1, hm₁_ψ⟩, ?_⟩
    rw [hg_eval, hg_eval]
    have hψ_m₁ : ψ m₁.1 = z₁ := by simp [ψ, OpenPartialHomeomorph.coe_restrOpen, z₁]
    rw [ψ.right_inv hwg_tgt, hψ_m₁]
    have hwg_1 : wg 1 = t₂ := by simp [wg]
    rwa [hwg_1]
  have hg_dep1_of_ge2 : 2 ≤ j₀ → ¬ NotChartDependLast ψ 1 g := by
    intro hj2 hdep
    obtain ⟨t₂, ht₂, hut₂⟩ := hu_nc_of_ge2 hj2
    let wg : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![z₁ 0, t₂]
    have hwg_tgt : wg ∈ ψ.target := by
      rw [restrOpen_target]
      have hwg_e : wg ∈ e.target := hrect_mem (z₁ 0) t₂ ⟨by linarith, by linarith⟩ (hab' ht₂)
      refine ⟨hwg_e, e.map_target hwg_e, ?_⟩
      rw [Set.mem_preimage, e.right_inv hwg_e]
      simp [wg, ht₂.1, ht₂.2, hδ'_pos]
    have hψ_m₁ : ψ m₁.1 = z₁ := by simp [ψ, OpenPartialHomeomorph.coe_restrOpen, z₁]
    have heq : g ⟨ψ.symm wg, ψ.map_target hwg_tgt⟩ = g ⟨m₁.1, hm₁_ψ⟩ := by
      refine hdep ⟨ψ.symm wg, ψ.map_target hwg_tgt⟩ ⟨m₁.1, hm₁_ψ⟩ fun j hj ↦ ?_
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      rw [ψ.right_inv hwg_tgt, hψ_m₁]
      simp [wg]
    rw [hg_eval, hg_eval, ψ.right_inv hwg_tgt, hψ_m₁] at heq
    have hwg_1 : wg 1 = t₂ := by simp [wg]
    rw [hwg_1] at heq
    exact hut₂ heq
  exact ⟨V, hV_open, g, h, hm₁_ψ, hg_indep, hh_indep, hsol, hgh_nc, hh_nc, hh_dep0,
    hg_nc_of_ge2, hg_dep1_of_ge2⟩

/-- **Theorem 3 (Vector-field form, `main.tex`, lines 350–401).** Let `M` be a 2-dimensional
Hausdorff smooth manifold, `D ∈ DO(M)` be a differential operator, and `X` be a non-vanishing
smooth real vector field on `M` whose induced first-order homogeneous operator
`L = vectorFieldDiffOp X` is a simple symmetry operator of `D` (`[D, L] = 0`) which does not
generate `D`. Then there exist a point `m ∈ M` and a chart `(U, ψ)` around `m` admitting a
non-constant `ψ`-separated solution `f` of `(D|_U) f = 0`. -/
theorem theorem3_separation_of_vectorField [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (D : DiffOp 2 M)
    (X : Cₛ^∞⟮𝓡 2; EuclideanSpace ℝ (Fin 2), (TangentSpace (𝓡 2) : M → Type _)⟯)
    (hX_ne : X ≠ 0)
    (hL_symm : IsSimpleSymmetryOp D (vectorFieldDiffOp X))
    (hL_not_gen : ¬ GeneratesOp (vectorFieldDiffOp X) D) :
    ∃ (m : M) (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
      (_ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
      (f : SmoothCFun 2 (chartOpens ψ)),
      m ∈ ψ.source ∧
      IsChartSeparatedSolution ψ (restrictDiffOp (chartOpens ψ) D) f ∧
      ∃ x y : chartOpens ψ, f x ≠ f y := by
  classical
  have hm₀_ex : ∃ m₀ : M, X m₀ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hX_ne (DFunLike.ext _ _ h0)
  obtain ⟨m₀, hXm₀⟩ := hm₀_ex
  have hX_cont : ContMDiffOn (𝓡 2) (𝓡 2).tangent ∞
      (fun y : M ↦ (⟨y, X y⟩ : TangentBundle (𝓡 2) M)) Set.univ :=
    X.contMDiff.contMDiffOn
  obtain ⟨e_raw, u, he_raw, hm₀_raw, hu_ne, he_raw_deriv⟩ :=
    TauCeti.exists_chart_mfderiv_eq_const (m := ⊤) (n := ∞)
      (by simp) (by simp)
      (by
        have hr : Set.range (𝓡 2) = Set.univ := by
          ext z
          exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨z, rfl⟩⟩
        rw [ModelWithCorners.IsInteriorPoint, hr, interior_univ]
        exact Set.mem_univ _ :
        (𝓡 2).IsInteriorPoint m₀)
      hX_cont Filter.univ_mem hXm₀
  let A := rectifyVec2 u hu_ne
  let e₀ := e_raw.trans A.toHomeomorph.toOpenPartialHomeomorph
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    trans_cle_mem_maximalAtlas e_raw he_raw A
  have hm₀_e₀ : m₀ ∈ e₀.source := by
    simp [e₀, hm₀_raw]
  have he₀_deriv : ∀ y ∈ e₀.source,
      mfderiv (𝓡 2) (𝓡 2) e₀ y (X y) = EuclideanSpace.single 0 1 := by
    intro y hy
    have hy_raw : y ∈ e_raw.source := by
      simp only [e₀, OpenPartialHomeomorph.trans_source,
        Homeomorph.toOpenPartialHomeomorph_source,
        Set.mem_inter_iff, Set.mem_preimage, Set.mem_univ, and_true] at hy
      exact hy
    have he_eq : (e₀ : M → EuclideanSpace ℝ (Fin 2)) = (A : EuclideanSpace ℝ (Fin 2) → _) ∘ e_raw :=
      rfl
    have he_raw_mdiff : MDifferentiableAt (𝓡 2) (𝓡 2) e_raw y :=
      ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 2) (n := ∞) he_raw).contMDiffAt
        (e_raw.open_source.mem_nhds hy_raw)).mdifferentiableAt (by simp)
    have hA_mdiff : MDifferentiableAt (𝓡 2) (𝓡 2) (A : EuclideanSpace ℝ (Fin 2) → _) (e_raw y) :=
      A.toContinuousLinearMap.differentiableAt.mdifferentiableAt
    have hA_mfderiv :
        mfderiv (𝓡 2) (𝓡 2) (A : EuclideanSpace ℝ (Fin 2) → _) (e_raw y) =
          A.toContinuousLinearMap :=
      (A.toContinuousLinearMap.differentiableAt.hasFDerivAt.hasMFDerivAt).mfderiv.trans
        (ContinuousLinearMap.fderiv _)
    have hcomp := mfderiv_comp (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) y hA_mdiff he_raw_mdiff
    have hcomp_app : mfderiv (𝓡 2) (𝓡 2) e₀ y (X y) =
        A (mfderiv (𝓡 2) (𝓡 2) e_raw y (X y)) := by
      have h1 := DFunLike.congr_fun hcomp (X y)
      rw [← he_eq, hA_mfderiv] at h1
      exact h1
    have hraw : mfderiv (𝓡 2) (𝓡 2) e_raw y (X y) = u := he_raw_deriv y hy_raw
    rw [hcomp_app, hraw]
    simp [A, rectifyVec2_apply]
    rfl
  let L : DiffOp 2 M := vectorFieldDiffOp X
  have hL_e₀ : (restrictDiffOp (chartOpens e₀) L).1 = (coordPartial e₀ he₀ 0).toLinearMap :=
    restrictDiffOp_vectorField_eq_coordPartial X e₀ he₀ he₀_deriv
  obtain ⟨r₀, c₀, hr₀_pos, hball₀, hD_ball₀⟩ :=
    exists_ball_eq_coordDiffOp e₀ he₀ m₀ hm₀_e₀ (restrictDiffOp (chartOpens e₀) D)
      ((restrictDiffOp (chartOpens e₀) D).2.choose_spec)
  set d₀ : ℕ := (restrictDiffOp (chartOpens e₀) D).2.choose
  let V₀ : Set M := e₀.source ∩ e₀ ⁻¹' Metric.ball (e₀ m₀) r₀
  have hV₀_open : IsOpen V₀ :=
    e₀.continuousOn.isOpen_inter_preimage e₀.open_source Metric.isOpen_ball
  let e₁ := e₀.restrOpen V₀ hV₀_open
  have he₁ : e₁ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    restrOpen_mem_maximalAtlas e₀ he₀ hV₀_open
  have hm₀_e₁ : m₀ ∈ e₁.source := by
    dsimp only [e₁]
    rw [e₀.restrOpen_source V₀ hV₀_open]
    exact ⟨hm₀_e₀, hm₀_e₀, Metric.mem_ball_self hr₀_pos⟩
  have he₁_tgt : e₁.target = Metric.ball (e₀ m₀) r₀ := by
    rw [restrOpen_target]
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, V₀]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · have h := hz.2.2
      rwa [e₀.right_inv hz.1] at h
    · exact ⟨hball₀ hz, e₀.map_target (hball₀ hz), by rw [e₀.right_inv (hball₀ hz)]; exact hz⟩
  let c₁ : (Fin 2 → ℕ) → SmoothCFun 2 (chartOpens e₁) :=
    fun I ↦ restrictChartFun e₀ hV₀_open (c₀ I)
  have hD_e₁ : restrictDiffOp (chartOpens e₁) D = coordDiffOp e₁ he₁ d₀ c₁ := by
    ext f x
    obtain ⟨β, -, hβ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
        (e₁.open_source.mem_nhds x.2)
    have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
        (fun y : chartOpens e₀ ↦ (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1) := by
      refine contMDiff_of_tsupport fun y hy ↦ ?_
      have hy₁ : y.1 ∈ (chartOpens e₁ : Set M) := by
        apply hβ
        have hsupp : Function.support
            (fun w : chartOpens e₀ ↦ (β w.1 : ℂ) * Function.extend Subtype.val f 0 w.1) ⊆
            {w : chartOpens e₀ | w.1 ∈ Function.support β} := by
          intro w hw
          change w.1 ∈ Function.support β
          rw [Function.mem_support] at hw ⊢
          intro h0
          exact hw (by simp [h0])
        have hcl := closure_mono hsupp hy
        dsimp only [tsupport]
        rw [mem_closure_iff] at hcl ⊢
        intro o ho hyo
        obtain ⟨w, hwo, hwβ⟩ :=
          hcl {w : chartOpens e₀ | w.1 ∈ o} (ho.preimage continuous_subtype_val) hyo
        exact ⟨w.1, hwo, hwβ⟩
      have hfc := extend_contMDiffOn_chart2 e₁ f
      exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
        ((β.contMDiffAt.of_le (mod_cast le_top)).comp y contMDiff_subtype_val.contMDiffAt)).mul
        ((hfc.contMDiffAt ((chartOpens e₁).isOpen.mem_nhds hy₁)).comp y
          contMDiff_subtype_val.contMDiffAt)
    let F : SmoothCFun 2 (chartOpens e₀) :=
      ⟨fun y : chartOpens e₀ ↦ (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1, hF_cont⟩
    obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
      (Filter.inter_mem β.eventuallyEq_one (e₁.open_source.mem_nhds x.2))
    have hrest_ev : (restrictChartFun e₀ hV₀_open F : chartOpens e₁ → ℂ) =ᶠ[𝓝 x] f := by
      have hnhds : {y : chartOpens e₁ | y.1 ∈ W} ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
      filter_upwards [hnhds] with y hy
      rw [restrictChartFun_apply]
      change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
      rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
        Subtype.val_injective.extend_apply f 0 y]
    have hsub₁ := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp (chartOpens e₁) D)
      (f := restrictChartFun e₀ hV₀_open F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    have hsub₂ := diffOp_apply_eq_zero_of_eventuallyEq (coordDiffOp e₁ he₁ d₀ c₁)
      (f := restrictChartFun e₀ hV₀_open F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub₁ hsub₂
    rw [← hsub₁, ← hsub₂, restrictDiffOp_restrOpen_apply]
    have hx_e₀ : x.1 ∈ e₀.source :=
      ((e₀.restrOpen_source V₀ hV₀_open ▸ x.2 : x.1 ∈ e₀.source ∩ V₀)).1
    have hx_ball : e₀ x.1 ∈ Metric.ball (e₀ m₀) r₀ := by
      have hxV₀ : x.1 ∈ V₀ := ((e₀.restrOpen_source V₀ hV₀_open ▸ x.2 : x.1 ∈ e₀.source ∩ V₀)).2
      exact hxV₀.2
    rw [hD_ball₀ F ⟨x.1, hx_e₀⟩ hx_ball, ← coordDiffOp_restrictChartFun e₀ he₀ hV₀_open d₀ c₀ F x]
  have hL_e₁ : (restrictDiffOp (chartOpens e₁) L).1 = (coordPartial e₁ he₁ 0).toLinearMap := by
    ext f x
    obtain ⟨β, -, hβ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
        (e₁.open_source.mem_nhds x.2)
    have hF_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
        (fun y : chartOpens e₀ ↦ (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1) := by
      refine contMDiff_of_tsupport fun y hy ↦ ?_
      have hy₁ : y.1 ∈ (chartOpens e₁ : Set M) := by
        apply hβ
        have hsupp : Function.support
            (fun w : chartOpens e₀ ↦ (β w.1 : ℂ) * Function.extend Subtype.val f 0 w.1) ⊆
            {w : chartOpens e₀ | w.1 ∈ Function.support β} := by
          intro w hw
          change w.1 ∈ Function.support β
          rw [Function.mem_support] at hw ⊢
          intro h0
          exact hw (by simp [h0])
        have hcl := closure_mono hsupp hy
        dsimp only [tsupport]
        rw [mem_closure_iff] at hcl ⊢
        intro o ho hyo
        obtain ⟨w, hwo, hwβ⟩ :=
          hcl {w : chartOpens e₀ | w.1 ∈ o} (ho.preimage continuous_subtype_val) hyo
        exact ⟨w.1, hwo, hwβ⟩
      have hfc := extend_contMDiffOn_chart2 e₁ f
      exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
        ((β.contMDiffAt.of_le (mod_cast le_top)).comp y contMDiff_subtype_val.contMDiffAt)).mul
        ((hfc.contMDiffAt ((chartOpens e₁).isOpen.mem_nhds hy₁)).comp y
          contMDiff_subtype_val.contMDiffAt)
    let F : SmoothCFun 2 (chartOpens e₀) :=
      ⟨fun y : chartOpens e₀ ↦ (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1, hF_cont⟩
    obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
      (Filter.inter_mem β.eventuallyEq_one (e₁.open_source.mem_nhds x.2))
    have hrest_ev : (restrictChartFun e₀ hV₀_open F : chartOpens e₁ → ℂ) =ᶠ[𝓝 x] f := by
      have hnhds : {y : chartOpens e₁ | y.1 ∈ W} ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
      filter_upwards [hnhds] with y hy
      rw [restrictChartFun_apply]
      change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
      rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
        Subtype.val_injective.extend_apply f 0 y]
    have hsub₁ := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp (chartOpens e₁) L)
      (f := restrictChartFun e₀ hV₀_open F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    let dp0 : DiffOp 2 (chartOpens e₁) :=
      coordDiffOp e₁ he₁ 1 (fun I ↦ if I = Pi.single 0 1 then 1 else 0)
    have hdp0 : ∀ g : SmoothCFun 2 (chartOpens e₁),
        dp0.1 g = coordPartial e₁ he₁ 0 g := by
      intro g
      ext y
      rw [coordDiffOp_apply, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Finset.piAntidiag_zero, Finset.sum_singleton, TauCeti.multiIndexDeriv_zero,
        one_apply_eq_self]
      have h0_ne : (0 : Fin 2 → ℕ) ≠ Pi.single 0 1 := by
        intro h0
        have := congrFun h0 0
        simp at this
      simp only [h0_ne, ↓reduceIte, mul_zero, zero_add]
      rw [Finset.sum_eq_single (Pi.single 0 1)]
      · simp [TauCeti.multiIndexDeriv_single]
      · intro I _ hne
        simp [hne]
      · intro hnot
        exfalso
        apply hnot
        rw [Finset.mem_piAntidiag]
        exact ⟨by simp, fun _ _ ↦ Finset.mem_univ _⟩
    have hsub₂ := diffOp_apply_eq_zero_of_eventuallyEq dp0
      (f := restrictChartFun e₀ hV₀_open F - f) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub₁ hsub₂
    rw [hdp0, hdp0, ← Derivation.coeFn_coe (coordPartial e₁ he₁ 0)] at hsub₂
    rw [← hsub₁, ← hsub₂, restrictDiffOp_restrOpen_apply,
      DFunLike.congr_fun (DFunLike.congr_fun hL_e₀ F) _,
      Derivation.coeFn_coe]
    exact (coordPartial_restrictChartFun e₀ he₀ hV₀_open 0 F x).symm
  have hcomm_e₁ :
      coordDiffOp e₁ he₁ d₀ (fun I ↦ coordPartial e₁ he₁ 0 (c₁ I)) = 0 := by
    ext f x
    have hsymm_e₁ :
        (restrictDiffOp (chartOpens e₁) L * restrictDiffOp (chartOpens e₁) D).1 f x -
          (restrictDiffOp (chartOpens e₁) D * restrictDiffOp (chartOpens e₁) L).1 f x = 0 := by
      have hLD : D * L = L * D := (isSimpleSymmetryOp_iff D L).mp hL_symm
      obtain ⟨β, -, hβ⟩ :=
        (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
          (e₁.open_source.mem_nhds x.2)
      have hF_M_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
          (fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val f 0 y) := by
        refine contMDiff_of_tsupport fun y hy ↦ ?_
        have hy₁ : y ∈ (chartOpens e₁ : Set M) := by
          apply hβ
          refine closure_mono (fun w hw ↦ ?_) hy
          rw [Function.mem_support] at hw ⊢
          intro h0
          exact hw (by simp [h0])
        have hfc := extend_contMDiffOn_chart2 e₁ f
        exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
          (β.contMDiffAt.of_le (mod_cast le_top))).mul
          (hfc.contMDiffAt ((chartOpens e₁).isOpen.mem_nhds hy₁))
      let F_M : SmoothCFun 2 M :=
        ⟨fun y : M ↦ (β y : ℂ) * Function.extend Subtype.val f 0 y, hF_M_cont⟩
      obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
        (Filter.inter_mem β.eventuallyEq_one (e₁.open_source.mem_nhds x.2))
      have hrest_ev : (restrictFun (chartOpens e₁) F_M : chartOpens e₁ → ℂ) =ᶠ[𝓝 x] f := by
        have hnhds : {y : chartOpens e₁ | y.1 ∈ W} ∈ 𝓝 x :=
          continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
        filter_upwards [hnhds] with y hy
        rw [restrictFun_apply]
        change (β y.1 : ℂ) * Function.extend Subtype.val f 0 y.1 = f y
        rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
          Subtype.val_injective.extend_apply f 0 y]
      have hLD_f : (restrictDiffOp (chartOpens e₁) L * restrictDiffOp (chartOpens e₁) D).1 f x =
          (L * D).1 F_M x.1 := by
        have hsub := diffOp_apply_eq_zero_of_eventuallyEq
          (restrictDiffOp (chartOpens e₁) L * restrictDiffOp (chartOpens e₁) D)
          (f := restrictFun (chartOpens e₁) F_M - f) (x := x) (by
            filter_upwards [hrest_ev] with y hy; simp [hy])
        rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
        rw [← hsub]
        simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
        have hDF : (restrictDiffOp (chartOpens e₁) D).1 (restrictFun (chartOpens e₁) F_M) =
            restrictFun (chartOpens e₁) (D.1 F_M) := by
          ext y
          rw [restrictFun_apply]
          exact restrictDiffOp_restrictFun_apply (chartOpens e₁) D F_M y
        rw [hDF, restrictDiffOp_restrictFun_apply (chartOpens e₁) L (D.1 F_M) x]
      have hDL_f : (restrictDiffOp (chartOpens e₁) D * restrictDiffOp (chartOpens e₁) L).1 f x =
          (D * L).1 F_M x.1 := by
        have hsub := diffOp_apply_eq_zero_of_eventuallyEq
          (restrictDiffOp (chartOpens e₁) D * restrictDiffOp (chartOpens e₁) L)
          (f := restrictFun (chartOpens e₁) F_M - f) (x := x) (by
            filter_upwards [hrest_ev] with y hy; simp [hy])
        rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub
        rw [← hsub]
        simp only [Subalgebra.coe_mul, mul_apply_eq_comp]
        have hLF : (restrictDiffOp (chartOpens e₁) L).1 (restrictFun (chartOpens e₁) F_M) =
            restrictFun (chartOpens e₁) (L.1 F_M) := by
          ext y
          rw [restrictFun_apply]
          exact restrictDiffOp_restrictFun_apply (chartOpens e₁) L F_M y
        rw [hLF, restrictDiffOp_restrictFun_apply (chartOpens e₁) D (L.1 F_M) x]
      rw [hLD_f, hDL_f, hLD, sub_self]
    have hcomm_lin := DFunLike.congr_fun
      (DFunLike.congr_fun (comm_coordPartial_coordDiffOp e₁ he₁ 0 d₀ c₁) f) x
    rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply] at hcomm_lin
    rw [← hcomm_lin]
    simpa [hD_e₁, hL_e₁, Subalgebra.coe_mul, mul_apply_eq_comp] using hsymm_e₁
  have hc₁_deriv0 : ∀ I : Fin 2 → ℕ, ∑ j, I j ≤ d₀ → coordPartial e₁ he₁ 0 (c₁ I) = 0 :=
    (coordDiffOp_eq_zero_iff e₁ he₁).mp hcomm_e₁
  have hc₁_indep : ∀ I : Fin 2 → ℕ, ∑ j, I j ≤ d₀ → NotChartDependFirst e₁ 1 (c₁ I) := by
    intro I hI
    refine notChartDependFirst_of_target_eq_ball_of_coordPartial_eq_zero e₁ he₁ he₁_tgt 1 (c₁ I)
      fun j hj ↦ ?_
    have hj0 : j = 0 := Fin.ext (by omega)
    subst hj0
    exact hc₁_deriv0 I hI
  have hex_j : ∃ j ∈ Finset.Icc 1 d₀,
      ∃ i ∈ Finset.range (d₀ + 1 - j), c₁ ![i, j] ≠ 0 := by
    by_contra hno_j
    push Not at hno_j
    apply hL_not_gen
    refine ⟨chartOpens e₁, ⟨m₀, hm₀_e₁⟩, d₀, fun i ↦ c₁ ![i, 0], ?_⟩
    ext f x
    rw [hD_e₁, coordDiffOp_apply, ← Subalgebra.coe_val, map_sum]
    simp only [ContMDiffMap.coe_sum, Finset.sum_apply, ContMDiffMap.coe_mul, Pi.mul_apply,
      Subalgebra.coe_val, LinearMap.sum_apply, smulDiffOp_apply]
    rw [Fin.sum_univ_eq_sum_range
      (fun k ↦ c₁ ![k, 0] x * ((restrictDiffOp (chartOpens e₁) (vectorFieldDiffOp X) ^ k).1 f) x)
      (d₀ + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    rw [Finset.sum_eq_single ![k, 0]]
    · have hI_single : (![k, 0] : Fin 2 → ℕ) = Pi.single 0 k := by
        ext j
        fin_cases j <;> simp
      have hpow : (((restrictDiffOp (chartOpens e₁) L) ^ k).1 f) x =
          (((coordPartial e₁ he₁ 0).toLinearMap ^ k) f) x := by
        have hlin : (restrictDiffOp (chartOpens e₁) L).1 = (coordPartial e₁ he₁ 0).toLinearMap :=
          hL_e₁
        have hpow_lin : ((restrictDiffOp (chartOpens e₁) L) ^ k).1 =
            (restrictDiffOp (chartOpens e₁) L).1 ^ k := by
          simp only [Subalgebra.coe_pow]
        rw [hpow_lin, hlin]
      rw [hI_single, TauCeti.multiIndexDeriv_single, hpow, mul_comm]
    · intro I hI hne
      rw [Finset.mem_piAntidiag] at hI
      have hI_eq : I = ![I 0, I 1] := by
        ext j
        fin_cases j <;> simp
      have hI1_ne : I 1 ≠ 0 := by
        intro h0
        apply hne
        ext j
        fin_cases j
        · have hsum : I 0 + I 1 = k := by simpa [Fin.sum_univ_two] using hI.1
          simp [h0] at hsum
          simp [hsum]
        · simp [h0]
      have hI_sum : I 0 + I 1 = k := by simpa [Fin.sum_univ_two] using hI.1
      have hc0 := hno_j (I 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (I 0)
        (Finset.mem_range.mpr (by omega))
      rw [hI_eq, hc0]
      simp
    · intro hnot
      exfalso
      apply hnot
      rw [Finset.mem_piAntidiag]
      exact ⟨by simp [Fin.sum_univ_two], fun _ _ ↦ Finset.mem_univ _⟩
  let P_j : ℕ → Prop := fun j ↦ ∃ i ∈ Finset.range (d₀ + 1 - j), c₁ ![i, j] ≠ 0
  let S : Finset ℕ := @Finset.filter ℕ P_j (Classical.decPred P_j) (Finset.Icc 1 d₀)
  have hS_ne : S.Nonempty := by
    obtain ⟨j, hj, hi⟩ := hex_j
    exact ⟨j, (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc 1 d₀) j).mpr ⟨hj, hi⟩⟩
  let j_max : ℕ := S.max' hS_ne
  have hj_max_mem :=
    (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc 1 d₀) j_max).mp
      (Finset.max'_mem S hS_ne)
  have hj_max_ge1 : 1 ≤ j_max := (Finset.mem_Icc.mp hj_max_mem.1).1
  obtain ⟨i_max, hi_max_lt, hc_max_ne⟩ := hj_max_mem.2
  have hm₁_ex : ∃ m₁ : chartOpens e₁, c₁ ![i_max, j_max] m₁ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hc_max_ne (DFunLike.ext _ _ h0)
  obtain ⟨m₁, hm₁_ne⟩ := hm₁_ex
  have hc_top : ∀ i k : ℕ, j_max < k → i + k ≤ d₀ → c₁ ![i, k] = 0 := by
    intro i k hk hik
    by_contra hne
    have hkS : k ∈ S :=
      (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc 1 d₀) k).mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, Finset.mem_range.mpr (by omega), hne⟩⟩
    exact absurd (Finset.le_max' S k hkS) (by omega)
  obtain ⟨V, hV, g, h, hm₁_ψ, hg_indep, hh_indep, hsol, hgh_nc, _, _, _, _⟩ :=
    solveStraightenedBallODE e₁ he₁ he₁_tgt d₀ c₁ hc₁_indep hj_max_ge1
      (by have := Finset.mem_range.mp hi_max_lt; omega) hm₁_ne hc_top
  let ψ := e₁.restrOpen V hV
  have hψ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M :=
    restrOpen_mem_maximalAtlas e₁ he₁ hV
  have hD_ψ : (restrictDiffOp (chartOpens ψ) D).1 (g * h) = 0 := by
    ext x
    obtain ⟨β, -, hβ⟩ :=
      (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 2) (c := x.1)).mem_iff.mp
        (ψ.open_source.mem_nhds x.2)
    have hF₁_cont : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞
        (fun y : chartOpens e₁ ↦
          (β y.1 : ℂ) *
            Function.extend Subtype.val (g * h : SmoothCFun 2 (chartOpens ψ)) 0 y.1) := by
      refine contMDiff_of_tsupport fun y hy ↦ ?_
      have hyψ : y.1 ∈ (chartOpens ψ : Set M) := by
        apply hβ
        have hsupp : Function.support
            (fun w : chartOpens e₁ ↦
              (β w.1 : ℂ) *
                Function.extend Subtype.val (g * h : SmoothCFun 2 (chartOpens ψ)) 0 w.1) ⊆
            {w : chartOpens e₁ | w.1 ∈ Function.support β} := by
          intro w hw
          change w.1 ∈ Function.support β
          rw [Function.mem_support] at hw ⊢
          intro h0
          exact hw (by simp [h0])
        have hcl := closure_mono hsupp hy
        dsimp only [tsupport]
        rw [mem_closure_iff] at hcl ⊢
        intro o ho hyo
        obtain ⟨w, hwo, hwβ⟩ :=
          hcl {w : chartOpens e₁ | w.1 ∈ o} (ho.preimage continuous_subtype_val) hyo
        exact ⟨w.1, hwo, hwβ⟩
      have hfc := extend_contMDiffOn_chart2 ψ (g * h)
      exact (Complex.ofRealCLM.contMDiff.contMDiffAt.comp y
        ((β.contMDiffAt.of_le (mod_cast le_top)).comp y contMDiff_subtype_val.contMDiffAt)).mul
        ((hfc.contMDiffAt ((chartOpens ψ).isOpen.mem_nhds hyψ)).comp y
          contMDiff_subtype_val.contMDiffAt)
    let F₁ : SmoothCFun 2 (chartOpens e₁) :=
      ⟨fun y : chartOpens e₁ ↦
        (β y.1 : ℂ) *
          Function.extend Subtype.val (g * h : SmoothCFun 2 (chartOpens ψ)) 0 y.1, hF₁_cont⟩
    obtain ⟨W, hW_eq, hWo, hxW⟩ := _root_.eventually_nhds_iff.mp
      (Filter.inter_mem β.eventuallyEq_one (ψ.open_source.mem_nhds x.2))
    have hrest_ev : (restrictChartFun e₁ hV F₁ : chartOpens ψ → ℂ) =ᶠ[𝓝 x] (g * h) := by
      have hnhds : {y : chartOpens ψ | y.1 ∈ W} ∈ 𝓝 x :=
        continuous_subtype_val.continuousAt.preimage_mem_nhds (hWo.mem_nhds hxW)
      filter_upwards [hnhds] with y hy
      rw [restrictChartFun_apply]
      change (β y.1 : ℂ) *
        Function.extend Subtype.val (g * h : SmoothCFun 2 (chartOpens ψ)) 0 y.1 = (g * h) y
      rw [show β y.1 = 1 from (hW_eq y.1 hy).1, Complex.ofReal_one, one_mul,
        Subtype.val_injective.extend_apply (g * h : SmoothCFun 2 (chartOpens ψ)) 0 y]
    have hsub₁ := diffOp_apply_eq_zero_of_eventuallyEq (restrictDiffOp (chartOpens ψ) D)
      (f := restrictChartFun e₁ hV F₁ - (g * h)) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    have hsub₂ := diffOp_apply_eq_zero_of_eventuallyEq
      (coordDiffOp ψ hψ d₀ (fun I ↦ restrictChartFun e₁ hV (c₁ I)))
      (f := restrictChartFun e₁ hV F₁ - (g * h)) (x := x) (by
        filter_upwards [hrest_ev] with y hy; simp [hy])
    rw [map_sub, ContMDiffMap.coe_sub, Pi.sub_apply, sub_eq_zero] at hsub₁ hsub₂
    dsimp only [ψ] at x hsub₁ hsub₂ ⊢
    rw [← hsub₁, restrictDiffOp_restrOpen_apply D e₁ hV F₁ x, hD_e₁,
      ← coordDiffOp_restrictChartFun e₁ he₁ hV d₀ c₁ F₁ x, hsub₂,
      DFunLike.congr_fun hsol x]
  exact ⟨m₁.1, ψ, hψ, g * h, hm₁_ψ, ⟨hD_ψ, 1, g, h, le_rfl, by decide, hg_indep, hh_indep, rfl⟩,
    hgh_nc⟩

/-- **Theorem 3 (Operator form, `main.tex`, lines 350–401).** Let `M` be a 2-dimensional
Hausdorff smooth manifold, `D ∈ DO(M)` be a differential operator, and `L ∈ DO(M)` be a non-zero
real-preserving first-order homogeneous simple symmetry operator of `D` which does not generate
`D`. Then there exist a point `m ∈ M` and a chart `(U, ψ)` around `m` admitting a non-constant
`ψ`-separated solution `f` of `(D|_U) f = 0`. -/
theorem theorem3_separation [T2Space M] [IsManifold (𝓡 2) ∞ M]
    (D L : DiffOp 2 M)
    (hL_hom : IsFirstOrderHomogeneous L)
    (hL_real : IsRealPreserving L)
    (hL_ne : L ≠ 0)
    (hL_symm : IsSimpleSymmetryOp D L)
    (hL_not_gen : ¬ GeneratesOp L D) :
    ∃ (m : M) (ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
      (_ : ψ ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
      (f : SmoothCFun 2 (chartOpens ψ)),
      m ∈ ψ.source ∧
      IsChartSeparatedSolution ψ (restrictDiffOp (chartOpens ψ) D) f ∧
      ∃ x y : chartOpens ψ, f x ≠ f y := by
  obtain ⟨X, rfl⟩ := exists_vectorFieldDiffOp_of_isFirstOrderHomogeneous hL_hom hL_real
  have hX_ne : X ≠ 0 := by
    intro hX0
    apply hL_ne
    ext u x
    rw [vectorFieldDiffOp_apply, hX0]
    simp
  exact theorem3_separation_of_vectorField D X hX_ne hL_symm hL_not_gen

/-- **Remark 2 to Theorem 3 (`main.tex`, lines 410–414).** In straightened coordinates `(x¹, x²)`
on a ball chart `e` where the coefficients `c I` of `coordDiffOp e he d c` do not `e`-depend on
`x¹`, if some coefficient `c ![i₀, j₀]` with `j₀ ≥ 2` and `i₀ + j₀ ≤ d` is non-vanishing at a point
`m₁`, then choosing a maximal non-vanishing `∂_{x²}`-degree `j_max ≥ j₀ ≥ 2` yields a nonempty open
subchart `ψ = e.restrOpen V hV` admitting a non-constant `ψ`-separated solution `f = g * h` of
`coordDiffOp ψ hψ d (c|_V) f = 0` where `g` does not depend on `x¹` (but depends on `x²`), `h`
does not depend on `x²` (but depends on `x¹`), and *both* factors `g(x²)` and `h(x¹)` are
non-constant. -/
theorem theorem3_remark2_nonconstant_factors [IsManifold (𝓡 2) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2)))
    (he : e ∈ IsManifold.maximalAtlas (𝓡 2) ∞ M)
    {z₀ : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (htgt : e.target = Metric.ball z₀ r)
    (d : ℕ) (c : (Fin 2 → ℕ) → SmoothCFun 2 (chartOpens e))
    (hc_indep : ∀ I : Fin 2 → ℕ, ∑ j, I j ≤ d → NotChartDependFirst e 1 (c I))
    {i₀ j₀ : ℕ} {m₁ : chartOpens e} (hj₀ : 2 ≤ j₀) (hij₀ : i₀ + j₀ ≤ d)
    (hm₁_ne : c ![i₀, j₀] m₁ ≠ 0) :
    ∃ (V : Set M) (hV : IsOpen V) (g h : SmoothCFun 2 (chartOpens (e.restrOpen V hV))),
      (e.restrOpen V hV).source.Nonempty ∧
      NotChartDependFirst (e.restrOpen V hV) 1 g ∧
      NotChartDependLast (e.restrOpen V hV) 1 h ∧
      IsChartSeparatedSolution (e.restrOpen V hV)
        (coordDiffOp (e.restrOpen V hV) (restrOpen_mem_maximalAtlas e he hV) d
          (fun I ↦ restrictChartFun e hV (c I))) (g * h) ∧
      (∃ x y : chartOpens (e.restrOpen V hV), (g * h) x ≠ (g * h) y) ∧
      (∃ x y : chartOpens (e.restrOpen V hV), g x ≠ g y) ∧
      ¬ NotChartDependLast (e.restrOpen V hV) 1 g ∧
      (∃ x y : chartOpens (e.restrOpen V hV), h x ≠ h y) ∧
      ¬ NotChartDependFirst (e.restrOpen V hV) 1 h := by
  let P_j : ℕ → Prop := fun k ↦ ∃ i ∈ Finset.range (d + 1 - k), c ![i, k] ≠ 0
  let S : Finset ℕ := @Finset.filter ℕ P_j (Classical.decPred P_j) (Finset.Icc j₀ d)
  have hj₀_mem : j₀ ∈ S := by
    refine (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc j₀ d) j₀).mpr ?_
    refine ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      ⟨i₀, Finset.mem_range.mpr (by omega), fun h0 ↦ hm₁_ne (by simp [h0])⟩⟩
  have hS_ne : S.Nonempty := ⟨j₀, hj₀_mem⟩
  let j_max : ℕ := S.max' hS_ne
  have hj₀_le_max : j₀ ≤ j_max := Finset.le_max' S j₀ hj₀_mem
  have hj_max_mem :=
    (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc j₀ d) j_max).mp
      (Finset.max'_mem S hS_ne)
  obtain ⟨i_max, hi_max_lt, hc_max_ne⟩ := hj_max_mem.2
  have hm₂_ex : ∃ m₂ : chartOpens e, c ![i_max, j_max] m₂ ≠ 0 := by
    by_contra h0
    push Not at h0
    exact hc_max_ne (DFunLike.ext _ _ h0)
  obtain ⟨m₂, hm₂_ne⟩ := hm₂_ex
  have hc_top : ∀ i k : ℕ, j_max < k → i + k ≤ d → c ![i, k] = 0 := by
    intro i k hk hik
    by_contra hne
    have hkS : k ∈ S :=
      (@Finset.mem_filter ℕ P_j (Classical.decPred P_j) (Finset.Icc j₀ d) k).mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, Finset.mem_range.mpr (by omega), hne⟩⟩
    exact absurd (Finset.le_max' S k hkS) (by omega)
  obtain ⟨V, hV, g, h, hm₂_ψ, hg_indep, hh_indep, hsol, hgh_nc, hh_nc, hh_dep0,
    hg_nc, hg_dep1⟩ :=
    solveStraightenedBallODE e he htgt d c hc_indep (by omega)
      (by have := Finset.mem_range.mp hi_max_lt; omega) hm₂_ne hc_top
  refine ⟨V, hV, g, h, ⟨m₂.1, hm₂_ψ⟩, hg_indep, hh_indep, ?_, hgh_nc,
    hg_nc (by omega), hg_dep1 (by omega), hh_nc, hh_dep0⟩
  exact ⟨hsol, 1, g, h, le_rfl, by decide, hg_indep, hh_indep, rfl⟩

end TheoremThree

end Papers.arxiv_2112_09945
