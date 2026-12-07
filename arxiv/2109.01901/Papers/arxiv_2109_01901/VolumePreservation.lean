module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siu A. Chin, Durward Cator, "The anatomy of
   Boris type solvers and the Lie operator formalism for deriving large time-step magnetic field
   integrators", arXiv:2109.01901 (v2), https://arxiv.org/abs/2109.01901, DOI:
   https://doi.org/10.1016/j.jcp.2022.111422. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import PaperLib.NumericalAnalysis.TimeIntegration.VolumePreserving
public import Papers.arxiv_2109_01901.LieOperator

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FinCases

/-!
# Phase-Space Measure and Volume Preservation for Lorentz Flows

Formalizes the volume-preservation theorems of Section 2 (Eqs. (2.7)–(2.14)) of Chin and
Cator (`arXiv:2109.01901v2`), proving both:
- exact Lebesgue `MeasurePreserving` on `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`
  for $\exp(\Delta t T)$, $\exp(\Delta t V_F)$, $\exp(\Delta t V_B^\phi)$, $\exp(\Delta t V_{BF})$,
  and any finite sequential composition;
- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) via `liftToCoords`
  on `(Fin 3 ⊕ Fin 3) → ℝ`.

## Main declarations
- `measurePreserving_flowT`, `measurePreserving_velShift`, `measurePreserving_flowVF`,
  `measurePreserving_flowVB`, `measurePreserving_flowVBF`, `measurePreserving_list_comp`
- `phaseSpaceEquiv`, `liftToCoords`, `liftToCoords_comp`
- `isVolumePreservingMap_flowT`, `isVolumePreservingMap_flowVF`,
  `isVolumePreservingMap_flowVB`, `isVolumePreservingMap_flowVBF`

## Source correspondence
- `ManyborRevisedFinal.tex`, Section 2, Eqs. (2.7)–(2.14).

## Formalization Notes
- None in this module.
-/

public section

namespace Papers.arxiv_2109_01901

open MeasureTheory Matrix
open scoped ENNReal Matrix EuclideanSpace RealInnerProductSpace

section MeasurePreservingFlows

/-- Exact Lebesgue measure preservation of the kinetic drift $\exp(\Delta t T)$ on phase space. -/
theorem measurePreserving_flowT (dt : ℝ) :
    MeasurePreserving (flowT dt) volume volume := by
  have hfn : flowT dt = fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (z.1 + dt • z.2, z.2) := funext (flowT_def dt)
  rw [hfn]
  have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (z.1 + dt • z.2, z.2)) :=
    (continuous_fst.add (continuous_snd.const_smul dt)).prodMk continuous_snd
  refine ⟨hcont.measurable, ?_⟩
  rw [Measure.volume_eq_prod]
  ext s hs
  rw [Measure.map_apply hcont.measurable hs,
    ← lintegral_indicator_one (hs.preimage hcont.measurable),
    ← lintegral_indicator_one hs,
    MeasureTheory.lintegral_prod_symm _
      (measurable_one.indicator (hs.preimage hcont.measurable)).aemeasurable,
    MeasureTheory.lintegral_prod_symm _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun v ↦ ?_
  have hshift := MeasureTheory.lintegral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (fun r ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, v)) (dt • v)
  refine (lintegral_congr fun r ↦ ?_).trans hshift
  simp only [Set.indicator, Pi.one_apply]
  rfl

/-- General fiberwise velocity translation $(\mathbf{r}, \mathbf{v}) \mapsto
(\mathbf{r}, \mathbf{v} + g(\mathbf{r}))$ preserves phase-space Lebesgue measure for any
measurable field $g$. -/
theorem measurePreserving_velShift
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hg : Measurable g) :
    MeasurePreserving (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (z.1, z.2 + g z.1)) volume volume := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      (z.1, z.2 + g z.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hg.comp measurable_fst))
  refine ⟨hmeas, ?_⟩
  rw [Measure.volume_eq_prod]
  ext s hs
  rw [Measure.map_apply hmeas hs,
    ← lintegral_indicator_one (hs.preimage hmeas),
    ← lintegral_indicator_one hs,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator (hs.preimage hmeas)).aemeasurable,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  have hshift := MeasureTheory.lintegral_add_right_eq_self
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (fun v ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, v)) (g r)
  refine (lintegral_congr fun v ↦ ?_).trans hshift
  simp only [Set.indicator, Pi.one_apply]
  rfl

/-- Exact Lebesgue measure preservation of $\exp(\Delta t V_F)$ on phase space. -/
theorem measurePreserving_flowVF
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (flowVF a dt) volume volume := by
  have hfn : flowVF a dt = fun z ↦ (z.1, z.2 + dt • a z.1) := funext (flowVF_def a dt)
  rw [hfn]
  exact measurePreserving_velShift (ha.const_smul dt)

private lemma measurable_vBGen {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hω : Measurable ω) (hb_meas : Measurable bHat) (hϕ : Measurable ϕ) (dt : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      vBGen ω bHat ϕ z.1 z.2 dt) := by
  have hfn : (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      vBGen ω bHat ϕ z.1 z.2 dt) = fun z ↦ z.2 + Real.sin (ϕ (ω z.1 * dt)) • cross3 (bHat z.1) z.2 +
        (1 - Real.cos (ϕ (ω z.1 * dt))) • cross3 (bHat z.1) (cross3 (bHat z.1) z.2) := by
    funext z; rw [vBGen_def, rotVec_def]
  rw [hfn]
  have hθ : Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      ϕ (ω z.1 * dt)) := hϕ.comp ((hω.comp measurable_fst).mul_const dt)
  have hcross1 : Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 (bHat z.1) z.2) :=
    continuous_cross3.measurable.comp ((hb_meas.comp measurable_fst).prodMk measurable_snd)
  have hcross2 : Measurable (fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
      cross3 (bHat z.1) (cross3 (bHat z.1) z.2)) :=
    continuous_cross3.measurable.comp ((hb_meas.comp measurable_fst).prodMk hcross1)
  exact (measurable_snd.add ((Real.continuous_sin.measurable.comp hθ).smul hcross1)).add
    ((measurable_const.sub (Real.continuous_cos.measurable.comp hθ)).smul hcross2)

/-- Exact Lebesgue measure preservation of $\exp(\Delta t V_B^\phi)$ on phase space for any
measurable unit field $\hat{\mathbf{B}}$ and angle function $\phi$. -/
theorem measurePreserving_flowVB {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (hϕ : Measurable ϕ) (dt : ℝ) :
    MeasurePreserving (flowVB ω bHat ϕ dt) volume volume := by
  have hfn : flowVB ω bHat ϕ dt = fun z ↦ (z.1, vBGen ω bHat ϕ z.1 z.2 dt) :=
    funext (flowVB_def ω bHat ϕ dt)
  have hmeas : Measurable (flowVB ω bHat ϕ dt) := by
    rw [hfn]; exact measurable_fst.prodMk (measurable_vBGen hω hb_meas hϕ dt)
  refine ⟨hmeas, ?_⟩
  rw [Measure.volume_eq_prod]
  ext s hs
  rw [Measure.map_apply hmeas hs,
    ← lintegral_indicator_one (hs.preimage hmeas),
    ← lintegral_indicator_one hs,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator (hs.preimage hmeas)).aemeasurable,
    MeasureTheory.lintegral_prod _ (measurable_one.indicator hs).aemeasurable]
  refine lintegral_congr fun r ↦ ?_
  let R := rotVecIso (hb r) (ϕ (ω r * dt))
  have hmp : MeasurePreserving R volume volume := R.measurePreserving
  have hsub : (fun v ↦ (flowVB ω bHat ϕ dt ⁻¹' s).indicator
      (fun _ ↦ (1 : ℝ≥0∞)) (r, v)) =
      fun v ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, R v) := by
    funext v
    classical
    dsimp only [R]
    rw [hfn, rotVecIso_apply]
    change (if (r, vBGen ω bHat ϕ r v dt) ∈ s then 1 else 0) =
      if (r, rotVec (bHat r) (ϕ (ω r * dt)) v) ∈ s then 1 else 0
    rw [vBGen_def]
  have hl : ∫⁻ v, (flowVB ω bHat ϕ dt ⁻¹' s).indicator 1 (r, v) ∂volume =
      ∫⁻ v, (flowVB ω bHat ϕ dt ⁻¹' s).indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, v) ∂volume := rfl
  have hr : ∫⁻ v, s.indicator 1 (r, v) ∂volume =
      ∫⁻ v, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, v) ∂volume := rfl
  rw [hl, hr, hsub]
  exact hmp.lintegral_comp_emb R.toHomeomorph.measurableEmbedding
    (fun w ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r, w))

/-- Exact Lebesgue measure preservation of $\exp(\Delta t V_{BF})$ on phase space. -/
theorem measurePreserving_flowVBF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Measurable ω) (hb_meas : Measurable bHat)
    (ha : Measurable a) (dt : ℝ) :
    MeasurePreserving (flowVBF ω bHat a dt) volume volume := by
  have hvF_meas : Measurable (fun r ↦ vF ω bHat a r dt) := by
    have hfn : (fun r ↦ vF ω bHat a r dt) = fun r ↦
        dt • a r + ((1 - Real.cos (ω r * dt)) / ω r) • cross3 (bHat r) (a r) +
          (dt * (1 - Real.sin (ω r * dt) / (ω r * dt))) •
            cross3 (bHat r) (cross3 (bHat r) (a r)) := funext (vF_def ω bHat a · dt)
    rw [hfn]
    have hθ : Measurable (fun r ↦ ω r * dt) := hω.mul_const dt
    have hca : Measurable (fun r ↦ cross3 (bHat r) (a r)) :=
      continuous_cross3.measurable.comp (hb_meas.prodMk ha)
    have hcca : Measurable (fun r ↦ cross3 (bHat r) (cross3 (bHat r) (a r))) :=
      continuous_cross3.measurable.comp (hb_meas.prodMk hca)
    exact ((ha.const_smul dt).add
      (((measurable_const.sub (Real.continuous_cos.measurable.comp hθ)).div hω).smul hca)).add
      ((measurable_const.mul (measurable_const.sub
        ((Real.continuous_sin.measurable.comp hθ).div hθ))).smul hcca)
  have hcomp : flowVBF ω bHat a dt =
      (fun z ↦ (z.1, z.2 + vF ω bHat a z.1 dt)) ∘ flowVB ω bHat id dt := by
    funext z; rw [Function.comp_apply, flowVBF_def, flowVB_def, vB_def, vBGen_def, id]
  rw [hcomp]
  exact (measurePreserving_velShift hvF_meas).comp
    (measurePreserving_flowVB hb hω hb_meas measurable_id dt)

/-- Any finite sequential product of measure-preserving steps preserves phase-space volume
(Eqs. (2.9), (2.10), (2.12)). -/
theorem measurePreserving_list_comp
    (L : List (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)))
    (hL : ∀ Φ ∈ L, MeasurePreserving Φ volume volume) :
    MeasurePreserving (L.foldr Function.comp id) volume volume := by
  induction L with
  | nil => exact MeasurePreserving.id volume
  | cons Φ tl ih =>
    exact (hL Φ List.mem_cons_self).comp (ih fun Ψ hΨ ↦ hL Ψ (List.mem_cons_of_mem Φ hΨ))

end MeasurePreservingFlows

section CoordinateJacobianVolume

/-- Coordinate equivalence between phase space `EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`
and `(Fin 3 ⊕ Fin 3) → ℝ`, connecting to `NumericalAnalysis.IsVolumePreservingMap`. -/
@[nolint defsWithUnderscore]
noncomputable def phaseSpaceEquiv :
    (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ≃L[ℝ] ((Fin 3 ⊕ Fin 3) → ℝ) where
  toFun z := Sum.elim z.1.ofLp z.2.ofLp
  invFun f := ((EuclideanSpace.equiv (Fin 3) ℝ).symm (f ∘ Sum.inl),
    (EuclideanSpace.equiv (Fin 3) ℝ).symm (f ∘ Sum.inr))
  map_add' x y := by ext (i | i) <;> rfl
  map_smul' c x := by ext (i | i) <;> rfl
  left_inv z := by ext <;> rfl
  right_inv f := by ext (i | i) <;> rfl
  continuous_toFun := continuous_pi fun k ↦ by
    cases k with
    | inl i => exact (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).continuous.comp continuous_fst
    | inr i => exact (EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℝ) i).continuous.comp continuous_snd
  continuous_invFun :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ continuous_apply _)).prodMk
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ continuous_apply _))

@[simp] theorem phaseSpaceEquiv_apply (z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    phaseSpaceEquiv z = Sum.elim z.1.ofLp z.2.ofLp := by
  rw [phaseSpaceEquiv]; rfl

@[simp] theorem phaseSpaceEquiv_symm_apply (f : (Fin 3 ⊕ Fin 3) → ℝ) :
    phaseSpaceEquiv.symm f =
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm (f ∘ Sum.inl),
        (EuclideanSpace.equiv (Fin 3) ℝ).symm (f ∘ Sum.inr)) := by
  rw [phaseSpaceEquiv]; rfl

/-- Coordinate lift of a phase-space map to `(Fin 3 ⊕ Fin 3) → ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def liftToCoords (Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    ((Fin 3 ⊕ Fin 3) → ℝ) → ((Fin 3 ⊕ Fin 3) → ℝ) :=
  phaseSpaceEquiv ∘ Φ ∘ phaseSpaceEquiv.symm

theorem liftToCoords_def (Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    liftToCoords Φ = phaseSpaceEquiv ∘ Φ ∘ phaseSpaceEquiv.symm := by
  rw [liftToCoords]

theorem liftToCoords_comp (Ψ Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    liftToCoords (Ψ ∘ Φ) = liftToCoords Ψ ∘ liftToCoords Φ := by
  ext f k
  simp [liftToCoords_def, Function.comp_apply]

private lemma block_lower_unit_det {n : Type*} [Fintype n] [DecidableEq n]
    (C D : Matrix n n ℝ) (hD : D.det = 1) :
    (Matrix.fromBlocks (1 : Matrix n n ℝ) 0 C D).det = 1 := by
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, hD]

private lemma sum_inl_proj_diff {m n : Type*} :
    Differentiable ℝ (fun f : (m ⊕ n) → ℝ ↦ f ∘ Sum.inl) := by
  let L : ((m ⊕ n) → ℝ) →L[ℝ] (m → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl i)
  exact L.differentiable

private lemma sum_inr_proj_diff {m n : Type*} :
    Differentiable ℝ (fun f : (m ⊕ n) → ℝ ↦ f ∘ Sum.inr) := by
  let L : ((m ⊕ n) → ℝ) →L[ℝ] (n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)
  exact L.differentiable

private lemma velShift_jacobian_det
    {g : (Fin 3 → ℝ) → (Fin 3 → ℝ)} (hg : Differentiable ℝ g) :
    NumericalAnalysis.IsVolumePreservingMap
      (NumericalAnalysis.partitionedVectorField id (fun x₁ x₂ ↦ x₂ + g x₁)) := by
  let v : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x₁ x₂ ↦ x₂ + g x₁
  have hv : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) :=
    sum_inr_proj_diff.add (hg.comp sum_inl_proj_diff)
  refine ⟨NumericalAnalysis.differentiable_partitionedVectorField differentiable_id hv, fun y ↦ ?_⟩
  rw [NumericalAnalysis.jacobianMatrix_partitionedVectorField_eq_fromBlocks
    (differentiable_id (y ∘ Sum.inl)) (hv y)]
  have h1 : NumericalAnalysis.jacobianMatrix (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y ∘ Sum.inl) = 1 :=
    NumericalAnalysis.jacobianMatrix_id _
  have h2 : NumericalAnalysis.partialJacobian2 v (y ∘ Sum.inl) (y ∘ Sum.inr) = 1 := by
    rw [NumericalAnalysis.partialJacobian2_def]
    have hfd : HasFDerivAt (v (y ∘ Sum.inl)) (ContinuousLinearMap.id ℝ (Fin 3 → ℝ))
        (y ∘ Sum.inr) := by
      simpa [v] using (hasFDerivAt_id (y ∘ Sum.inr)).add
        (hasFDerivAt_const (𝕜 := ℝ) (g (y ∘ Sum.inl)) (y ∘ Sum.inr))
    rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt hfd]
    exact LinearMap.toMatrix'_id
  rw [h1, h2, block_lower_unit_det _ _ Matrix.det_one]

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for
$\exp(\Delta t T)$. -/
theorem isVolumePreservingMap_flowT (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowT dt)) := by
  let L : ((Fin 3 ⊕ Fin 3) → ℝ) →L[ℝ] ((Fin 3 ⊕ Fin 3) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦ match k with
      | Sum.inl i =>
          ContinuousLinearMap.proj (R := ℝ) (Sum.inl i) +
            dt • ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)
      | Sum.inr i => ContinuousLinearMap.proj (R := ℝ) (Sum.inr i)
  have hfun : liftToCoords (flowT dt) = L := by
    ext f (i | i) <;> simp [liftToCoords_def, L]
  rw [hfun]
  refine ⟨L.differentiable, fun y ↦ ?_⟩
  rw [NumericalAnalysis.jacobianMatrix_of_hasFDerivAt L.hasFDerivAt]
  have hmat : LinearMap.toMatrix' L.toLinearMap =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) (dt • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        0 (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix'_apply, L, Pi.single_apply, Matrix.one_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for
$\exp(\Delta t V_F)$ whenever $\mathbf{a}$ is differentiable. -/
theorem isVolumePreservingMap_flowVF
    {a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (ha : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowVF a dt)) := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    dt • (a ((EuclideanSpace.equiv (Fin 3) ℝ).symm x)).ofLp
  have hg : Differentiable ℝ g :=
    ((EuclideanSpace.equiv (Fin 3) ℝ).differentiable.comp
      (ha.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable)).const_smul dt
  have hpart : liftToCoords (flowVF a dt) =
      NumericalAnalysis.partitionedVectorField id (fun x₁ x₂ ↦ x₂ + g x₁) := by
    ext f (i | i) <;> simp [liftToCoords_def, NumericalAnalysis.partitionedVectorField_inl,
      NumericalAnalysis.partitionedVectorField_inr, g]
  rw [hpart]
  exact velShift_jacobian_det hg

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for
$\exp(\Delta t V_B^\phi)$ whenever $\omega, \hat{\mathbf{B}}, \phi$ are differentiable and
$\|\hat{\mathbf{B}}(\mathbf{r})\| = 1$. -/
theorem isVolumePreservingMap_flowVB {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {ϕ : ℝ → ℝ}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hb_diff : Differentiable ℝ bHat)
    (hϕ : Differentiable ℝ ϕ) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowVB ω bHat ϕ dt)) := by
  let R : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x₁ ↦
    let r := (EuclideanSpace.equiv (Fin 3) ℝ).symm x₁
    NormedSpace.exp (ϕ (ω r * dt) • crossMat (bHat r))
  let v : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x₁ x₂ ↦ R x₁ *ᵥ x₂
  have hpart : liftToCoords (flowVB ω bHat ϕ dt) =
      NumericalAnalysis.partitionedVectorField id v := by
    ext f (i | i)
    · simp [liftToCoords_def, NumericalAnalysis.partitionedVectorField_inl]
    · simp only [liftToCoords_def, Function.comp_apply, phaseSpaceEquiv_symm_apply,
        flowVB_apply, phaseSpaceEquiv_apply, Sum.elim_inr,
        NumericalAnalysis.partitionedVectorField_inr, vBGen_def, v, R]
      rw [rotVec_eq_exp_mulVec (hb _) _ _]
      rfl
  have hv : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
    have hveq : (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦ v (z ∘ Sum.inl) (z ∘ Sum.inr)) = fun z ↦
        let r := (EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)
        let w := (EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inr)
        let θ := ϕ (ω r * dt)
        (w + Real.sin θ • cross3 (bHat r) w +
          (1 - Real.cos θ) • cross3 (bHat r) (cross3 (bHat r) w)).ofLp := by
      ext z i
      have hrv := congrFun (congrArg WithLp.ofLp
        (rotVec_eq_exp_mulVec (hb ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)))
          (ϕ (ω ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)) * dt))
          ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inr)))) i
      simpa [v, R, rotVec_def] using hrv.symm
    rw [hveq]
    have hr : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp sum_inl_proj_diff
    have hw : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inr)) :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable.comp sum_inr_proj_diff
    have hθ : Differentiable ℝ (fun z : (Fin 3 ⊕ Fin 3) → ℝ ↦
        ϕ (ω ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)) * dt)) :=
      hϕ.comp ((hω.comp hr).mul_const dt)
    have hcb : Differentiable ℝ (fun z ↦
        bHat ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl))) :=
      hb_diff.comp hr
    have hc1 : Differentiable ℝ (fun z ↦ cross3 (bHat ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (z ∘ Sum.inl))) ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inr))) :=
      differentiable_cross3.comp (hcb.prodMk hw)
    have hc2 : Differentiable ℝ (fun z ↦ cross3 (bHat ((EuclideanSpace.equiv (Fin 3) ℝ).symm
        (z ∘ Sum.inl))) (cross3 (bHat ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inl)))
        ((EuclideanSpace.equiv (Fin 3) ℝ).symm (z ∘ Sum.inr)))) :=
      differentiable_cross3.comp (hcb.prodMk hc1)
    exact (EuclideanSpace.equiv (Fin 3) ℝ).differentiable.comp
      ((hw.add ((Real.differentiable_sin.comp hθ).smul hc1)).add
        (((differentiable_const (1 : ℝ)).sub (Real.differentiable_cos.comp hθ)).smul hc2))
  rw [hpart]
  refine ⟨NumericalAnalysis.differentiable_partitionedVectorField differentiable_id hv, fun y ↦ ?_⟩
  rw [NumericalAnalysis.jacobianMatrix_partitionedVectorField_eq_fromBlocks
    (differentiable_id (y ∘ Sum.inl)) (hv y)]
  have h1 : NumericalAnalysis.jacobianMatrix (id : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (y ∘ Sum.inl) = 1 :=
    NumericalAnalysis.jacobianMatrix_id _
  have h2 : NumericalAnalysis.partialJacobian2 v (y ∘ Sum.inl) (y ∘ Sum.inr) =
      R (y ∘ Sum.inl) := by
    rw [NumericalAnalysis.partialJacobian2_def]
    exact NumericalAnalysis.jacobianMatrix_mulVec_map (R (y ∘ Sum.inl)) (y ∘ Sum.inr)
  have hdetR : (R (y ∘ Sum.inl)).det = 1 :=
    (Matrix.mem_specialOrthogonalGroup_iff.mp (exp_smul_crossMat_mem_SO3 _ _)).2
  rw [h1, h2, block_lower_unit_det _ _ hdetR]

/-- Jacobian determinant $= 1$ (`NumericalAnalysis.IsVolumePreservingMap`) for
$\exp(\Delta t V_{BF})$ whenever $\omega, \hat{\mathbf{B}}, \mathbf{a}$ are differentiable,
$\|\hat{\mathbf{B}}(\mathbf{r})\| = 1$, and $\omega(\mathbf{r}) \neq 0$. -/
theorem isVolumePreservingMap_flowVBF {ω : EuclideanSpace ℝ (Fin 3) → ℝ}
    {bHat a : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hb : ∀ r, ‖bHat r‖ = 1) (hω : Differentiable ℝ ω) (hω_ne : ∀ r, ω r ≠ 0)
    (hb_diff : Differentiable ℝ bHat) (ha_diff : Differentiable ℝ a) (dt : ℝ) :
    NumericalAnalysis.IsVolumePreservingMap (liftToCoords (flowVBF ω bHat a dt)) := by
  let g : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦
    (vF ω bHat a ((EuclideanSpace.equiv (Fin 3) ℝ).symm x) dt).ofLp
  have hcomp : liftToCoords (flowVBF ω bHat a dt) =
      (NumericalAnalysis.partitionedVectorField id (fun x₁ x₂ ↦ x₂ + g x₁)) ∘
        liftToCoords (flowVB ω bHat id dt) := by
    ext f (i | i)
    · simp [liftToCoords_def, NumericalAnalysis.partitionedVectorField_inl]
    · simp [liftToCoords_def, NumericalAnalysis.partitionedVectorField_inr, vB_def, vBGen_def, g]
  have hvF_diff : Differentiable ℝ (fun r ↦ vF ω bHat a r dt) := by
    have hfn : (fun r ↦ vF ω bHat a r dt) = fun r ↦
        dt • parComp (bHat r) (a r) +
          (ω r)⁻¹ • ((1 - Real.cos (ω r * dt)) • cross3 (bHat r) (perpComp (bHat r) (a r)) +
            Real.sin (ω r * dt) • perpComp (bHat r) (a r)) := by
      funext r; rw [vF_eq_par_perp (hb r) (hω_ne r) dt, one_div]
    rw [hfn]
    have hpar : Differentiable ℝ (fun r ↦ parComp (bHat r) (a r)) := by
      have hp : (fun r ↦ parComp (bHat r) (a r)) = fun r ↦ ⟪bHat r, a r⟫ • bHat r := by
        funext r; rw [parComp_def]
      rw [hp]
      exact (hb_diff.inner ℝ ha_diff).smul hb_diff
    have hperp : Differentiable ℝ (fun r ↦ perpComp (bHat r) (a r)) := by
      have hp : (fun r ↦ perpComp (bHat r) (a r)) = fun r ↦ a r - parComp (bHat r) (a r) := by
        funext r; rw [perpComp_def]
      rw [hp]
      exact ha_diff.sub hpar
    have hθ : Differentiable ℝ (fun r ↦ ω r * dt) := hω.mul_const dt
    have hinv : Differentiable ℝ (fun r ↦ (ω r)⁻¹) := hω.inv hω_ne
    have hca : Differentiable ℝ (fun r ↦ cross3 (bHat r) (perpComp (bHat r) (a r))) :=
      differentiable_cross3.comp (hb_diff.prodMk hperp)
    exact (hpar.const_smul dt).add
      (hinv.smul (((((differentiable_const (1 : ℝ)).sub
        (Real.differentiable_cos.comp hθ)).smul hca)).add
        ((Real.differentiable_sin.comp hθ).smul hperp)))
  have hg : Differentiable ℝ g :=
    (EuclideanSpace.equiv (Fin 3) ℝ).differentiable.comp
      (hvF_diff.comp (EuclideanSpace.equiv (Fin 3) ℝ).symm.differentiable)
  rw [hcomp]
  exact (velShift_jacobian_det hg).comp
    (isVolumePreservingMap_flowVB hb hω hb_diff differentiable_id dt)

end CoordinateJacobianVolume

end Papers.arxiv_2109_01901
