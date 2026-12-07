module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masanari Kimura, Hideitsu Hino,
   "$\alpha$-Geodesical Skew Divergence", arXiv:2103.17060 (v4),
   https://arxiv.org/abs/2103.17060, DOI: https://doi.org/10.3390/e23050528. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_17060.InformationGeometryModels
public import PaperLib.Geometry.AffineDifferentialGeometry.StatisticalConnection

import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Smooth Categorical Fisher–Rao Statistical Manifold

Smooth differential-geometric realization of the categorical exponential family
`categoricalExpFamily n` on `EuclideanSpace ℝ (Fin n)` using
`TauCeti.Manifold.ContMDiffNondegenerateMetric`, together with its Amari–Chentsov cubic form,
$\alpha$-connection family (`alphaConnection`), Levi-Civita connection at $\alpha = 0$, and
explicit nonvanishing cubic-form witness on `Fin 3` ($n = 2$).

## Main declarations

- `Papers.arxiv_2103_17060.catProb`: softmax category probability $q_r(\theta) =
  e^{\theta_r} / (1 + \sum_a e^{\theta_a})$ on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2103_17060.categoricalExpFisherForm`: fiberwise Fisher–Rao bilinear form on
  `TangentSpace (𝓡 n) θ`.
- `Papers.arxiv_2103_17060.categoricalExpFisherMetric`: smooth `ContMDiffNondegenerateMetric`
  on `EuclideanSpace ℝ (Fin n)` agreeing with `fisherMetricBilin`.
- `Papers.arxiv_2103_17060.cubicForm_categoricalExpFisherMetric_flat_apply`: explicit formula for
  the Amari–Chentsov cubic form as the centered third cumulant tensor.
- `isStatisticalConnection_categoricalExpFisherMetric_flat`,
  `isStatisticalConnection_categoricalExpFisherMetric_alphaConnection`,
  `isLeviCivitaConnection_categoricalExpFisherMetric_alphaConnection_zero` (in
  `Papers.arxiv_2103_17060`): Codazzi statistical-connection properties of the flat and
  $\alpha$-connections.
- `Papers.arxiv_2103_17060.cubicForm_categoricalExpFisherMetric_flat_ne_zero`: witness that the
  cubic form is nonzero on `Fin 3` ($n = 2$), separating the $e$-, Levi-Civita, and
  $m$-connections.

## Source correspondence

- `preprint.tex` lines 248–386: Fisher-Riemannian statistical manifold, $\nabla^{(\alpha)}$
  connections, and the Levi-Civita connection at $\alpha = 0$, realized on the concrete
  categorical exponential family.
-/

public section

open MeasureTheory InformationTheory Real Set Filter
open scoped ENNReal NNReal Topology Matrix InnerProductSpace ContDiff Manifold
open TauCeti.Manifold Bundle FiberBundle VectorField
open scoped TauCeti.Manifold.ContMDiffNondegenerateMetric

namespace Papers.arxiv_2103_17060

section CategoricalFisherManifold

/-- Softmax category probability $q_r(\theta) = e^{\theta_r} / (1 + \sum_a e^{\theta_a})$ on
`EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def catProb (n : ℕ) (r : Fin n) (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (θ r) / (1 + ∑ a : Fin n, Real.exp (θ a))

theorem catProb_def (n : ℕ) (r : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    catProb n r θ = Real.exp (θ r) / (1 + ∑ a : Fin n, Real.exp (θ a)) := by
  rw [catProb]

private theorem catProb_contDiff (n : ℕ) (r : Fin n) : ContDiff ℝ ∞ (catProb n r) := by
  have hZ : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦ 1 + ∑ a : Fin n, Real.exp (θ a)) :=
    contDiff_const.add (ContDiff.sum fun a _ ↦
      Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff)
  exact (Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) r).contDiff).div hZ fun θ ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)).ne'

private theorem catProb_hasFDerivAt (n : ℕ) (r : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (catProb n r)
      (catProb n r θ • EuclideanSpace.proj (𝕜 := ℝ) r -
        catProb n r θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a) θ := by
  let Z : EuclideanSpace ℝ (Fin n) → ℝ := fun τ ↦ 1 + ∑ a : Fin n, Real.exp (τ a)
  have hZpos : 0 < Z θ := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hexp (a : Fin n) : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin n) ↦ Real.exp (τ a))
      (Real.exp (θ a) • EuclideanSpace.proj (𝕜 := ℝ) a) θ :=
    (HasDerivAt.comp_hasFDerivAt θ (Real.hasDerivAt_exp (θ a))
      (EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt).congr_of_eventuallyEq
      (.of_forall fun τ ↦ by simp [EuclideanSpace.coe_proj])
  have hden : HasFDerivAt Z (∑ a : Fin n, Real.exp (θ a) • EuclideanSpace.proj (𝕜 := ℝ) a) θ :=
    (HasFDerivAt.fun_sum fun a _ ↦ hexp a).const_add 1
  have hinv : HasFDerivAt (fun τ : EuclideanSpace ℝ (Fin n) ↦ (Z τ)⁻¹)
      (-(Z θ ^ 2)⁻¹ • ∑ a : Fin n, Real.exp (θ a) • EuclideanSpace.proj (𝕜 := ℝ) a) θ :=
    (hasDerivAt_inv hZpos.ne').comp_hasFDerivAt θ hden
  refine (((hexp r).mul hinv).congr_of_eventuallyEq (.of_forall fun τ ↦ by
    simp [catProb, Z, div_eq_mul_inv])).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, sum_apply, smul_eq_mul,
    EuclideanSpace.coe_proj, catProb]
  change Real.exp (θ r) * (-(Z θ ^ 2)⁻¹ * ∑ a : Fin n, Real.exp (θ a) * v a) +
      (Z θ)⁻¹ * (Real.exp (θ r) * v r) =
    Real.exp (θ r) / Z θ * v r - Real.exp (θ r) / Z θ * ∑ a : Fin n, Real.exp (θ a) / Z θ * v a
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hZpos.ne']
  ring

/-- Fiberwise Fisher–Rao bilinear form on `TangentSpace (𝓡 n) θ` for `categoricalExpFamily n`. -/
@[nolint defsWithUnderscore]
noncomputable def categoricalExpFisherForm (n : ℕ) (θ : EuclideanSpace ℝ (Fin n)) :
    TangentSpace (𝓡 n) θ →L[ℝ] TangentSpace (𝓡 n) θ →L[ℝ] ℝ :=
  (∑ r : Fin n, catProb n r θ •
      ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) -
    (∑ r : Fin n, ∑ s : Fin n, (catProb n r θ * catProb n s θ) •
      ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)))

theorem categoricalExpFisherForm_apply (n : ℕ) (θ : EuclideanSpace ℝ (Fin n))
    (u v : TangentSpace (𝓡 n) θ) :
    categoricalExpFisherForm n θ u v =
      (∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ u r *
          tangentSpaceCastModel (𝓡 n) θ v r) -
        (∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ u r) *
          (∑ s : Fin n, catProb n s θ * tangentSpaceCastModel (𝓡 n) θ v s) := by
  let u' := tangentSpaceCastModel (𝓡 n) θ u
  let v' := tangentSpaceCastModel (𝓡 n) θ v
  change ((∑ r : Fin n, catProb n r θ •
      ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ))) -
    (∑ r : Fin n, ∑ s : Fin n, (catProb n r θ * catProb n s θ) •
      ((EuclideanSpace.proj r : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).smulRight
        (EuclideanSpace.proj s : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)))) u' v' = _
  simp only [sub_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  congr 1
  · exact Finset.sum_congr rfl fun r _ ↦ by ring
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring

private theorem categoricalExpFisherForm_eq_fisherMetricBilin (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) θ) :
    categoricalExpFisherForm n θ u v =
      (categoricalExpFamily n).toParametric.fisherMetricBilin (fun r ↦ θ r)
        (fun r ↦ tangentSpaceCastModel (𝓡 n) θ u r)
        (fun r ↦ tangentSpaceCastModel (𝓡 n) θ v r) := by
  let u' (r : Fin n) := tangentSpaceCastModel (𝓡 n) θ u r
  let v' (r : Fin n) := tangentSpaceCastModel (𝓡 n) θ v r
  let Z : ℝ := 1 + ∑ a : Fin n, Real.exp (θ a)
  have hZ : 0 < Z := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
  have hcomp (i j : Fin n) :
      (categoricalExpFamily n).toParametric.fisherMetricComp (fun r ↦ θ r) i j =
        (if i = j then catProb n i θ else 0) - catProb n i θ * catProb n j θ := by
    rw [ParametricDensityFamily.fisherMetricComp_def]
    simp_rw [(categoricalExpFamily n).toParametric_density (by simp : (fun r ↦ θ r) ∈ _),
      categoricalExpFamily_coordPartial_logLikelihood]
    rw [integral_count, Fin.sum_univ_succ]
    have hd0 : (categoricalExpFamily n).densityFun (fun r ↦ θ r) 0 = Z⁻¹ := by
      rw [categoricalExpFamily_densityFun]
      simp [Real.exp_neg, Real.exp_log hZ, Z]
    have hds (s : Fin n) : (categoricalExpFamily n).densityFun (fun r ↦ θ r) s.succ =
        catProb n s θ := by
      rw [categoricalExpFamily_densityFun]
      simp [Real.exp_sub, Real.exp_log hZ, catProb, Z]
    have hne0 (a : Fin n) : ((0 : Fin (n + 1)) = a.succ) ↔ False :=
      ⟨fun h ↦ Fin.succ_ne_zero a h.symm, False.elim⟩
    have hq_eq (a : Fin n) : catProb n a θ = Real.exp (θ a) / Z := rfl
    have hZ_eq : 1 + ∑ a : Fin n, Real.exp (θ a) = Z := rfl
    simp only [hd0, hds, hne0, ite_false, zero_sub, Fin.succ_inj, hq_eq, hZ_eq]
    calc Z⁻¹ * -(Real.exp (θ i) / Z) * -(Real.exp (θ j) / Z) +
          ∑ x : Fin n, (Real.exp (θ x) / Z *
            ((if x = i then 1 else 0) - Real.exp (θ i) / Z) *
            ((if x = j then 1 else 0) - Real.exp (θ j) / Z))
      _ = (Z⁻¹ + ∑ x : Fin n, Real.exp (θ x) / Z) * (Real.exp (θ i) / Z * (Real.exp (θ j) / Z)) -
            (∑ x : Fin n, Real.exp (θ x) / Z * (if x = i then 1 else 0)) * (Real.exp (θ j) / Z) -
            (Real.exp (θ i) / Z) * (∑ x : Fin n, Real.exp (θ x) / Z * (if x = j then 1 else 0)) +
            ∑ x : Fin n, Real.exp (θ x) / Z *
              ((if x = i then (1 : ℝ) else 0) * (if x = j then 1 else 0)) := by
          have hsum1 : ∑ x : Fin n, (Real.exp (θ x) / Z *
              ((if x = i then 1 else 0) - Real.exp (θ i) / Z) *
              ((if x = j then 1 else 0) - Real.exp (θ j) / Z)) =
            (∑ x : Fin n, Real.exp (θ x) / Z) *
                (Real.exp (θ i) / Z * (Real.exp (θ j) / Z)) -
              (∑ x : Fin n, Real.exp (θ x) / Z * (if x = i then 1 else 0)) *
                (Real.exp (θ j) / Z) -
              (Real.exp (θ i) / Z) *
                (∑ x : Fin n, Real.exp (θ x) / Z * (if x = j then 1 else 0)) +
              ∑ x : Fin n, Real.exp (θ x) / Z *
                ((if x = i then (1 : ℝ) else 0) * (if x = j then 1 else 0)) := by
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ ↦ by ring
          rw [hsum1]; ring
      _ = 1 * (Real.exp (θ i) / Z * (Real.exp (θ j) / Z)) -
            (Real.exp (θ i) / Z) * (Real.exp (θ j) / Z) -
            (Real.exp (θ i) / Z) * (Real.exp (θ j) / Z) +
            (if i = j then Real.exp (θ i) / Z else 0) := by
          have h1 : Z⁻¹ + ∑ x : Fin n, Real.exp (θ x) / Z = 1 := by
            simp only [← Finset.sum_div]; field_simp [hZ.ne']; rfl
          have hi : ∑ x : Fin n, Real.exp (θ x) / Z * (if x = i then 1 else 0) =
              Real.exp (θ i) / Z := by simp
          have hj : ∑ x : Fin n, Real.exp (θ x) / Z * (if x = j then 1 else 0) =
              Real.exp (θ j) / Z := by simp
          have hij : (∑ x : Fin n, Real.exp (θ x) / Z *
              ((if x = i then (1 : ℝ) else 0) * (if x = j then 1 else 0))) =
              if i = j then Real.exp (θ i) / Z else 0 := by
            by_cases h : i = j
            · subst h; simp
            · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
              refine Finset.sum_eq_zero fun x _ ↦ ?_
              by_cases hxi : x = i
              · subst hxi; simp [h]
              · simp [hxi]
          rw [h1, hi, hj, hij]
      _ = (if i = j then Real.exp (θ i) / Z else 0) -
            Real.exp (θ i) / Z * (Real.exp (θ j) / Z) := by ring
  rw [categoricalExpFisherForm_apply, ParametricDensityFamily.fisherMetricBilin_def]
  simp_rw [hcomp, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring

private theorem contMDiff_categoricalExpFisherForm (n : ℕ) :
    ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun θ : EuclideanSpace ℝ (Fin n) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (E := fun y : EuclideanSpace ℝ (Fin n) ↦
            TangentSpace (𝓡 n) y →L[ℝ] TangentSpace (𝓡 n) y →L[ℝ] ℝ) θ
          (categoricalExpFisherForm n θ)) := by
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace
  let _ : NormedAddCommGroup (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  let _ : NormedSpace ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  let L (r s : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    (EuclideanSpace.proj r).smulRight (EuclideanSpace.proj s)
  have hc : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin n) ↦
      (∑ r : Fin n, catProb n r θ • L r r) -
        ∑ r : Fin n, ∑ s : Fin n, (catProb n r θ * catProb n s θ) • L r s) :=
    (ContDiff.sum fun r _ ↦ (catProb_contDiff n r).smul contDiff_const).sub
      (ContDiff.sum fun r _ ↦ ContDiff.sum fun s _ ↦
        ((catProb_contDiff n r).mul (catProb_contDiff n s)).smul contDiff_const)
  intro θ; rw [contMDiffAt_section_iff]
  refine (contMDiff_iff_contDiff.mpr hc θ).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  ext u v
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    TangentBundle.symmL_model_space, ContinuousLinearMap.comp_apply,
    Trivialization.continuousLinearMapAt_apply, hom_trivializationAt_baseSet,
    TangentBundle.trivializationAt_baseSet, chartAt_self_eq,
    OpenPartialHomeomorph.refl_partialEquiv, PartialEquiv.refl_source,
    Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet, Std.le_refl,
    inf_of_le_left, mem_univ, Trivialization.coe_linearMapAt_of_mem,
    Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_comp]
  rfl

private noncomputable def categoricalExpFisherRiemannianMetric (n : ℕ) :
    ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun θ : EuclideanSpace ℝ (Fin n) ↦ TangentSpace (𝓡 n) θ) :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ⟨categoricalExpFisherForm n, contMDiff_categoricalExpFisherForm n⟩
    ((mem_positiveDefiniteBilinearSections _).2
      ⟨(mem_symmetricBilinearSections _).2 fun θ u v ↦ by
          change categoricalExpFisherForm n θ u v = categoricalExpFisherForm n θ v u
          rw [categoricalExpFisherForm_eq_fisherMetricBilin,
            categoricalExpFisherForm_eq_fisherMetricBilin]
          exact (categoricalExpFamily n).toParametric.fisherMetricBilin_comm _ _ _,
        fun θ u hu ↦ by
          change 0 < categoricalExpFisherForm n θ u u
          rw [categoricalExpFisherForm_eq_fisherMetricBilin]
          let θ' : Fin n → ℝ := fun r ↦ θ r
          let u' : Fin n → ℝ := fun r ↦ tangentSpaceCastModel (𝓡 n) θ u r
          have hθd : θ' ∈ (categoricalExpFamily n).toParametric.domain := by simp
          have hu' : u' ≠ 0 := fun h0 ↦ hu ((tangentSpaceCastModel (𝓡 n) θ).injective (by
            ext r; exact congrFun h0 r))
          have hinj : Function.Injective ((categoricalExpFamily n).toParametric.scoreOp θ' hθd) :=
            ((categoricalExpFamily n).toParametric.posDef_fisherMetricMatrix_iff_injective hθd).mp
              (categoricalExpFamily_posDef n θ')
          have hne0 : (categoricalExpFamily n).toParametric.scoreOp θ' hθd u' ≠ 0 := fun hz ↦
            hu' (hinj (by simpa using hz))
          rw [← (categoricalExpFamily n).toParametric.fisherBilin_scoreOp_eq hθd,
            InformationTheory.fisherBilin_apply]
          exact real_inner_self_pos.mpr hne0⟩)

private theorem categoricalExpFisherRiemannianMetric_inner (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) θ) :
    (categoricalExpFisherRiemannianMetric n).inner θ u v = categoricalExpFisherForm n θ u v :=
  (ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ θ u v)

/-- Smooth Fisher–Rao metric of `categoricalExpFamily n` on the natural-parameter manifold
`EuclideanSpace ℝ (Fin n)`, packaged as a `TauCeti.Manifold.ContMDiffNondegenerateMetric`. -/
@[nolint defsWithUnderscore]
noncomputable def categoricalExpFisherMetric (n : ℕ) :
    ContMDiffNondegenerateMetric (I := 𝓡 n) (M := EuclideanSpace ℝ (Fin n)) :=
  (categoricalExpFisherRiemannianMetric n).toNondegenerateMetric

theorem categoricalExpFisherMetric_apply (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) θ) :
    categoricalExpFisherMetric n θ u v = categoricalExpFisherForm n θ u v := by
  rw [categoricalExpFisherMetric, ContMDiffRiemannianMetric.toNondegenerateMetric_apply,
    categoricalExpFisherRiemannianMetric_inner]

theorem categoricalExpFisherMetric_apply_eq_fisherMetricBilin (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (u v : TangentSpace (𝓡 n) θ) :
    categoricalExpFisherMetric n θ u v =
      (categoricalExpFamily n).toParametric.fisherMetricBilin (fun r ↦ θ r)
        (fun r ↦ tangentSpaceCastModel (𝓡 n) θ u r)
        (fun r ↦ tangentSpaceCastModel (𝓡 n) θ v r) := by
  rw [categoricalExpFisherMetric_apply]
  exact categoricalExpFisherForm_eq_fisherMetricBilin n θ u v

/-- Explicit Amari–Chentsov cubic form of `(categoricalExpFisherMetric n, ∇^{flat})` equal to
the centered third cumulant tensor of the categorical distribution. -/
theorem cubicForm_categoricalExpFisherMetric_flat_apply (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin n)) (u v w : TangentSpace (𝓡 n) θ) :
    (categoricalExpFisherMetric n).cubicForm
        (CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))) θ u v w =
      let q (r : Fin n) := catProb n r θ
      let u' := tangentSpaceCastModel (𝓡 n) θ u
      let v' := tangentSpaceCastModel (𝓡 n) θ v
      let w' := tangentSpaceCastModel (𝓡 n) θ w
      (∑ r : Fin n, q r * u' r * v' r * w' r) -
        ((∑ r : Fin n, q r * u' r) * (∑ r : Fin n, q r * v' r * w' r) +
         (∑ r : Fin n, q r * v' r) * (∑ r : Fin n, q r * u' r * w' r) +
         (∑ r : Fin n, q r * w' r) * (∑ r : Fin n, q r * u' r * v' r)) +
        2 * (∑ r : Fin n, q r * u' r) * (∑ r : Fin n, q r * v' r) * (∑ r : Fin n, q r * w' r) := by
  let u' := tangentSpaceCastModel (𝓡 n) θ u
  let v' := tangentSpaceCastModel (𝓡 n) θ v
  let w' := tangentSpaceCastModel (𝓡 n) θ w
  let C (a : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : TangentSpace (𝓡 n) y :=
    (tangentSpaceCastModel (𝓡 n) y).symm a
  have hC_diff (a : EuclideanSpace ℝ (Fin n)) : MDifferentiableAt (𝓡 n) ((𝓡 n).prod (𝓡 n))
      (fun y ↦ TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) y (C a y)) θ :=
    TauCeti.mdifferentiableAt_vectorSpace_iff_differentiableAt.2 (differentiableAt_const a)
  have hv : C v' θ = v := ContinuousLinearEquiv.symm_apply_apply _ v
  have hw : C w' θ = w := ContinuousLinearEquiv.symm_apply_apply _ w
  rw [ContMDiffNondegenerateMetric.cubicForm_apply, ← hv, ← hw,
    (CovariantDerivative.leviCivitaConnection (𝓡 n)
      (EuclideanSpace ℝ (Fin n))).derivBilinearTensor_apply
      (fun _ _ ↦ (categoricalExpFisherMetric n).mdifferentiableAt_apply) (hC_diff v')
      (hC_diff w') u]
  have hpar (a : EuclideanSpace ℝ (Fin n)) :
      CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n)) (C a) θ u =
        0 := by
    have h0u := congr($(leviCivitaConnection_const_model_space a θ) u)
    rwa [zero_apply] at h0u
  rw [hpar v', hpar w']; simp only [map_zero, zero_apply, sub_zero]
  have hfun : (fun y ↦ categoricalExpFisherMetric n y (C v' y) (C w' y)) =
      (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ r : Fin n, catProb n r y * (v' r * w' r)) -
        fun y : EuclideanSpace ℝ (Fin n) ↦
          ∑ r : Fin n, ∑ s : Fin n, (catProb n r y * catProb n s y) * (v' r * w' s) := by
    funext y
    rw [categoricalExpFisherMetric_apply, categoricalExpFisherForm_apply]
    simp only [C, ContinuousLinearEquiv.apply_symm_apply, Pi.sub_apply]
    congr 1
    · exact Finset.sum_congr rfl fun r _ ↦ by ring
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hfun, mvfderiv_eq_fderiv]
  have hL1 : HasFDerivAt (fun y ↦ ∑ r : Fin n, catProb n r y * (v' r * w' r))
      (∑ r : Fin n, (v' r * w' r) • (catProb n r θ • EuclideanSpace.proj (𝕜 := ℝ) r -
        catProb n r θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a)) θ :=
    HasFDerivAt.fun_sum fun r _ ↦ ((catProb_hasFDerivAt n r θ).mul_const (v' r * w' r)).congr_fderiv
      (by ext x; simp only [smul_apply, smul_eq_mul])
  have hL2 : HasFDerivAt (fun y ↦ ∑ r : Fin n, ∑ s : Fin n,
        (catProb n r y * catProb n s y) * (v' r * w' s))
      (∑ r : Fin n, ∑ s : Fin n, (v' r * w' s) •
        (catProb n r θ • (catProb n s θ • EuclideanSpace.proj (𝕜 := ℝ) s -
          catProb n s θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a) +
        catProb n s θ • (catProb n r θ • EuclideanSpace.proj (𝕜 := ℝ) r -
          catProb n r θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a))) θ :=
    HasFDerivAt.fun_sum fun r _ ↦ HasFDerivAt.fun_sum fun s _ ↦
      (((catProb_hasFDerivAt n r θ).mul (catProb_hasFDerivAt n s θ)).mul_const
        (v' r * w' s)).congr_fderiv (by ext x; simp only [smul_apply, smul_eq_mul])
  rw [(hL1.sub hL2).fderiv, hv, hw]
  change ((∑ r : Fin n, (v' r * w' r) • (catProb n r θ • EuclideanSpace.proj (𝕜 := ℝ) r -
      catProb n r θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a)) -
    ∑ r : Fin n, ∑ s : Fin n, (v' r * w' s) •
      (catProb n r θ • (catProb n s θ • EuclideanSpace.proj (𝕜 := ℝ) s -
        catProb n s θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a) +
      catProb n s θ • (catProb n r θ • EuclideanSpace.proj (𝕜 := ℝ) r -
        catProb n r θ • ∑ a : Fin n, catProb n a θ • EuclideanSpace.proj (𝕜 := ℝ) a))) u' = _
  simp only [sub_apply, sum_apply, add_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
    mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ r : Fin n, v' r * w' r * (catProb n r θ * u' r)) =
      ∑ r : Fin n, catProb n r θ * u' r * v' r * w' r :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  have hsu : (∑ r : Fin n, v' r * w' r *
        (catProb n r θ * ∑ a : Fin n, catProb n a θ * u' a)) =
      (∑ a : Fin n, catProb n a θ * u' a) * (∑ r : Fin n, catProb n r θ * v' r * w' r) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hs3 : (∑ r : Fin n, ∑ s : Fin n, v' r * w' s *
        (catProb n r θ * (catProb n s θ * u' s))) =
      (∑ r : Fin n, catProb n r θ * v' r) * (∑ s : Fin n, catProb n s θ * u' s * w' s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hs4 : (∑ r : Fin n, ∑ s : Fin n, v' r * w' s *
        (catProb n r θ * (catProb n s θ * ∑ a : Fin n, catProb n a θ * u' a))) =
      (∑ r : Fin n, catProb n r θ * v' r) * (∑ s : Fin n, catProb n s θ * w' s) *
        (∑ a : Fin n, catProb n a θ * u' a) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hs5 : (∑ r : Fin n, ∑ s : Fin n, v' r * w' s *
        (catProb n s θ * (catProb n r θ * u' r))) =
      (∑ r : Fin n, catProb n r θ * u' r * v' r) * (∑ s : Fin n, catProb n s θ * w' s) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  have hs6 : (∑ r : Fin n, ∑ s : Fin n, v' r * w' s *
        (catProb n s θ * (catProb n r θ * ∑ a : Fin n, catProb n a θ * u' a))) =
      (∑ r : Fin n, catProb n r θ * v' r) * (∑ s : Fin n, catProb n s θ * w' s) *
        (∑ a : Fin n, catProb n a θ * u' a) := by
    conv_rhs => rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_rhs => arg 1; rw [Finset.mul_sum]
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  rw [hs1, hsu, hs3, hs4, hs5, hs6]
  ring

/-- The flat directional connection on `EuclideanSpace ℝ (Fin n)` (representing the $e$-connection
in natural coordinates) is a statistical connection for `categoricalExpFisherMetric n`. -/
theorem isStatisticalConnection_categoricalExpFisherMetric_flat (n : ℕ) :
    (categoricalExpFisherMetric n).IsStatisticalConnection
      (CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))) := by
  refine ((categoricalExpFisherMetric n).isStatisticalConnection_iff _).mpr
    ⟨(CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).mpr
      (CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection (𝓡 n)).torsion,
      ((categoricalExpFisherMetric n).isCodazziPair_def _).mpr fun θ u v w ↦ ?_⟩
  rw [cubicForm_categoricalExpFisherMetric_flat_apply,
    cubicForm_categoricalExpFisherMetric_flat_apply]
  dsimp only
  have h1 : (∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ u r *
        tangentSpaceCastModel (𝓡 n) θ v r * tangentSpaceCastModel (𝓡 n) θ w r) =
      ∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ v r *
        tangentSpaceCastModel (𝓡 n) θ u r * tangentSpaceCastModel (𝓡 n) θ w r :=
    Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : (∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ u r *
        tangentSpaceCastModel (𝓡 n) θ v r) =
      ∑ r : Fin n, catProb n r θ * tangentSpaceCastModel (𝓡 n) θ v r *
        tangentSpaceCastModel (𝓡 n) θ u r := Finset.sum_congr rfl fun r _ ↦ by ring
  rw [h1, h2]; ring

/-- Every Amari $\alpha$-connection induced by `(categoricalExpFisherMetric n, ∇^{flat})` is a
statistical connection. -/
theorem isStatisticalConnection_categoricalExpFisherMetric_alphaConnection (n : ℕ) (α : ℝ) :
    (categoricalExpFisherMetric n).IsStatisticalConnection
      ((categoricalExpFisherMetric n).alphaConnection
        (CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))) α) :=
  (isStatisticalConnection_categoricalExpFisherMetric_flat n).alphaConnection α

/-- At $\alpha = 0$, the Amari connection of `(categoricalExpFisherMetric n, ∇^{flat})` is the
Levi-Civita connection of the categorical Fisher–Rao metric. -/
theorem isLeviCivitaConnection_categoricalExpFisherMetric_alphaConnection_zero (n : ℕ) :
    (categoricalExpFisherMetric n).IsLeviCivitaConnection
      ((categoricalExpFisherMetric n).alphaConnection
        (CovariantDerivative.leviCivitaConnection (𝓡 n) (EuclideanSpace ℝ (Fin n))) 0) :=
  (isStatisticalConnection_categoricalExpFisherMetric_flat
    n).isLeviCivitaConnection_alphaConnection_zero

/-- On `Fin 3` ($n = 2$), the Amari–Chentsov cubic form of `categoricalExpFisherMetric 2` at
$\theta = 0$ is nonzero ($2/27 \neq 0$), separating the $e$-, Levi-Civita, and $m$-connections. -/
theorem cubicForm_categoricalExpFisherMetric_flat_ne_zero :
    (categoricalExpFisherMetric 2).cubicForm
      (CovariantDerivative.leviCivitaConnection (𝓡 2) (EuclideanSpace ℝ (Fin 2))) 0 ≠ 0 := by
  intro h0
  let e₀ : TangentSpace (𝓡 2) (0 : EuclideanSpace ℝ (Fin 2)) :=
    (tangentSpaceCastModel (𝓡 2) 0).symm (EuclideanSpace.single 0 1)
  have hev := congr($h0 e₀ e₀ e₀)
  rw [cubicForm_categoricalExpFisherMetric_flat_apply] at hev
  dsimp only at hev
  have hcp (r : Fin 2) : catProb 2 r (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 3 := by
    rw [catProb_def, Fin.sum_univ_two]
    norm_num
  simp only [e₀, ContinuousLinearEquiv.apply_symm_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.isValue, Fin.sum_univ_two, hcp, ↓reduceIte, one_ne_zero, mul_one,
    mul_zero, add_zero, zero_apply] at hev
  norm_num at hev

end CategoricalFisherManifold

end Papers.arxiv_2103_17060
