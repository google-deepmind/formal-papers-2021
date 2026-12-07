module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhituo Wang, "On the sector counting
   lemma", arXiv:2109.02135 (v3), https://arxiv.org/abs/2109.02135, DOI:
   https://doi.org/https://doi.org/10.1007/s11005-021-01463-5. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2109_02135.FermiCurveDefs
public import Papers.arxiv_2109_02135.SubmanifoldArea

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.AreaFormula.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Parallelogram Lemmas for Strictly Convex Fermi Curves

Formalization of `F × F`, bi-Lipschitzness of `unitTangent`, Lipschitzness of `antipodal`,
nullity of `Gra(a)`, the strongly asymmetric parallelogram lemma (`\label{para}`, FKT Lemma XX.7),
the central-symmetry parallelogram bound (`C = 2`), and Remarks 3.1–3.2 of Zhituo Wang,
*"On the sector counting lemma"* (`arXiv:2109.02135v3`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2109.02135».ProdPlane`, `Papers.«arxiv-2109.02135».prodCurve`,
  `Papers.«arxiv-2109.02135».diagProd`, `Papers.«arxiv-2109.02135».antipodalGraphProd`,
  `Papers.«arxiv-2109.02135».sumMap`, `Papers.«arxiv-2109.02135».isEmbeddedSubmanifold_prodCurve`,
  `Papers.«arxiv-2109.02135».prodCurveParam`,
  `Papers.«arxiv-2109.02135».euclideanHausdorffMeasure_prodCurve_box`,
  `Papers.«arxiv-2109.02135».euclideanHausdorffMeasure_diagProd_eq_zero`.
* `Papers.«arxiv-2109.02135».exists_lipschitzOn_unitTangent`,
  `Papers.«arxiv-2109.02135».exists_antilipschitz_unitTangent`,
  `Papers.«arxiv-2109.02135».exists_lipschitzOn_antipodal`,
  `Papers.«arxiv-2109.02135».euclideanHausdorffMeasure_antipodalGraphProd_eq_zero`.
* `Papers.«arxiv-2109.02135».parallelogram_stronglyAsymmetric`,
  `Papers.«arxiv-2109.02135».parallelogram_centrallySymmetric`,
  `Papers.«arxiv-2109.02135».remark3_1_sector_prod_pos_measure`,
  `Papers.«arxiv-2109.02135».remark3_2_antipodalRel_null`.

## Source correspondence (`LMPrevised1.tex`)
* Lemma `\label{para}` (358–366): `parallelogram_stronglyAsymmetric`.
* Antipodal graph nullity (378–381): `euclideanHausdorffMeasure_antipodalGraphProd_eq_zero`.
* Remarks 3.1–3.2 (386–392): `remark3_1_sector_prod_pos_measure`, `remark3_2_antipodalRel_null`.
-/

public section

namespace Papers.arxiv_2109_02135

open Filter Function MeasureTheory Measure Metric Module Set Topology Manifold EuclideanGeometry
open scoped ContDiff ENNReal InnerProductSpace Manifold NNReal Topology

/-! ### Section 1: Product Curve Carrier, Submanifold Structure, and Hausdorff Product Measure -/

/-- Four-dimensional Euclidean product momentum space `ℝ² × ℝ²` with `L²` metric. -/
abbrev ProdPlane := WithLp 2 (Plane × Plane)

/-- Product `F₁ × F₂` inside `ProdPlane`. -/
def prodCurve (F₁ F₂ : FermiCurve) : Set ProdPlane :=
  (WithLp.equiv 2 (Plane × Plane)) ⁻¹' ((F₁ : Set Plane) ×ˢ (F₂ : Set Plane))
theorem prodCurve_def (F₁ F₂ : FermiCurve) : prodCurve F₁ F₂ =
    (WithLp.equiv 2 (Plane × Plane)) ⁻¹' ((F₁ : Set Plane) ×ˢ (F₂ : Set Plane)) := by rfl
@[simp, grind =] theorem mem_prodCurve {F₁ F₂ : FermiCurve} {z : ProdPlane} :
    z ∈ prodCurve F₁ F₂ ↔ z.fst ∈ F₁ ∧ z.snd ∈ F₂ := Iff.rfl
theorem isCompact_prodCurve (F₁ F₂ : FermiCurve) : IsCompact (prodCurve F₁ F₂) :=
  (WithLp.homeomorphProd 2 Plane Plane).isCompact_preimage.mpr
    (F₁.isCompact_carrier.prod F₂.isCompact_carrier)
theorem isClosed_prodCurve (F₁ F₂ : FermiCurve) : IsClosed (prodCurve F₁ F₂) :=
  (isCompact_prodCurve F₁ F₂).isClosed
theorem measurableSet_prodCurve (F₁ F₂ : FermiCurve) : MeasurableSet (prodCurve F₁ F₂) :=
  (isClosed_prodCurve F₁ F₂).measurableSet

/-- Diagonal subset `{(k, k)}` in `ProdPlane`. -/
def diagProd (_F : FermiCurve) : Set ProdPlane := {z | z.fst = z.snd}
theorem diagProd_def (F : FermiCurve) : diagProd F = {z | z.fst = z.snd} := by rfl
@[simp, grind =] theorem mem_diagProd {F : FermiCurve} {z : ProdPlane} :
    z ∈ diagProd F ↔ z.fst = z.snd := Iff.rfl
theorem isClosed_diagProd (F : FermiCurve) : IsClosed (diagProd F) :=
  isClosed_eq (WithLp.fstL 2 ℝ Plane Plane).continuous (WithLp.sndL 2 ℝ Plane Plane).continuous

/-- Graph `{(k, a(k))}` of the antipodal map `F.antipodal` inside `ProdPlane`. -/
def antipodalGraphProd (F : FermiCurve) : Set ProdPlane := {z | z.snd = F.antipodal z.fst}
theorem antipodalGraphProd_def (F : FermiCurve) :
    antipodalGraphProd F = {z | z.snd = F.antipodal z.fst} := by rfl
@[simp, grind =] theorem mem_antipodalGraphProd {F : FermiCurve} {z : ProdPlane} :
    z ∈ antipodalGraphProd F ↔ z.snd = F.antipodal z.fst := Iff.rfl

/-- Momentum sum map `Φ(k₁, k₂) = k₁ + k₂` on `ProdPlane`. -/
def sumMap (z : ProdPlane) : Plane := z.fst + z.snd
theorem sumMap_def : sumMap = fun z : ProdPlane ↦ z.fst + z.snd := by rfl
@[simp, grind =] theorem sumMap_apply (z : ProdPlane) : sumMap z = z.fst + z.snd := by rfl
theorem contDiff_sumMap : ContDiff ℝ (⊤ : WithTop ℕ∞) sumMap :=
  (WithLp.fstL 2 ℝ Plane Plane + WithLp.sndL 2 ℝ Plane Plane).contDiff

/-- Product `F₁ × F₂` of `C^r` curves (`r ≥ 1`) is a `2`-dim `C^r` embedded submanifold. -/
theorem isEmbeddedSubmanifold_prodCurve {F₁ F₂ : FermiCurve} {r : ℕ}
    (hr₁ : F₁.IsCr r) (hr₂ : F₂.IsCr r) :
    IsEmbeddedSubmanifold 𝓘(ℝ, ProdPlane) (r : WithTop ℕ∞) 2 (prodCurve F₁ F₂) := by
  rcases FermiCurve.isCr_iff.mp hr₁ with ⟨hr_ge, hcd1, _⟩
  have hcd2 := (FermiCurve.isCr_iff.mp hr₂).2.1
  have hrank : Module.finrank ℝ ProdPlane = 4 := by
    rw [(WithLp.linearEquiv 2 ℝ (Plane × Plane)).finrank_eq, Module.finrank_prod]; simp
  have hsub1 : 1 < Module.finrank ℝ ProdPlane - 2 := by omega
  have hsub0 : 0 < Module.finrank ℝ ProdPlane - 2 := Nat.zero_lt_of_lt hsub1
  refine isEmbeddedSubmanifold_of_local_submersion (by exact_mod_cast hr_ge) (by omega)
    fun y hy ↦ ?_
  let g : ProdPlane → (Fin (Module.finrank ℝ ProdPlane - 2) → ℝ) :=
    fun z i ↦ if i.1 = 0 then F₁.dispersion z.fst else F₂.dispersion z.snd
  have hyU : y ∈ {z : ProdPlane | z.fst ∈ F₁.nbhd ∧ z.snd ∈ F₂.nbhd} :=
    ⟨F₁.mem_nbhd_of_mem (mem_prodCurve.mp hy).1, F₂.mem_nbhd_of_mem (mem_prodCurve.mp hy).2⟩
  refine ⟨{z | z.fst ∈ F₁.nbhd ∧ z.snd ∈ F₂.nbhd}, g,
    (F₁.isOpen_nbhd.preimage (WithLp.fstL 2 ℝ Plane Plane).continuous).inter
      (F₂.isOpen_nbhd.preimage (WithLp.sndL 2 ℝ Plane Plane).continuous), hyU,
    contMDiffOn_iff_contDiffOn.mpr (contDiffOn_pi.mpr fun i ↦ by
      dsimp only [g]; split_ifs
      · exact hcd1.comp (WithLp.fstL 2 ℝ Plane Plane).contDiff.contDiffOn fun _ h ↦ h.1
      · exact hcd2.comp (WithLp.sndL 2 ℝ Plane Plane).contDiff.contDiffOn fun _ h ↦ h.2), ?_, ?_⟩
  · ext z; simp only [mem_inter_iff, mem_prodCurve, mem_ofPred_eq]
    refine ⟨fun ⟨⟨h1, h2⟩, hU⟩ ↦ ⟨hU, funext fun i ↦ by dsimp only [g]; split_ifs <;>
        simp [F₁.dispersion_eq_zero_of_mem h1, F₂.dispersion_eq_zero_of_mem h2]⟩,
      fun ⟨⟨hU1, hU2⟩, hg0⟩ ↦ ⟨⟨F₁.mem_iff_mem_nbhd_and_dispersion_eq_zero.mpr ⟨hU1, by
        simpa [g] using congr_fun hg0 ⟨0, hsub0⟩⟩, F₂.mem_iff_mem_nbhd_and_dispersion_eq_zero.mpr
        ⟨hU2, by simpa [g] using congr_fun hg0 ⟨1, hsub1⟩⟩⟩, hU1, hU2⟩⟩
  · have hr0 : (r : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hreg (F : FermiCurve) {k : Plane} (hk : k ∈ F) : ∃ v, fderiv ℝ F.dispersion k v ≠ 0 :=
      by_contra fun h ↦ F.regular_dispersion k hk
        (ContinuousLinearMap.ext (by push Not at h; exact h))
    obtain ⟨v₁, hv₁⟩ := hreg F₁ (mem_prodCurve.mp hy).1
    obtain ⟨v₂, hv₂⟩ := hreg F₂ (mem_prodCurve.mp hy).2
    have hg_fd : HasFDerivAt g (ContinuousLinearMap.pi fun i ↦
        if i.1 = 0 then (fderiv ℝ F₁.dispersion y.fst).comp (WithLp.fstL 2 ℝ Plane Plane)
        else (fderiv ℝ F₂.dispersion y.snd).comp (WithLp.sndL 2 ℝ Plane Plane)) y :=
      hasFDerivAt_pi.mpr fun i ↦ by
        split_ifs
        · exact ((hcd1.contDiffAt (F₁.isOpen_nbhd.mem_nhds hyU.1)).differentiableAt
            hr0).hasFDerivAt.comp y (WithLp.fstL 2 ℝ Plane Plane).hasFDerivAt
        · exact ((hcd2.contDiffAt (F₂.isOpen_nbhd.mem_nhds hyU.2)).differentiableAt
            hr0).hasFDerivAt.comp y (WithLp.sndL 2 ℝ Plane Plane).hasFDerivAt
    rw [(hasMFDerivAt_iff_hasFDerivAt.mpr hg_fd).mfderiv]
    refine fun w ↦ ⟨WithLp.toLp 2 ((w ⟨0, hsub0⟩ / fderiv ℝ F₁.dispersion y.fst v₁) • v₁,
      (w ⟨1, hsub1⟩ / fderiv ℝ F₂.dispersion y.snd v₂) • v₂), funext fun i ↦ ?_⟩
    by_cases hi0 : i.1 = 0
    · obtain rfl : i = ⟨0, hsub0⟩ := Fin.ext hi0; change fderiv ℝ F₁.dispersion y.fst _ = _
      simp [div_mul_cancel₀ _ hv₁]
    · obtain rfl : i = ⟨1, hsub1⟩ :=
        Fin.ext (by have hi : i.1 < 2 := by { simpa [hrank] using i.2 }; simp only; omega)
      change fderiv ℝ F₂.dispersion y.snd _ = _; simp [div_mul_cancel₀ _ hv₂]

/-- Product unit-speed parametrization `ℝ² → ProdPlane`, `(s, t) ↦ (F₁.param s, F₂.param t)`. -/
noncomputable def prodCurveParam (F₁ F₂ : FermiCurve) (u : Plane) : ProdPlane :=
  WithLp.toLp 2 (F₁.param (u 0), F₂.param (u 1))
theorem prodCurveParam_def (F₁ F₂ : FermiCurve) : prodCurveParam F₁ F₂ =
    fun u : Plane ↦ WithLp.toLp 2 (F₁.param (u 0), F₂.param (u 1)) := by rfl
@[simp, grind =] theorem prodCurveParam_apply (F₁ F₂ : FermiCurve) (u : Plane) :
    prodCurveParam F₁ F₂ u = WithLp.toLp 2 (F₁.param (u 0), F₂.param (u 1)) := by rfl

private noncomputable def prodCurveParamDerivLI (F₁ F₂ : FermiCurve) (u : Plane) :
    Plane →ₗᵢ[ℝ] ProdPlane where
  toFun v := WithLp.toLp 2 ((v 0) • deriv F₁.param (u 0), (v 1) • deriv F₂.param (u 1))
  map_add' _ _ := (WithLp.equiv 2 _).injective (Prod.ext (by simp [add_smul]) (by simp [add_smul]))
  map_smul' _ _ := (WithLp.equiv 2 _).injective
    (Prod.ext (by simp [smul_smul]) (by simp [smul_smul]))
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    change ‖WithLp.toLp 2 ((v 0) • deriv F₁.param (u 0), (v 1) • deriv F₂.param (u 1))‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [real_inner_self_eq_norm_sq, norm_smul, F₁.unit_speed, F₂.unit_speed, mul_one,
      Real.norm_eq_abs, sq_abs]
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, sq]

private lemma hasFDerivAt_prodCurveParam (F₁ F₂ : FermiCurve) (u : Plane) :
    HasFDerivAt (prodCurveParam F₁ F₂) (prodCurveParamDerivLI F₁ F₂ u).toContinuousLinearMap u :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane).symm.hasFDerivAt.comp u
    (((F₁.differentiable_param (u 0)).hasDerivAt.hasFDerivAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).prodMk
    ((F₂.differentiable_param (u 1)).hasDerivAt.hasFDerivAt.comp u
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt))).congr_fderiv <|
    ContinuousLinearMap.ext fun _ ↦ (WithLp.equiv 2 _).injective
      (Prod.ext (by simp [prodCurveParamDerivLI]) (by simp [prodCurveParamDerivLI]))

/-- The product parametrization `prodCurveParam F₁ F₂` is `1`-Lipschitz. -/
theorem lipschitzWith_prodCurveParam (F₁ F₂ : FermiCurve) :
    LipschitzWith 1 (prodCurveParam F₁ F₂) :=
  lipschitzWith_of_nnNorm_fderiv_le (fun u ↦ (hasFDerivAt_prodCurveParam F₁ F₂ u).differentiableAt)
    fun u ↦ by
      rw [(hasFDerivAt_prodCurveParam F₁ F₂ u).fderiv, ← NNReal.coe_le_coe, coe_nnNorm,
        NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        simp [(prodCurveParamDerivLI F₁ F₂ u).norm_map v]

/-- `prodCurveParam F₁ F₂` is injective on `[0, F₁.length) × [0, F₂.length)`. -/
theorem injOn_prodCurveParam (F₁ F₂ : FermiCurve) : Set.InjOn (prodCurveParam F₁ F₂)
    {u : Plane | u 0 ∈ Ico 0 F₁.length ∧ u 1 ∈ Ico 0 F₂.length} := fun _ hu _ hv huv ↦ by
  have h0 := F₁.injOn_Ico hu.1 hv.1 (congr_arg WithLp.fst huv)
  have h1 := F₂.injOn_Ico hu.2 hv.2 (congr_arg WithLp.snd huv)
  ext i; fin_cases i <;> assumption

/-- `2`-dimensional Euclidean Hausdorff measure of an injective `prodCurveParam` image equals
planar Lebesgue volume. -/
theorem euclideanHausdorffMeasure_prodCurveParam_image {F₁ F₂ : FermiCurve} {S : Set Plane}
    (hS : MeasurableSet S) (hinj : Set.InjOn (prodCurveParam F₁ F₂) S) :
    μHE[2] (prodCurveParam F₁ F₂ '' S) = volume S := by
  have h := (lipschitzWith_prodCurveParam F₁ F₂
    ).lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image hS hinj
  rw [show Module.finrank ℝ Plane = 2 by simp] at h; rw [← h]
  simp [fun u ↦ show ENNReal.ofReal (fderiv ℝ (prodCurveParam F₁ F₂) u).normDet = 1 by
    rw [(hasFDerivAt_prodCurveParam F₁ F₂ u).fderiv]
    change ENNReal.ofReal (prodCurveParamDerivLI F₁ F₂ u).toLinearMap.normDet = 1
    rw [(prodCurveParamDerivLI F₁ F₂ u).normDet_eq_one, ENNReal.ofReal_one]]

private noncomputable def planeProdMeasEquiv : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
private lemma measurePreserving_planeProdMeasEquiv :
    MeasurePreserving planeProdMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

/-- Product Hausdorff measure formula on measurable boxes `A₁ × A₂ ⊆ F₁ × F₂`. -/
theorem euclideanHausdorffMeasure_prodCurve_box {F₁ F₂ : FermiCurve} {A₁ A₂ : Set Plane}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂)
    (hsub₁ : A₁ ⊆ (F₁ : Set Plane)) (hsub₂ : A₂ ⊆ (F₂ : Set Plane)) :
    μHE[2] ((WithLp.equiv 2 (Plane × Plane)) ⁻¹' (A₁ ×ˢ A₂)) = μHE[1] A₁ * μHE[1] A₂ := by
  have aux (F : FermiCurve) {A : Set Plane} (hA : MeasurableSet A) (hsub : A ⊆ (F : Set Plane)) :
      MeasurableSet (Ico 0 F.length ∩ F.param ⁻¹' A) ∧
        F.param '' (Ico 0 F.length ∩ F.param ⁻¹' A) = A ∧
        μHE[1] A = volume (Ico 0 F.length ∩ F.param ⁻¹' A) :=
    have hsm : MeasurableSet (Ico 0 F.length ∩ F.param ⁻¹' A) :=
      measurableSet_Ico.inter (hA.preimage F.continuous_param.measurable)
    have himg : F.param '' (Ico 0 F.length ∩ F.param ⁻¹' A) = A := by
      rw [Set.image_inter_preimage, F.param_image_Ico, inter_eq_right.mpr hsub]
    ⟨hsm, himg, by
      have h := F.euclideanHausdorffMeasure_param_image hsm (F.injOn_Ico.mono inter_subset_left)
      rwa [himg] at h⟩
  obtain ⟨hs₁_m, himg₁, hμ₁⟩ := aux F₁ hA₁ hsub₁; obtain ⟨hs₂_m, himg₂, hμ₂⟩ := aux F₂ hA₂ hsub₂
  let s₁ := Ico 0 F₁.length ∩ F₁.param ⁻¹' A₁; let s₂ := Ico 0 F₂.length ∩ F₂.param ⁻¹' A₂
  let S : Set Plane := planeProdMeasEquiv ⁻¹' (s₁ ×ˢ s₂)
  have himgS : prodCurveParam F₁ F₂ '' S = (WithLp.equiv 2 (Plane × Plane)) ⁻¹' (A₁ ×ˢ A₂) := by
    ext z; refine ⟨fun ⟨_, hu, h⟩ ↦ h ▸ ⟨hu.1.2, hu.2.2⟩, fun ⟨hz₁, hz₂⟩ ↦ ?_⟩
    obtain ⟨t₁, ht₁, hpt₁⟩ := himg₁.symm ▸ hz₁; obtain ⟨t₂, ht₂, hpt₂⟩ := himg₂.symm ▸ hz₂
    exact ⟨WithLp.toLp 2 ![t₁, t₂], by simpa [S, planeProdMeasEquiv] using ⟨ht₁, ht₂⟩,
      (WithLp.equiv 2 _).injective (Prod.ext (by simp [hpt₁]) (by simp [hpt₂]))⟩
  have hinjS : Set.InjOn (prodCurveParam F₁ F₂) S := (injOn_prodCurveParam F₁ F₂).mono (by
    intro u hu; have hu' : (u 0, u 1) ∈ s₁ ×ˢ s₂ := hu; exact ⟨hu'.1.1, hu'.2.1⟩)
  rw [← himgS, euclideanHausdorffMeasure_prodCurveParam_image (S := S)
      ((hs₁_m.prod hs₂_m).preimage planeProdMeasEquiv.measurable) hinjS,
    measurePreserving_planeProdMeasEquiv.measure_preimage (hs₁_m.prod hs₂_m).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, hμ₁, hμ₂]

private lemma compact_and_hausdorffTwo_eq_zero_of_graph {F : FermiCurve} {g : Plane → Plane}
    {K : ℝ≥0} (hg : LipschitzOnWith K g (F : Set Plane)) (S : Set ProdPlane)
    (himg : (fun k ↦ WithLp.toLp 2 (k, g k)) '' (F : Set Plane) = S) :
    IsCompact S ∧ μHE[2] S = 0 := by
  have hLip : LipschitzOnWith (1 + K) (fun k ↦ WithLp.toLp 2 (k, g k)) (F : Set Plane) :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
      have hk := lipschitzOnWith_iff_dist_le_mul.mp hg k₁ hk₁ k₂ hk₂
      simp only [dist_eq_norm] at hk ⊢
      have hsq : ‖WithLp.toLp 2 (k₁ - k₂, g k₁ - g k₂)‖ ≤ ‖k₁ - k₂‖ + ‖g k₁ - g k₂‖ :=
        le_of_pow_le_pow_left₀ two_ne_zero (by positivity) <| by
          rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
          simp only [real_inner_self_eq_norm_sq]
          nlinarith [norm_nonneg (k₁ - k₂), norm_nonneg (g k₁ - g k₂)]
      rw [show WithLp.toLp 2 (k₁, g k₁) - WithLp.toLp 2 (k₂, g k₂) =
          WithLp.toLp 2 (k₁ - k₂, g k₁ - g k₂) from (WithLp.equiv 2 _).injective (Prod.ext rfl rfl),
        NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]; exact hsq.trans (by gcongr)
  exact ⟨himg ▸ F.isCompact_carrier.image_of_continuousOn hLip.continuousOn,
    (Measure.euclideanHausdorffMeasure_zero_or_top (X := ProdPlane) (by norm_num : 1 < 2) S
      ).resolve_right (lt_of_le_of_lt (himg ▸ hLip.euclideanHausdorffMeasure_image_le 1) (by
        rw [pow_one, F.euclideanHausdorffMeasure_carrier]
        exact ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)).ne⟩

/-- The diagonal `{(k, k) | k ∈ F}` has `2`-dimensional Euclidean Hausdorff measure `0`. -/
theorem euclideanHausdorffMeasure_diagProd_eq_zero (F : FermiCurve) :
    μHE[2] (prodCurve F F ∩ diagProd F) = 0 :=
  (compact_and_hausdorffTwo_eq_zero_of_graph
    (g := id) (LipschitzWith.id.lipschitzOnWith (s := (F : Set Plane)))
    (prodCurve F F ∩ diagProd F)
    (Set.ext fun _ ↦ ⟨fun ⟨_, hk, h⟩ ↦ h ▸ ⟨⟨hk, hk⟩, rfl⟩, fun ⟨⟨hz1, _⟩, hzdiag⟩ ↦
      ⟨_, hz1, (WithLp.equiv 2 _).injective (Prod.ext rfl (mem_diagProd.mp hzdiag))⟩⟩)).2

/-! ### Section 2: Bi-Lipschitzness of `unitTangent`, Lipschitzness of `antipodal`, and Nullity -/

private lemma exists_param_close_of_mem_Ico (F : FermiCurve) {s₁ : ℝ}
    (hs₁ : s₁ ∈ Ico 0 F.length) {k₂ : Plane} (hk₂ : k₂ ∈ F) :
    ∃ s₂ : ℝ, F.param s₂ = k₂ ∧ |s₂ - s₁| ≤ F.length / 2 :=
  let u := F.arcParam k₂; have hu := F.arcParam_mem_Ico k₂; have hpu := F.param_arcParam hk₂
  if h1 : u - s₁ ≤ F.length / 2 then
    if h2 : -(F.length / 2) ≤ u - s₁ then ⟨u, hpu, abs_le.mpr ⟨h2, h1⟩⟩
    else ⟨u + F.length, (F.periodic_param u).symm ▸ hpu,
      abs_le.mpr ⟨by linarith [hu.1, hs₁.2], by linarith⟩⟩
  else ⟨u - F.length, by rw [← F.periodic_param (u - F.length), sub_add_cancel, hpu],
    abs_le.mpr ⟨by linarith, by linarith [hu.2, hs₁.1]⟩⟩

private lemma mem_Icc_period_of_dist_le (F : FermiCurve) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Ico 0 F.length)
    (h : |s₂ - s₁| ≤ F.length / 2) :
    s₁ ∈ Icc (-F.length) (2 * F.length) ∧ s₂ ∈ Icc (-F.length) (2 * F.length) :=
  let ⟨_, _⟩ := abs_le.mp h
  ⟨⟨by linarith [hs₁.1, F.length_pos], by linarith [hs₁.2, F.length_pos]⟩,
    ⟨by linarith [hs₁.1, F.length_pos], by linarith [hs₁.2, F.length_pos]⟩⟩

private lemma norm_sub_ge_of_inner_deriv_ge {f f' : ℝ → Plane} {n : Plane} (hn : ‖n‖ = 1)
    {s₁ s₂ c : ℝ} (hf : ∀ u, HasDerivAt f (f' u) u)
    (hge : ∀ u ∈ uIcc s₁ s₂, c ≤ ⟪f' u, n⟫_ℝ) : c * |s₂ - s₁| ≤ ‖f s₂ - f s₁‖ := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [abs_sub_comm s₂ s₁, norm_sub_rev]; exact this (uIcc_comm s₂ s₁ ▸ hge) (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt; · simp
  obtain ⟨ξ, hξ, hs⟩ := exists_hasDerivAt_eq_slope (fun u ↦ ⟪f u, n⟫_ℝ) (fun u ↦ ⟪f' u, n⟫_ℝ)
    hlt (fun u _ ↦ ((hf u).inner ℝ (hasDerivAt_const u n)).continuousAt.continuousWithinAt)
    (fun u _ ↦ by simpa using (hf u).inner ℝ (hasDerivAt_const u n))
  rw [abs_of_pos (sub_pos.mpr hlt)]
  have h1 : c * (s₂ - s₁) ≤ ⟪f s₂ - f s₁, n⟫_ℝ := by
    rw [inner_sub_left]; exact (le_div_iff₀ (sub_pos.mpr hlt)).mp
      (hs ▸ hge ξ (uIcc_of_le hlt.le ▸ Ioo_subset_Icc_self hξ))
  exact h1.trans ((le_abs_self _).trans <| by
    simpa [hn] using abs_real_inner_le_norm (f s₂ - f s₁) n)

private lemma param_period_gap_ne {F : FermiCurve} {s₁ s₂ : ℝ} (hne : s₂ ≠ s₁)
    (hlt : |s₂ - s₁| < F.length) : F.param s₂ ≠ F.param s₁ := fun heq ↦ by
  obtain ⟨n, hn⟩ := F.param_eq_iff.mp heq
  have hn0 : n ≠ 0 := by
    rintro rfl; simp only [Int.cast_zero, zero_mul] at hn; exact hne (sub_eq_zero.mp hn)
  have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, abs_mul, abs_of_pos F.length_pos] at hlt; nlinarith [F.length_pos]

private lemma exists_delta_inner_deriv_ge_half (F : FermiCurve) :
    ∃ δ > 0, δ ≤ F.length / 2 ∧ ∀ ⦃s₁ s₂ u : ℝ⦄, s₁ ∈ Icc (-F.length) (2 * F.length) →
      s₂ ∈ Icc (-F.length) (2 * F.length) → |s₂ - s₁| < δ → u ∈ uIcc s₁ s₂ →
      (1 / 2 : ℝ) ≤ ⟪deriv F.param u, deriv F.param s₁⟫_ℝ := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (F.contDiff_param.continuous_deriv le_rfl).continuousOn) (1 / 2) (by norm_num)
  refine ⟨min δ₀ (F.length / 2), lt_min hδ₀_pos (half_pos F.length_pos), min_le_right _ _,
    fun s₁ s₂ u hs₁ hs₂ hlt hu ↦ ?_⟩
  have hlt0 := abs_lt.mp (hlt.trans_le (min_le_left _ _))
  have hd : ‖deriv F.param u - deriv F.param s₁‖ < 1 / 2 := hδ₀ u (uIcc_subset_Icc hs₁ hs₂ hu)
    s₁ hs₁ (by rw [Real.dist_eq, abs_lt]; rcases mem_uIcc.mp hu with ⟨_, _⟩ | ⟨_, _⟩ <;>
      constructor <;> linarith)
  have hcs := abs_real_inner_le_norm (deriv F.param u - deriv F.param s₁) (deriv F.param s₁)
  rw [F.unit_speed, mul_one, inner_sub_left, real_inner_self_eq_norm_sq, F.unit_speed] at hcs
  linarith [(abs_le.mp hcs).1]

private lemma exists_chord_bound_on_Ico (F : FermiCurve) (f : ℝ → Plane) (hf : Continuous f)
    {δ b : ℝ} (hb : 0 < b)
    (hnear : ∀ s₁ ∈ Ico 0 F.length, ∀ s₂, |s₂ - s₁| < δ → b * |s₂ - s₁| ≤ ‖f s₂ - f s₁‖)
    (hne : ∀ s₁ s₂, δ ≤ |s₂ - s₁| → |s₂ - s₁| ≤ F.length / 2 → f s₂ ≠ f s₁) :
    ∃ c > 0, ∀ s₁ ∈ Ico 0 F.length, ∀ s₂,
      |s₂ - s₁| ≤ F.length / 2 → c * |s₂ - s₁| ≤ ‖f s₂ - f s₁‖ := by
  let K : Set (ℝ × ℝ) := (Icc 0 F.length ×ˢ Icc (-F.length) (2 * F.length)) ∩
    ({p | δ ≤ |p.2 - p.1|} ∩ {p | |p.2 - p.1| ≤ F.length / 2})
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).inter_right <|
    (isClosed_le continuous_const (continuous_snd.sub continuous_fst).abs).inter
      (isClosed_le (continuous_snd.sub continuous_fst).abs continuous_const)
  obtain ⟨m, hm_pos, hm⟩ : ∃ m > 0, ∀ p ∈ K, m ≤ ‖f p.2 - f p.1‖ := by
    rcases K.eq_empty_or_nonempty with hKe | ⟨p₀, hp₀K⟩
    · exact ⟨1, one_pos, fun p hp ↦ (hKe ▸ hp).elim⟩
    · obtain ⟨q₀, hq₀K, hq₀_min⟩ := hK.exists_isMinOn ⟨p₀, hp₀K⟩
        ((hf.comp continuous_snd).sub (hf.comp continuous_fst)).norm.continuousOn
      exact ⟨‖f q₀.2 - f q₀.1‖, norm_sub_pos_iff.mpr (hne q₀.1 q₀.2 hq₀K.2.1 hq₀K.2.2),
        fun _ hp ↦ (isMinOn_iff.mp hq₀_min) _ hp⟩
  refine ⟨min b (2 * m / F.length), lt_min hb (div_pos (by positivity) F.length_pos),
    fun s₁ hs₁ s₂ hs₂ ↦ ?_⟩
  by_cases hlt : |s₂ - s₁| < δ
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)).trans (hnear s₁ hs₁ s₂ hlt)
  · have hsc : (2 * m / F.length) * |s₂ - s₁| ≤ m :=
      (mul_le_mul_of_nonneg_left hs₂ (div_nonneg (by positivity) F.length_pos.le)).trans
        (by field_simp [F.length_pos.ne']; rfl)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)).trans (hsc.trans
      (hm (s₁, s₂) ⟨⟨Ico_subset_Icc_self hs₁, (mem_Icc_period_of_dist_le F hs₁ hs₂).2⟩,
        not_lt.mp hlt, hs₂⟩))

private lemma exists_arc_chord_lower_bound (F : FermiCurve) :
    ∃ c > 0, ∀ s₁ ∈ Ico 0 F.length, ∀ s₂ : ℝ,
      |s₂ - s₁| ≤ F.length / 2 → c * |s₂ - s₁| ≤ ‖F.param s₂ - F.param s₁‖ :=
  let ⟨δ, _, hδ_le, hhalf⟩ := exists_delta_inner_deriv_ge_half F
  exists_chord_bound_on_Ico F F.param F.continuous_param (by norm_num : (0 : ℝ) < 1 / 2)
    (fun s₁ hs₁ s₂ hlt ↦ let hs12 := mem_Icc_period_of_dist_le F hs₁ (hlt.le.trans hδ_le)
      norm_sub_ge_of_inner_deriv_ge (F.unit_speed s₁)
        (fun u ↦ (F.differentiable_param u).hasDerivAt) (fun u hu ↦ hhalf hs12.1 hs12.2 hlt hu))
    (fun _ _ h1 h2 ↦ param_period_gap_ne (fun h ↦ by simp [h] at h1; linarith)
      (h2.trans_lt (half_lt_self F.length_pos)))

/-- `unitTangent` is Lipschitz on any `C^2` Fermi curve. -/
theorem exists_lipschitzOn_unitTangent_of_isCr {F : FermiCurve} (hcr : F.IsCr 2) :
    ∃ K : ℝ≥0, LipschitzOnWith K F.unitTangent (F : Set Plane) := by
  have hd_cd : ContDiff ℝ 1 (deriv F.param) := (FermiCurve.isCr_iff.mp hcr).2.2.deriv'
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr
    (by linarith [F.length_pos] : -F.length ≤ 2 * F.length))
    (hd_cd.continuous_deriv le_rfl).norm.continuousOn
  let M₂ := ‖deriv (deriv F.param) s₀‖
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_arc_chord_lower_bound F
  refine ⟨⟨M₂ / c₁, div_nonneg (norm_nonneg _) hc₁_pos.le⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  let s₁ := F.arcParam k₁; have hs₁ := F.arcParam_mem_Ico k₁; have hps₁ := F.param_arcParam hk₁
  obtain ⟨s₂, hps₂, hs₂_le⟩ := exists_param_close_of_mem_Ico F hs₁ hk₂
  obtain ⟨hs₁_Icc, hs₂_Icc⟩ := mem_Icc_period_of_dist_le F hs₁ hs₂_le
  have hmv := (convex_Icc (-F.length) (2 * F.length)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ hd_cd.differentiable one_ne_zero t) (fun _ ht ↦ hs₀ ht) hs₂_Icc hs₁_Icc
  have hlow : c₁ * |s₂ - s₁| ≤ ‖k₂ - k₁‖ := by simpa [s₁, hps₁, hps₂] using hc₁ s₁ hs₁ s₂ hs₂_le
  rw [dist_eq_norm, dist_eq_norm, ← hps₁, ← hps₂, F.unitTangent_param, F.unitTangent_param]
  calc ‖deriv F.param s₁ - deriv F.param s₂‖ ≤ M₂ * |s₁ - s₂| := by
        simpa [Real.norm_eq_abs] using hmv
    _ = (M₂ / c₁) * (c₁ * |s₂ - s₁|) := by rw [abs_sub_comm s₁ s₂]; field_simp [hc₁_pos.ne']
    _ ≤ (⟨M₂ / c₁, div_nonneg (norm_nonneg _) hc₁_pos.le⟩ : ℝ≥0) * ‖F.param s₁ - F.param s₂‖ := by
        rw [hps₁, hps₂, norm_sub_rev]; exact mul_le_mul_of_nonneg_left hlow (by positivity)

/-- `unitTangent` is Lipschitz on any strictly convex Fermi curve. -/
theorem exists_lipschitzOn_unitTangent {F : FermiCurve} (hconv : F.IsStrictlyConvex) :
    ∃ K : ℝ≥0, LipschitzOnWith K F.unitTangent (F : Set Plane) :=
  exists_lipschitzOn_unitTangent_of_isCr hconv.isCr_two

/-- `unitTangent` is anti-Lipschitz on any strictly convex Fermi curve. -/
theorem exists_antilipschitz_unitTangent {F : FermiCurve} (hconv : F.IsStrictlyConvex) :
    ∃ c > 0, ∀ k₁ ∈ F, ∀ k₂ ∈ F, c * ‖k₁ - k₂‖ ≤ ‖F.unitTangent k₁ - F.unitTangent k₂‖ := by
  rcases (FermiCurve.isStrictlyConvex_iff.mp hconv) with ⟨hcr, ⟨κ₀, hκ₀_pos, hκ₀⟩, _⟩
  obtain ⟨δ, _, hδ_le, hhalf⟩ := exists_delta_inner_deriv_ge_half F
  have hfrenet (u : ℝ) :
      HasDerivAt (deriv F.param) (planarSignedCurvature F.param u • rot90 (deriv F.param u)) u := by
    have h1 := hasDerivAt_planarUnitTangent_of_norm_deriv_eq_one
      (FermiCurve.isCr_iff.mp hcr).2.2.contDiffAt (F.unit_speed u)
    rwa [show planarUnitTangent F.param = deriv F.param from
        funext fun t ↦ planarUnitTangent_of_norm_deriv_eq_one (F.unit_speed t),
      show planarUnitNormal F.param u = rot90 (deriv F.param u) by
        rw [planarUnitNormal_def, planarUnitTangent_of_norm_deriv_eq_one (F.unit_speed u)]] at h1
  obtain ⟨c, hc_pos, hIco⟩ := exists_chord_bound_on_Ico F (deriv F.param)
    (F.contDiff_param.continuous_deriv le_rfl) (half_pos hκ₀_pos)
    (fun s₁ hs₁ s₂ hlt ↦ let hs12 := mem_Icc_period_of_dist_le F hs₁ (hlt.le.trans hδ_le)
      norm_sub_ge_of_inner_deriv_ge (n := rot90 (deriv F.param s₁))
        (by rw [norm_rot90, F.unit_speed]) hfrenet fun u hu ↦ by
        have hrot : ⟪rot90 (deriv F.param u), rot90 (deriv F.param s₁)⟫_ℝ =
            ⟪deriv F.param u, deriv F.param s₁⟫_ℝ := by
          simpa only [rot90LI_apply] using rot90LI.inner_map_map (deriv F.param u) _
        rw [real_inner_smul_left, hrot, show κ₀ / 2 = κ₀ * (1 / 2) by ring]
        exact mul_le_mul (hκ₀ u) (hhalf hs12.1 hs12.2 hlt hu) (by norm_num)
          (hκ₀_pos.le.trans (hκ₀ u)))
    (fun s₁ s₂ h1 h2 heq ↦ param_period_gap_ne (fun h ↦ by simp [h] at h1; linarith)
      (h2.trans_lt (half_lt_self F.length_pos)) (hconv.injOn_unitTangent (F.param_mem s₂)
        (F.param_mem s₁) (by simpa [F.unitTangent_param] using heq)))
  refine ⟨c, hc_pos, fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  let s₁ := F.arcParam k₁; have hs₁ := F.arcParam_mem_Ico k₁; have hps₁ := F.param_arcParam hk₁
  obtain ⟨s₂, hps₂, hs₂_le⟩ := exists_param_close_of_mem_Ico F hs₁ hk₂
  have hlip : ‖k₁ - k₂‖ ≤ |s₂ - s₁| := by
    have h := F.lipschitzWith_param.dist_le_mul s₁ s₂
    rwa [hps₁, hps₂, dist_eq_norm, Real.dist_eq, NNReal.coe_one, one_mul, abs_sub_comm] at h
  calc c * ‖k₁ - k₂‖ ≤ c * |s₂ - s₁| := mul_le_mul_of_nonneg_left hlip hc_pos.le
    _ ≤ ‖deriv F.param s₂ - deriv F.param s₁‖ := hIco s₁ hs₁ s₂ hs₂_le
    _ = ‖F.unitTangent k₁ - F.unitTangent k₂‖ := by
      rw [← hps₁, ← hps₂, F.unitTangent_param, F.unitTangent_param, norm_sub_rev]

/-- The antipodal map `F.antipodal` is Lipschitz on any strictly convex Fermi curve `F`. -/
theorem exists_lipschitzOn_antipodal {F : FermiCurve} (hconv : F.IsStrictlyConvex) :
    ∃ K : ℝ≥0, LipschitzOnWith K F.antipodal (F : Set Plane) := by
  obtain ⟨Kt, hKt⟩ := exists_lipschitzOn_unitTangent hconv
  obtain ⟨ca, hca_pos, hca⟩ := exists_antilipschitz_unitTangent hconv
  refine ⟨⟨(Kt : ℝ) / ca, div_nonneg Kt.2 hca_pos.le⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  have hlow := hca (F.antipodal k₁) (F.antipodal_mem hconv hk₁)
    (F.antipodal k₂) (F.antipodal_mem hconv hk₂)
  rw [F.unitTangent_antipodal hconv hk₁, F.unitTangent_antipodal hconv hk₂,
    show -F.unitTangent k₁ - -F.unitTangent k₂ = -(F.unitTangent k₁ - F.unitTangent k₂) by abel,
    norm_neg] at hlow
  have hup : ‖F.unitTangent k₁ - F.unitTangent k₂‖ ≤ Kt * ‖k₁ - k₂‖ := by
    simpa only [dist_eq_norm] using lipschitzOnWith_iff_dist_le_mul.mp hKt k₁ hk₁ k₂ hk₂
  rw [dist_eq_norm, dist_eq_norm]; change ‖F.antipodal k₁ - F.antipodal k₂‖ ≤ ((Kt : ℝ) / ca) * _
  rw [div_mul_eq_mul_div]; exact (le_div_iff₀' hca_pos).mpr (hlow.trans hup)

private lemma antipodalGraphProd_compact_and_null (F : FermiCurve) (hconv : F.IsStrictlyConvex) :
    IsCompact (prodCurve F F ∩ antipodalGraphProd F) ∧
      μHE[2] (prodCurve F F ∩ antipodalGraphProd F) = 0 :=
  let ⟨_, hKa⟩ := exists_lipschitzOn_antipodal hconv
  compact_and_hausdorffTwo_eq_zero_of_graph hKa (prodCurve F F ∩ antipodalGraphProd F)
    (Set.ext fun _ ↦ ⟨fun ⟨_, hk, h⟩ ↦ h ▸ ⟨⟨hk, F.antipodal_mem hconv hk⟩, rfl⟩,
      fun ⟨⟨hz1, _⟩, hzanti⟩ ↦ ⟨_, hz1, (WithLp.equiv 2 _).injective
        (Prod.ext rfl (mem_antipodalGraphProd.mp hzanti).symm)⟩⟩)

/-- The antipodal graph `Gra(a) = {(k, a(k)) | k ∈ F}` has `2`-dimensional Hausdorff measure `0`. -/
theorem euclideanHausdorffMeasure_antipodalGraphProd_eq_zero {F : FermiCurve}
    (hconv : F.IsStrictlyConvex) : μHE[2] (prodCurve F F ∩ antipodalGraphProd F) = 0 :=
  (antipodalGraphProd_compact_and_null F hconv).2

/-! ### Section 3: Strongly Asymmetric Parallelogram Lemma (`\label{para}`, FKT Lemma XX.7) -/

private def prodBall (k₁ k₂ : Plane) (r : ℝ) : Set ProdPlane :=
  {z | z.fst ∈ ball k₁ r ∧ z.snd ∈ ball k₂ r}

private lemma exists_ball_subset_localGraph {F : FermiCurve} {r : ℕ} (hr : F.IsCr r)
    {k₀ : Plane} (hk₀ : k₀ ∈ F) :
    ∃ a ε : ℝ, 0 < a ∧ 0 < ε ∧ ε ≤ a ∧ ContDiffOn ℝ r (F.localGraph k₀) (Ioo (-a) a) ∧
      ∀ k ∈ (F : Set Plane) ∩ ball k₀ ε, let x := ⟪k - k₀, F.unitTangent k₀⟫_ℝ
        x ∈ Ioo (-ε) ε ∧
          k = k₀ + x • F.unitTangent k₀ + F.localGraph k₀ x • F.inwardNormal k₀ := by
  obtain ⟨a, ha_pos, hφ_cd, _, hspec⟩ := F.exists_localGraph_spec hr hk₀
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp
    (F.eventually_localParamInv_tangentCoord k₀)
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := exists_arc_chord_lower_bound F
  let ε := min a (c₁ * δ₁ / 2)
  refine ⟨a, ε, ha_pos, lt_min ha_pos (div_pos (mul_pos hc₁_pos hδ₁_pos) two_pos),
    min_le_left _ _, hφ_cd, fun k ⟨hkF, hkball⟩ ↦ ?_⟩
  obtain ⟨s, hps, hs_le⟩ := exists_param_close_of_mem_Ico F (F.arcParam_mem_Ico k₀) hkF
  have hτ_lt : |s - F.arcParam k₀| < δ₁ := lt_of_mul_lt_mul_left (by
    have hlow := hc₁ (F.arcParam k₀) (F.arcParam_mem_Ico k₀) s hs_le
    rw [F.param_arcParam hk₀, hps] at hlow
    linarith [mem_ball_iff_norm.mp hkball, min_le_right a (c₁ * δ₁ / 2), mul_pos hc₁_pos hδ₁_pos])
    hc₁_pos.le
  have hx_abs : |⟪k - k₀, F.unitTangent k₀⟫_ℝ| < ε := (abs_real_inner_le_norm _ _).trans_lt
    (by simpa [F.norm_unitTangent] using mem_ball_iff_norm.mp hkball)
  refine ⟨abs_lt.mp hx_abs, ?_⟩
  rw [(hspec _ (Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
      (abs_lt.mp hx_abs))).1,
    show ⟪k - k₀, F.unitTangent k₀⟫_ℝ = F.tangentCoord k₀ (s - F.arcParam k₀) by
      rw [F.tangentCoord_apply, F.param_arcParam hk₀, add_sub_cancel, hps],
    hδ₁ (by simpa only [Real.dist_eq, sub_zero] using hτ_lt), add_sub_cancel, hps]

private lemma card_finset_roots_le_of_iteratedDeriv_ne_zero :
    ∀ (p : ℕ) {f : ℝ → ℝ} {a b : ℝ}, ContDiffOn ℝ p f (Ioo a b) →
      (∀ x ∈ Ioo a b, iteratedDeriv p f x ≠ 0) →
      ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ {x ∈ Ioo a b | f x = 0} → S.card ≤ p
  | 0, _, _, _, _, hne, S, hS => by_contra fun _ ↦
      let ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      hne x (hS hx).1 (by simpa only [iteratedDeriv_zero] using (hS hx).2)
  | p + 1, f, a, b, hcd, hne, S, hS => by
      by_cases hle1 : S.card ≤ 1; · omega
      let emb := S.orderEmbOfFin rfl
      have hm : ∀ k : Fin S.card, emb k ∈ S := fun k ↦ Finset.orderEmbOfFin_mem S rfl k
      have hi1 (i : Fin (S.card - 1)) : i.1 < S.card := Nat.lt_of_lt_pred i.2
      have hi2 (i : Fin (S.card - 1)) : i.1 + 1 < S.card := Nat.add_lt_of_lt_sub i.2
      have hrx (i : Fin (S.card - 1)) :
          ∃ c ∈ Ioo (emb ⟨i.1, hi1 i⟩) (emb ⟨i.1 + 1, hi2 i⟩), deriv f c = 0 :=
        let hu := hS (hm ⟨i.1, hi1 i⟩); let hv := hS (hm ⟨i.1 + 1, hi2 i⟩)
        exists_deriv_eq_zero (emb.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1)))
          (hcd.continuousOn.mono fun _ hx ↦ ⟨hu.1.1.trans_le hx.1, hx.2.trans_lt hv.1.2⟩)
          (hu.2.trans hv.2.symm)
      choose rt hrt using hrx
      have hinj : Injective rt := fun i j hij ↦ by_contra fun hne_ij ↦ by
        wlog hlt : i.1 < j.1 generalizing i j
        · exact this j i hij.symm (Ne.symm hne_ij) (by have := Fin.val_ne_of_ne hne_ij; omega)
        have := emb.monotone (show (⟨i.1 + 1, hi2 i⟩ : Fin S.card) ≤ ⟨j.1, hi1 j⟩ from
          Fin.mk_le_mk.mpr hlt)
        linarith [(hrt i).1.2, (hrt j).1.1, hij]
      have hT := card_finset_roots_le_of_iteratedDeriv_ne_zero p
        (hcd.deriv_of_isOpen isOpen_Ioo (by norm_cast))
        (fun x hx heq ↦ hne x hx (by rwa [iteratedDeriv_succ'])) (Finset.univ.image rt)
        (by rintro _ hx; rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨i, _, rfl⟩
            exact ⟨⟨(hS (hm ⟨i.1, hi1 i⟩)).1.1.trans (hrt i).1.1,
              (hrt i).1.2.trans (hS (hm ⟨i.1 + 1, hi2 i⟩)).1.2⟩, (hrt i).2⟩)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin] at hT; omega

private lemma card_roots_le_of_iteratedDeriv_ne_zero {f : ℝ → ℝ} {a b : ℝ} {p : ℕ}
    (hcd : ContDiffOn ℝ p f (Ioo a b)) (hne : ∀ x ∈ Ioo a b, iteratedDeriv p f x ≠ 0) :
    {x ∈ Ioo a b | f x = 0}.Finite ∧ {x ∈ Ioo a b | f x = 0}.ncard ≤ p :=
  have hfin : {x ∈ Ioo a b | f x = 0}.Finite := by_contra fun hinf ↦
    let ⟨S, hS, _⟩ := Set.Infinite.exists_subset_card_eq hinf (p + 1)
    absurd (card_finset_roots_le_of_iteratedDeriv_ne_zero p hcd hne S hS) (by omega)
  ⟨hfin, (Set.ncard_eq_toFinset_card _ hfin) ▸
    card_finset_roots_le_of_iteratedDeriv_ne_zero p hcd hne hfin.toFinset (by simp)⟩

private lemma Ioo_neg_mono {x y : ℝ} (h : x ≤ y) : Ioo (-x) x ⊆ Ioo (-y) y :=
  Ioo_subset_Ioo (neg_le_neg h) h

private lemma exists_Ioo_iteratedDeriv_lt {φ : ℝ → ℝ} {a : ℝ} {p : ℕ} {m : ℕ∞ω} (ha : 0 < a)
    (hφ : ContDiffOn ℝ m φ (Ioo (-a) a)) (hp : (p : ℕ∞ω) ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Ioo (-δ) δ, |iteratedDeriv p φ x - iteratedDeriv p φ 0| < ε :=
  have hcont : ContinuousAt (iteratedDeriv p φ) 0 :=
    ((hφ.continuousOn_iteratedDerivWithin hp isOpen_Ioo.uniqueDiffOn).congr
      fun _ hx ↦ (iteratedDerivWithin_of_isOpen isOpen_Ioo hx).symm).continuousAt
      (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr ha, ha⟩)
  let ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont ε hε
  ⟨δ, hδ_pos, fun x hx ↦ by
    have h1 : dist x 0 < δ := by rw [Real.dist_eq, sub_zero]; exact abs_lt.mpr hx
    simpa [Real.dist_eq] using hδ h1⟩

private lemma local_normal_proj_le {F : FermiCurve} (hcr : F.IsCr 2) {k₀ : Plane} (hk₀ : k₀ ∈ F)
    {η : ℝ} (hη : 0 < η) :
    ∃ r > 0, ∀ k₁ ∈ (F : Set Plane) ∩ ball k₀ r, ∀ k₂ ∈ (F : Set Plane) ∩ ball k₀ r,
      |⟪k₂ - k₁, F.inwardNormal k₀⟫_ℝ| ≤ η * ‖k₂ - k₁‖ := by
  obtain ⟨a, ε₀, ha_pos, hε₀_pos, _, hφ_cd, hgraph⟩ := exists_ball_subset_localGraph hcr hk₀
  let φ := F.localGraph k₀
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_Ioo_iteratedDeriv_lt ha_pos hφ_cd
    (by norm_num : (1 : ℕ∞ω) ≤ (2 : ℕ)) hη
  refine ⟨min ε₀ (min a δ), lt_min hε₀_pos (lt_min ha_pos hδ_pos), fun k₁ hk₁ k₂ hk₂ ↦ ?_⟩
  obtain ⟨_, hk₁_eq⟩ := hgraph k₁ ⟨hk₁.1, ball_subset_ball (min_le_left _ _) hk₁.2⟩
  obtain ⟨_, hk₂_eq⟩ := hgraph k₂ ⟨hk₂.1, ball_subset_ball (min_le_left _ _) hk₂.2⟩
  let x₁ := ⟪k₁ - k₀, F.unitTangent k₀⟫_ℝ; let x₂ := ⟪k₂ - k₀, F.unitTangent k₀⟫_ℝ
  have hbx : ∀ k ∈ ball k₀ (min ε₀ (min a δ)),
      ⟪k - k₀, F.unitTangent k₀⟫_ℝ ∈ Ioo (-(min a δ)) (min a δ) := fun _ hk ↦ abs_lt.mp <|
    (abs_real_inner_le_norm _ _).trans_lt
      (by simpa [F.norm_unitTangent] using (mem_ball_iff_norm.mp hk).trans_le (min_le_right _ _))
  have hsub_in : ⟪k₂ - k₁, F.inwardNormal k₀⟫_ℝ = φ x₂ - φ x₁ := by
    rw [show k₂ - k₁ = (k₂ - k₀) - (k₁ - k₀) by abel, inner_sub_left,
      show k₁ - k₀ = x₁ • F.unitTangent k₀ + φ x₁ • F.inwardNormal k₀ by rw [hk₁_eq]; abel,
      show k₂ - k₀ = x₂ • F.unitTangent k₀ + φ x₂ • F.inwardNormal k₀ by rw [hk₂_eq]; abel]
    simp [inner_add_left, real_inner_smul_left, F.inner_unitTangent_inwardNormal,
      F.norm_inwardNormal]
  have hmv := (convex_Ioo (-(min a δ)) (min a δ)).norm_image_sub_le_of_norm_deriv_le (f := φ)
    (C := η) (fun _ hx ↦ (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds
      (Ioo_neg_mono (min_le_left a δ) hx))).differentiableAt (by norm_num))
    (fun x hx ↦ by simpa [iteratedDeriv_one, F.deriv_localGraph_zero k₀, φ] using
      (hδ x (Ioo_neg_mono (min_le_right a δ) hx)).le) (hbx k₁ hk₁.2) (hbx k₂ hk₂.2)
  have hx_le : ‖x₂ - x₁‖ ≤ ‖k₂ - k₁‖ := by
    rw [Real.norm_eq_abs, show x₂ - x₁ = ⟪k₂ - k₁, F.unitTangent k₀⟫_ℝ by
      simp [x₁, x₂, ← inner_sub_left, sub_sub_sub_cancel_right]]
    simpa [F.norm_unitTangent] using abs_real_inner_le_norm (k₂ - k₁) (F.unitTangent k₀)
  rw [hsub_in, ← Real.norm_eq_abs]; exact hmv.trans (mul_le_mul_of_nonneg_left hx_le hη.le)

private lemma parallelogram_local_transverse (F : FermiCurve) {k₁₀ k₂₀ : Plane}
    (hk₁₀ : k₁₀ ∈ F) (hk₂₀ : k₂₀ ∈ F) (hne : k₂₀ ≠ k₁₀) (hconv : F.IsStrictlyConvex)
    (hanti : k₂₀ ≠ F.antipodal k₁₀) :
    ∃ r > 0, ∀ q : Plane, (prodCurve F F ∩ prodBall k₁₀ k₂₀ r ∩ sumMap ⁻¹' {q}).Subsingleton := by
  let t₁₀ := F.unitTangent k₁₀; let n₁₀ := F.inwardNormal k₁₀; let n₂₀ := F.inwardNormal k₂₀
  have hα_ne : ⟪t₁₀, n₂₀⟫_ℝ ≠ 0 := fun h0 ↦ by
    have hexp := F.orthonormal_expansion k₂₀ t₁₀
    rw [show ⟪t₁₀, n₂₀⟫_ℝ = 0 from h0, zero_smul, add_zero] at hexp
    have hnorm := congr_arg norm hexp
    rw [F.norm_unitTangent, norm_smul, Real.norm_eq_abs, F.norm_unitTangent, mul_one] at hnorm
    rcases (abs_eq zero_le_one).mp hnorm.symm with h1 | hm1
    · exact hne (hconv.injOn_unitTangent hk₂₀ hk₁₀ (by rw [h1, one_smul] at hexp; exact hexp.symm))
    · exact hanti (hconv.injOn_unitTangent hk₂₀ (F.antipodal_mem hconv hk₁₀) (by
        rw [hm1, neg_one_smul] at hexp; rw [F.unitTangent_antipodal hconv hk₁₀]
        change F.unitTangent k₂₀ = -t₁₀; rw [hexp, neg_neg]))
  let α := |⟪t₁₀, n₂₀⟫_ℝ|; have hα_pos : 0 < α := abs_pos.mpr hα_ne
  let η := α / (2 * (2 + α)); have hη_pos : 0 < η := by positivity
  obtain ⟨r₁, hr₁, hproj₁⟩ := local_normal_proj_le hconv.isCr_two hk₁₀ hη_pos
  obtain ⟨r₂, hr₂, hproj₂⟩ := local_normal_proj_le hconv.isCr_two hk₂₀ hη_pos
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun q z₁ ⟨⟨hz1m, hz1b⟩, hsum1⟩ z₂ ⟨⟨hz2m, hz2b⟩, hsum2⟩ ↦ ?_⟩
  let v := z₂.fst - z₁.fst
  have hv_eq : z₁.snd - z₂.snd = v := by
    have h1 := eq_sub_of_add_eq' (hsum1.trans hsum2.symm : z₁.fst + z₁.snd = z₂.fst + z₂.snd)
    dsimp [v]; rw [h1]; abel
  have hn1 := hproj₁ z₁.fst ⟨(mem_prodCurve.mp hz1m).1, ball_subset_ball (min_le_left _ _) hz1b.1⟩
    z₂.fst ⟨(mem_prodCurve.mp hz2m).1, ball_subset_ball (min_le_left _ _) hz2b.1⟩
  have hn2 : |⟪v, n₂₀⟫_ℝ| ≤ η * ‖v‖ := hv_eq ▸ hproj₂ z₂.snd
    ⟨(mem_prodCurve.mp hz2m).2, ball_subset_ball (min_le_right _ _) hz2b.2⟩
    z₁.snd ⟨(mem_prodCurve.mp hz1m).2, ball_subset_ball (min_le_right _ _) hz1b.2⟩
  have hexp_v := F.orthonormal_expansion k₁₀ v
  have hinner_n2 : ⟪v, n₂₀⟫_ℝ = ⟪v, t₁₀⟫_ℝ * ⟪t₁₀, n₂₀⟫_ℝ + ⟪v, n₁₀⟫_ℝ * ⟪n₁₀, n₂₀⟫_ℝ := by
    conv_lhs => rw [hexp_v]; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hnn : |⟪n₁₀, n₂₀⟫_ℝ| ≤ 1 := by
    simpa only [n₁₀, n₂₀, F.norm_inwardNormal, mul_one] using abs_real_inner_le_norm n₁₀ n₂₀
  have hαt : α * |⟪v, t₁₀⟫_ℝ| ≤ 2 * η * ‖v‖ := by
    rw [show α * |⟪v, t₁₀⟫_ℝ| = |⟪v, t₁₀⟫_ℝ * ⟪t₁₀, n₂₀⟫_ℝ| by rw [abs_mul, mul_comm],
      show ⟪v, t₁₀⟫_ℝ * ⟪t₁₀, n₂₀⟫_ℝ = ⟪v, n₂₀⟫_ℝ - ⟪v, n₁₀⟫_ℝ * ⟪n₁₀, n₂₀⟫_ℝ by linarith]
    exact (abs_sub _ _).trans (by
      rw [abs_mul]; linarith [hn1, hn2, mul_le_mul_of_nonneg_left hnn (abs_nonneg ⟪v, n₁₀⟫_ℝ)])
  have hv_le : ‖v‖ ≤ |⟪v, t₁₀⟫_ℝ| + |⟪v, n₁₀⟫_ℝ| := by
    simpa [norm_smul, t₁₀, n₁₀, F.norm_unitTangent, F.norm_inwardNormal] using
      (congr_arg norm hexp_v).le.trans (norm_add_le _ _)
  have hv0 : v = 0 := norm_le_zero_iff.mp <| by
    have hη_eq : (2 + α) * η = α / 2 := by dsimp [η]; field_simp [(by positivity : 0 < 2 + α).ne']
    nlinarith [norm_nonneg v, mul_le_mul_of_nonneg_left hv_le hα_pos.le,
      mul_le_mul_of_nonneg_left hn1 hα_pos.le]
  exact (WithLp.equiv 2 _).injective
    (Prod.ext (sub_eq_zero.mp hv0).symm (sub_eq_zero.mp (hv_eq.trans hv0)))

private lemma Ioo_max_min_mem {r c x : ℝ} (hx : x ∈ Ioo (max (-r) (c - r)) (min r (c + r))) :
    x ∈ Ioo (-r) r ∧ c - x ∈ Ioo (-r) r ∧ x - c ∈ Ioo (-r) r :=
  let ⟨_, _⟩ := max_lt_iff.mp hx.1; let ⟨_, _⟩ := lt_min_iff.mp hx.2
  ⟨⟨‹_›, ‹_›⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma local_sumMap_fiber_le {F : FermiCurve} {k₁₀ k₂₀ : Plane} {ε₁ ε₂ ρ σ : ℝ} {n : ℕ}
    (hρ₁ : ρ ≤ ε₁) (hρ₂ : ρ ≤ ε₂) (hσ : σ = 1 ∨ σ = -1)
    (ht2 : F.unitTangent k₂₀ = σ • F.unitTangent k₁₀)
    (hn2 : F.inwardNormal k₂₀ = σ • F.inwardNormal k₁₀)
    (hgraph₁ : ∀ k ∈ (F : Set Plane) ∩ ball k₁₀ ε₁, let x := ⟪k - k₁₀, F.unitTangent k₁₀⟫_ℝ
      x ∈ Ioo (-ε₁) ε₁ ∧
        k = k₁₀ + x • F.unitTangent k₁₀ + F.localGraph k₁₀ x • F.inwardNormal k₁₀)
    (hgraph₂ : ∀ k ∈ (F : Set Plane) ∩ ball k₂₀ ε₂, let x := ⟪k - k₂₀, F.unitTangent k₂₀⟫_ℝ
      x ∈ Ioo (-ε₂) ε₂ ∧
        k = k₂₀ + x • F.unitTangent k₂₀ + F.localGraph k₂₀ x • F.inwardNormal k₂₀)
    (hroots : ∀ c d : ℝ,
      let g : ℝ → ℝ := fun x ↦ F.localGraph k₁₀ x + σ * F.localGraph k₂₀ (σ * (c - x)) - d
      {x ∈ Ioo (max (-ρ) (c - ρ)) (min ρ (c + ρ)) | g x = 0}.Finite ∧
        {x ∈ Ioo (max (-ρ) (c - ρ)) (min ρ (c + ρ)) | g x = 0}.ncard ≤ n) :
    ∀ q : Plane, (prodCurve F F ∩ prodBall k₁₀ k₂₀ ρ ∩ sumMap ⁻¹' {q}).Finite ∧
      (prodCurve F F ∩ prodBall k₁₀ k₂₀ ρ ∩ sumMap ⁻¹' {q}).ncard ≤ n := fun q ↦ by
  let t₀ := F.unitTangent k₁₀; let n₀ := F.inwardNormal k₁₀
  let φ₁ := F.localGraph k₁₀; let φ₂ := F.localGraph k₂₀
  let c_q := ⟪q - (k₁₀ + k₂₀), t₀⟫_ℝ; let d_q := ⟪q - (k₁₀ + k₂₀), n₀⟫_ℝ
  have hbx {k k₀ : Plane} (hk : k ∈ ball k₀ ρ) : ⟪k - k₀, F.unitTangent k₀⟫_ℝ ∈ Ioo (-ρ) ρ :=
    abs_lt.mp <| (abs_real_inner_le_norm _ _).trans_lt
      (by simpa [F.norm_unitTangent] using mem_ball_iff_norm.mp hk)
  have hT := hroots c_q d_q
  have hmaps : MapsTo (fun z : ProdPlane ↦ ⟪z.fst - k₁₀, t₀⟫_ℝ)
      (prodCurve F F ∩ prodBall k₁₀ k₂₀ ρ ∩ sumMap ⁻¹' {q})
      {x ∈ Ioo (max (-ρ) (c_q - ρ)) (min ρ (c_q + ρ)) |
        φ₁ x + σ * φ₂ (σ * (c_q - x)) - d_q = 0} := by
    rintro z ⟨⟨hzm, hzball⟩, hsum⟩
    have hx1 := hgraph₁ z.fst ⟨(mem_prodCurve.mp hzm).1, ball_subset_ball hρ₁ hzball.1⟩
    have hx2 := hgraph₂ z.snd ⟨(mem_prodCurve.mp hzm).2, ball_subset_ball hρ₂ hzball.2⟩
    let x₁ := ⟪z.fst - k₁₀, t₀⟫_ℝ; let y₂ := ⟪z.snd - k₂₀, F.unitTangent k₂₀⟫_ℝ
    have hx1_r := hbx hzball.1; have hy2_r := hbx hzball.2
    have hsum_exp : q - (k₁₀ + k₂₀) = (x₁ + σ * y₂) • t₀ + (φ₁ x₁ + σ * φ₂ y₂) • n₀ := by
      have hy2' : ⟪z.snd - k₂₀, σ • t₀⟫_ℝ = y₂ := by dsimp [y₂, t₀]; rw [ht2]
      have hz2 : z.snd = k₂₀ + (σ * y₂) • t₀ + (σ * φ₂ y₂) • n₀ := by
        rw [hx2.2, ht2, hn2, hy2', smul_smul, smul_smul, mul_comm y₂ σ, mul_comm (φ₂ y₂) σ]
      have hsum' : z.fst + z.snd = q := hsum; rw [← hsum', hx1.2, hz2]; module
    have hc_eq : x₁ + σ * y₂ = c_q := by
      simpa only [c_q, inner_add_left, real_inner_smul_left, t₀, n₀,
        F.inner_inwardNormal_unitTangent, mul_zero, add_zero, real_inner_self_eq_norm_sq,
        F.norm_unitTangent, one_pow, mul_one] using (congr_arg (fun w ↦ ⟪w, t₀⟫_ℝ) hsum_exp).symm
    have hd_eq : φ₁ x₁ + σ * φ₂ y₂ = d_q := by
      simpa only [d_q, inner_add_left, real_inner_smul_left, t₀, n₀,
        F.inner_unitTangent_inwardNormal, mul_zero, zero_add, real_inner_self_eq_norm_sq,
        F.norm_inwardNormal, one_pow, mul_one] using (congr_arg (fun w ↦ ⟪w, n₀⟫_ℝ) hsum_exp).symm
    have hy2_eq : y₂ = σ * (c_q - x₁) ∧ c_q - x₁ ∈ Ioo (-ρ) ρ := by
      rcases hσ with rfl | rfl <;>
        exact ⟨by linarith, ⟨by linarith [hy2_r.1, hy2_r.2], by linarith [hy2_r.1, hy2_r.2]⟩⟩
    exact ⟨⟨max_lt hx1_r.1 (by linarith [hy2_eq.2.2]), lt_min hx1_r.2 (by linarith [hy2_eq.2.1])⟩,
      by change φ₁ x₁ + σ * φ₂ (σ * (c_q - x₁)) - d_q = 0; rw [← hy2_eq.1, hd_eq, sub_self]⟩
  have hinj : InjOn (fun z : ProdPlane ↦ ⟪z.fst - k₁₀, t₀⟫_ℝ)
      (prodCurve F F ∩ prodBall k₁₀ k₂₀ ρ ∩ sumMap ⁻¹' {q}) := by
    rintro z₁ ⟨⟨hz1m, hz1b⟩, hs1⟩ z₂ ⟨⟨hz2m, hz2b⟩, hs2⟩ hproj
    have hfst : z₁.fst = z₂.fst := by
      rw [(hgraph₁ z₁.fst ⟨(mem_prodCurve.mp hz1m).1, ball_subset_ball hρ₁ hz1b.1⟩).2,
        (hgraph₁ z₂.fst ⟨(mem_prodCurve.mp hz2m).1, ball_subset_ball hρ₁ hz2b.1⟩).2,
        show ⟪z₁.fst - k₁₀, t₀⟫_ℝ = ⟪z₂.fst - k₁₀, t₀⟫_ℝ from hproj]
    exact (WithLp.equiv 2 _).injective (Prod.ext hfst <| by
      change z₁.snd = z₂.snd
      rw [eq_sub_of_add_eq' (hs1 : z₁.fst + z₁.snd = q),
        eq_sub_of_add_eq' (hs2 : z₂.fst + z₂.snd = q), hfst])
  exact ⟨(hT.1.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj,
    hinj.ncard_image ▸ (Set.ncard_le_ncard (Set.image_subset_iff.mpr hmaps) hT.1).trans hT.2⟩

private lemma parallelogram_local_diagonal (F : FermiCurve) {k₀ : Plane} (hk₀ : k₀ ∈ F)
    (hconv : F.IsStrictlyConvex) :
    ∃ r > 0, ∀ q : Plane, (prodCurve F F ∩ prodBall k₀ k₀ r ∩ sumMap ⁻¹' {q}).Finite ∧
      (prodCurve F F ∩ prodBall k₀ k₀ r ∩ sumMap ⁻¹' {q}).ncard ≤ 2 := by
  rcases (FermiCurve.isStrictlyConvex_iff.mp hconv) with ⟨hcr, ⟨κ₀, hκ₀_pos, hκ₀⟩, _⟩
  obtain ⟨a, ε₀, ha_pos, hε₀_pos, hε₀_le, hφ_cd, hgraph⟩ := exists_ball_subset_localGraph hcr hk₀
  let φ := F.localGraph k₀
  have hφ2_pos : 0 < iteratedDeriv 2 φ 0 :=
    hκ₀_pos.trans_le ((F.iteratedDeriv_two_localGraph_zero hcr k₀).symm ▸ hκ₀ (F.arcParam k₀))
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    exists_Ioo_iteratedDeriv_lt ha_pos hφ_cd (by norm_num : (2 : ℕ∞ω) ≤ (2 : ℕ)) hφ2_pos
  let r := min ε₀ δ
  refine ⟨r, lt_min hε₀_pos hδ_pos, local_sumMap_fiber_le (min_le_left _ _) (min_le_left _ _)
    (Or.inl rfl) (one_smul _ _).symm (one_smul _ _).symm hgraph hgraph fun c d ↦ ?_⟩
  rw [show (fun x ↦ φ x + (1 : ℝ) * φ ((1 : ℝ) * (c - x)) - d) =
      fun x ↦ φ x + φ (c - x) - d by ext x; simp only [one_mul]]
  have hIoo_sub : Ioo (-r) r ⊆ Ioo (-a) a := Ioo_neg_mono ((min_le_left _ _).trans hε₀_le)
  refine card_roots_le_of_iteratedDeriv_ne_zero (((hφ_cd.mono fun _ hx ↦
      hIoo_sub (Ioo_max_min_mem hx).1).add (hφ_cd.comp (contDiff_const.sub contDiff_id).contDiffOn
      fun _ hx ↦ hIoo_sub (Ioo_max_min_mem hx).2.1)).sub contDiffOn_const) fun x hx ↦ ?_
  have hx1_at : ContDiffAt ℝ 2 φ x :=
    hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hIoo_sub (Ioo_max_min_mem hx).1))
  have hx2_at : ContDiffAt ℝ 2 (fun t ↦ φ (c - t)) x :=
    (hφ_cd.contDiffAt (isOpen_Ioo.mem_nhds (hIoo_sub (Ioo_max_min_mem hx).2.1))).comp x
      (contDiff_const.sub contDiff_id).contDiffAt
  rw [iteratedDeriv_fun_sub (hx1_at.add hx2_at) (contDiffAt_const (c := d)),
    iteratedDeriv_fun_add hx1_at hx2_at, iteratedDeriv_comp_const_sub, iteratedDeriv_const,
    ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), sub_zero]
  have hpos (y : ℝ) (hy : y ∈ Ioo (-r) r) : 0 < iteratedDeriv 2 φ y :=
    by linarith [(abs_lt.mp (hδ y (Ioo_neg_mono (min_le_right _ _) hy))).1]
  simpa using
    (add_pos (hpos x (Ioo_max_min_mem hx).1) (hpos (c - x) (Ioo_max_min_mem hx).2.1)).ne'

private lemma parallelogram_local_antipodal (F : FermiCurve) {r n₀ : ℕ}
    (hcr : F.IsCr (2 + r)) (hn₀ : n₀ ≤ 2 + r) (hconv : F.IsStrictlyConvex)
    {k₁₀ : Plane} (hk₁₀ : k₁₀ ∈ F)
    (hp_ex : ∃ k', F.IsAntipodal k₁₀ k' ∧
      ∃ p ≤ n₀, iteratedDeriv p (F.localGraph k₁₀) 0 ≠ iteratedDeriv p (F.localGraph k') 0) :
    ∃ ρ > 0, ∀ q : Plane,
      (prodCurve F F ∩ prodBall k₁₀ (F.antipodal k₁₀) ρ ∩ sumMap ⁻¹' {q}).Finite ∧
      (prodCurve F F ∩ prodBall k₁₀ (F.antipodal k₁₀) ρ ∩ sumMap ⁻¹' {q}).ncard ≤ n₀ := by
  rcases hp_ex with ⟨k', ha, p, hp_le_n₀, hp_ne⟩
  obtain rfl : k' = F.antipodal k₁₀ := F.eq_antipodal_of_isAntipodal hconv ha
  let k₂₀ := F.antipodal k₁₀; let φ₁ := F.localGraph k₁₀; let φ₂ := F.localGraph k₂₀
  have hp_ge2 : 2 ≤ p := by by_contra hlt; interval_cases p <;> simp_all [iteratedDeriv_one]
  obtain ⟨a₁, ε₁, ha₁_pos, hε₁_pos, hε₁_le, hφ₁_cd, hgraph₁⟩ :=
    exists_ball_subset_localGraph hcr hk₁₀
  obtain ⟨a₂, ε₂, ha₂_pos, hε₂_pos, hε₂_le, hφ₂_cd, hgraph₂⟩ :=
    exists_ball_subset_localGraph hcr (F.antipodal_mem hconv hk₁₀)
  have hp_le : (p : ℕ∞ω) ≤ (2 + r : ℕ) := by exact_mod_cast (hp_le_n₀.trans hn₀)
  let Δ := |iteratedDeriv p φ₁ 0 - iteratedDeriv p φ₂ 0|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hp_ne)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := exists_Ioo_iteratedDeriv_lt ha₁_pos hφ₁_cd hp_le (half_pos hΔ_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_Ioo_iteratedDeriv_lt ha₂_pos hφ₂_cd hp_le (half_pos hΔ_pos)
  let ρ := min (min ε₁ ε₂) (min δ₁ δ₂)
  refine ⟨ρ, lt_min (lt_min hε₁_pos hε₂_pos) (lt_min hδ₁_pos hδ₂_pos), local_sumMap_fiber_le
    ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    (Or.inr rfl) ((F.unitTangent_antipodal hconv hk₁₀).trans (neg_one_smul _ _).symm)
    ((F.inwardNormal_antipodal hconv hk₁₀).trans (neg_one_smul _ _).symm)
    hgraph₁ hgraph₂ fun c d ↦ ?_⟩
  rw [show (fun x ↦ φ₁ x + (-1 : ℝ) * φ₂ ((-1 : ℝ) * (c - x)) - d) =
      fun x ↦ φ₁ x - φ₂ (x - c) - d by ext x; ring_nf]
  have hρ1 : Ioo (-ρ) ρ ⊆ Ioo (-a₁) a₁ :=
    Ioo_neg_mono ((min_le_left _ _).trans ((min_le_left _ _).trans hε₁_le))
  have hρ2 : Ioo (-ρ) ρ ⊆ Ioo (-a₂) a₂ :=
    Ioo_neg_mono ((min_le_left _ _).trans ((min_le_right _ _).trans hε₂_le))
  have hres := card_roots_le_of_iteratedDeriv_ne_zero
    ((((hφ₁_cd.mono fun _ hx ↦ hρ1 (Ioo_max_min_mem hx).1).of_le hp_le).sub
      ((hφ₂_cd.of_le hp_le).comp (contDiff_id.sub contDiff_const).contDiffOn
        fun _ hx ↦ hρ2 (Ioo_max_min_mem hx).2.2)).sub contDiffOn_const) fun x hx h0 ↦ by
    have hd1 : |iteratedDeriv p φ₁ x - iteratedDeriv p φ₁ 0| < Δ / 2 :=
      hδ₁ x (Ioo_neg_mono ((min_le_right _ _).trans (min_le_left _ _)) (Ioo_max_min_mem hx).1)
    have hd2 : |iteratedDeriv p φ₂ (x - c) - iteratedDeriv p φ₂ 0| < Δ / 2 :=
      hδ₂ (x - c) (Ioo_neg_mono ((min_le_right _ _).trans (min_le_right _ _))
        (Ioo_max_min_mem hx).2.2)
    have hx1 : ContDiffAt ℝ p φ₁ x :=
      (hφ₁_cd.of_le hp_le).contDiffAt (isOpen_Ioo.mem_nhds (hρ1 (Ioo_max_min_mem hx).1))
    have hx2' : ContDiffAt ℝ p (fun t ↦ φ₂ (t - c)) x :=
      ((hφ₂_cd.of_le hp_le).contDiffAt
        (isOpen_Ioo.mem_nhds (hρ2 (Ioo_max_min_mem hx).2.2))).comp x
        (contDiff_id.sub contDiff_const).contDiffAt
    change iteratedDeriv p (fun t ↦ φ₁ t - φ₂ (t - c) - d) x = 0 at h0
    rw [iteratedDeriv_fun_sub (hx1.sub hx2') (contDiffAt_const (c := d)),
      iteratedDeriv_fun_sub hx1 hx2', iteratedDeriv_comp_sub_const, iteratedDeriv_const,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega : p ≠ 0)), sub_zero, sub_eq_zero] at h0
    dsimp only at h0; rw [h0] at hd1
    have htri := (abs_sub_le (iteratedDeriv p φ₁ 0) (iteratedDeriv p φ₂ (x - c))
      (iteratedDeriv p φ₂ 0)).trans_lt (add_lt_add (by rwa [abs_sub_comm]) hd2)
    change Δ < Δ / 2 + Δ / 2 at htri; linarith
  exact ⟨hres.1, hres.2.trans hp_le_n₀⟩

/-- Strongly asymmetric parallelogram lemma (`\label{para}`, FKT Lemma XX.7): for a strongly
asymmetric, strictly convex `C^{2+r}` (`r ≥ 3`) Fermi curve `F`, there exists a full-measure
subset `X ⊆ F × F` and a constant `C : ℕ` bounding the fiber multiplicity `#(E, q)` of the sum
map `Φ(k₁, k₂) = k₁ + k₂` uniformly over all measurable `E ⊆ X` and all `q ∈ ℝ²`. -/
theorem parallelogram_stronglyAsymmetric {F : FermiCurve} {r : ℕ} (_hr : 3 ≤ r)
    (hconv : F.IsStrictlyConvex) (hasym : F.IsStronglyAsymmetric (2 + r)) :
    ∃ X : Set ProdPlane, X ⊆ prodCurve F F ∧ MeasurableSet X ∧
      μHE[2] (prodCurve F F \ X) = 0 ∧
      ∃ C : ℕ, ∀ E : Set ProdPlane, E ⊆ X → MeasurableSet E → ∀ q : Plane,
        fiberMultiplicity sumMap E q ≤ C ∧ (E ∩ sumMap ⁻¹' {q}).Finite ∧
          (E ∩ sumMap ⁻¹' {q}).ncard ≤ C := by
  rcases FermiCurve.isStronglyAsymmetric_iff.mp hasym with ⟨hcr, n₀, hn₀, hall⟩
  have hloc : ∀ z₀ : prodCurve F F, ∃ ρ > 0, ∀ q : Plane,
      (prodCurve F F ∩ prodBall z₀.1.fst z₀.1.snd ρ ∩ sumMap ⁻¹' {q}).Finite ∧
      (prodCurve F F ∩ prodBall z₀.1.fst z₀.1.snd ρ ∩ sumMap ⁻¹' {q}).ncard ≤ max 2 n₀ := by
    rintro ⟨z₀, hz₀⟩
    have hz1 := (mem_prodCurve.mp hz₀).1; have hz2 := (mem_prodCurve.mp hz₀).2
    by_cases hdiag : z₀.snd = z₀.fst
    · obtain ⟨ρ, hρ, hbd⟩ := parallelogram_local_diagonal F hz1 hconv
      exact ⟨ρ, hρ, fun q ↦ by rw [hdiag]; exact ⟨(hbd q).1, (hbd q).2.trans (le_max_left _ _)⟩⟩
    · by_cases hanti : z₀.snd = F.antipodal z₀.fst
      · obtain ⟨ρ, hρ, hbd⟩ := parallelogram_local_antipodal F hcr hn₀ hconv hz1 (hall z₀.fst hz1)
        exact ⟨ρ, hρ, fun q ↦ by rw [hanti]; exact ⟨(hbd q).1, (hbd q).2.trans (le_max_right _ _)⟩⟩
      · obtain ⟨ρ, hρ, hsub⟩ := parallelogram_local_transverse F hz1 hz2 hdiag hconv hanti
        exact ⟨ρ, hρ, fun q ↦ ⟨(hsub q).finite,
          ((Set.ncard_le_one (hsub q).finite).mpr (hsub q)).trans (by omega : 1 ≤ max 2 n₀)⟩⟩
  choose ρ hρ_pos hρ_bd using hloc
  obtain ⟨t, ht_cov⟩ := (isCompact_prodCurve F F).elim_finite_subcover
    (fun z : prodCurve F F ↦ prodBall z.1.fst z.1.snd (ρ z))
    (fun _ ↦ (isOpen_ball.preimage (WithLp.fstL 2 ℝ Plane Plane).continuous).inter
      (isOpen_ball.preimage (WithLp.sndL 2 ℝ Plane Plane).continuous))
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩,
      ⟨mem_ball_self (hρ_pos ⟨z, hz⟩), mem_ball_self (hρ_pos ⟨z, hz⟩)⟩⟩
  let X := prodCurve F F \ diagProd F
  refine ⟨X, sdiff_subset, (measurableSet_prodCurve F F).diff (isClosed_diagProd F).measurableSet,
    (show prodCurve F F \ X = prodCurve F F ∩ diagProd F by ext z; simp [X]) ▸
      euclideanHausdorffMeasure_diagProd_eq_zero F,
    t.card * max 2 n₀, fun E hEX _ q ↦ ?_⟩
  let Uq := ⋃ i ∈ t, (prodCurve F F ∩ prodBall i.1.fst i.1.snd (ρ i) ∩ sumMap ⁻¹' {q})
  have hsub_Uq : E ∩ sumMap ⁻¹' {q} ⊆ Uq := fun _ ⟨hzE, hzq⟩ ↦
    let ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (ht_cov (hEX hzE).1)
    mem_biUnion hi ⟨⟨(hEX hzE).1, hzi⟩, hzq⟩
  have hUq_fin : Uq.Finite := t.finite_toSet.biUnion fun i _ ↦ (hρ_bd i q).1
  have hfin : (E ∩ sumMap ⁻¹' {q}).Finite := hUq_fin.subset hsub_Uq
  have hcard : (E ∩ sumMap ⁻¹' {q}).ncard ≤ t.card * max 2 n₀ :=
    (Set.ncard_le_ncard hsub_Uq hUq_fin).trans <|
      (Finset.set_ncard_biUnion_le t _).trans <|
        (Finset.sum_le_sum fun i _ ↦ (hρ_bd i q).2).trans (by rw [Finset.sum_const, smul_eq_mul])
  exact ⟨by rw [fiberMultiplicity_eq_ncard_of_finite hfin]; exact_mod_cast hcard, hfin, hcard⟩

/-! ### Section 4: Central-Symmetry Parallelogram Bound (`C = 2`) -/

private lemma antipodal_eq_sub_of_isCentrallySymmetric {F : FermiCurve}
    (hconv : F.IsStrictlyConvex) {c : Plane} (hc : ∀ k ∈ F, c - k ∈ F) :
    ∀ k ∈ F, F.antipodal k = c - k := fun k hk ↦ by
  have hckF := hc k hk; have hsc := (FermiCurve.isStrictlyConvex_iff.mp hconv).2.2
  have hne : c - k ≠ k := fun heq ↦ by
    let q := F.antipodal k; have hqF := F.antipodal_mem hconv hk
    have h1 := hsc k hk q hqF (F.antipodal_ne_self hconv hk).symm
    have h2 := hsc k hk (c - q) (hc q hqF) fun h ↦ F.antipodal_ne_self hconv hk
      (by change q = k; rw [← heq, congrArg (c - ·) h, sub_sub_cancel])
    rw [show c = k + k from (eq_add_of_sub_eq heq).trans (by abel),
      show k + k - q - k = -(q - k) by abel, inner_neg_left] at h2; linarith
  let s₀ := F.arcParam k
  have hloc : IsLocalMax (fun t ↦ ⟪F.param (s₀ + t) - k, F.inwardNormal (c - k)⟫_ℝ) 0 :=
    Metric.eventually_nhds_iff.mpr ⟨F.length, F.length_pos, fun t ht ↦ by
      by_cases ht0 : t = 0
      · simp [ht0, s₀, F.param_arcParam hk]
      · have hps : F.param (s₀ + t) ≠ k := fun heq ↦ param_period_gap_ne (s₁ := s₀)
          (s₂ := s₀ + t) (by dsimp [s₀]; simp [ht0]) (by simpa [s₀, Real.dist_eq] using ht)
          (heq.trans (F.param_arcParam hk).symm)
        have hpos := hsc (c - k) hckF (c - F.param (s₀ + t)) (hc _ (F.param_mem _))
          (Ne.symm fun h ↦ hps (sub_right_inj.mp h))
        rw [show c - F.param (s₀ + t) - (c - k) = -(F.param (s₀ + t) - k) by abel,
          inner_neg_left] at hpos; simpa [s₀, F.param_arcParam hk] using hpos.le⟩
  have hp : HasDerivAt (fun t ↦ F.param (s₀ + t)) (F.unitTangent k) 0 := by
    have h1 := (F.differentiable_param (s₀ + 0)).hasDerivAt.scomp 0
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_add s₀ : HasDerivAt (fun x : ℝ ↦ s₀ + x) 1 0)
    rwa [Function.comp_def, add_zero, one_smul, ← F.unitTangent_param,
      show F.param s₀ = k from F.param_arcParam hk] at h1
  have hd_g := ((hp.sub_const k).inner ℝ (hasDerivAt_const 0 (F.inwardNormal (c - k)))).deriv
  have hexp := F.orthonormal_expansion (c - k) (F.unitTangent k)
  rw [show ⟪F.unitTangent k, F.inwardNormal (c - k)⟫_ℝ = 0 by
      simpa [inner_zero_right] using hd_g.symm.trans hloc.deriv_eq_zero,
    zero_smul, add_zero] at hexp
  have hc_ne : ⟪F.unitTangent k, F.unitTangent (c - k)⟫_ℝ ≠ 0 :=
    fun h0 ↦ F.unitTangent_ne_zero k (by rwa [h0, zero_smul] at hexp)
  exact (F.eq_antipodal_of_isAntipodal hconv
    (FermiCurve.isAntipodal_iff.mpr ⟨hckF, hk, hne.symm, _, hc_ne, hexp⟩).symm).symm

private lemma eq_smul_of_inner_rot90_eq_zero {u v : Plane} (hv : v ≠ 0)
    (h : ⟪u, rot90 v⟫_ℝ = 0) : ∃ α : ℝ, u = α • v := by
  refine ⟨⟪u, v⟫_ℝ / ‖v‖ ^ 2, ?_⟩
  have hnorm : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, sq]
  have hrot : u 0 * v 1 - u 1 * v 0 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, rot90_apply_zero, rot90_apply_one] at h
    linarith
  have hin : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, Fin.sum_univ_two, mul_comm]
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, PiLp.smul_apply, smul_eq_mul,
    hnorm, hin] <;> field_simp [hnorm ▸ pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)]
  · linear_combination v 1 * hrot
  · linear_combination -v 0 * hrot

private lemma absurd_convex_comb_inward {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {p₁ p₂ p₃ w : Plane} (hp₁ : p₁ ∈ F) (hp₂ : p₂ ∈ F) (hp₃ : p₃ ∈ F)
    (h₁₂ : p₁ ≠ p₂) (h₃₂ : p₃ ≠ p₂) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hcomb : (1 - t) • (p₁ - p₂) + t • (p₃ - p₂) = w) (hw : ⟪w, F.inwardNormal p₂⟫_ℝ ≤ 0) :
    False :=
  let hsc := (FermiCurve.isStrictlyConvex_iff.mp hconv).2.2
  have h1 := hsc p₂ hp₂ p₁ hp₁ h₁₂.symm; have h3 := hsc p₂ hp₂ p₃ hp₃ h₃₂.symm
  have hin := congr_arg (fun u ↦ ⟪u, F.inwardNormal p₂⟫_ℝ) hcomb
  by rw [inner_add_left, real_inner_smul_left, real_inner_smul_left] at hin; nlinarith

private lemma three_collinear_absurd {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    {k₁ v : Plane} (hv : v ≠ 0) {s₁ s₂ s₃ : ℝ} (h12 : s₁ < s₂) (h23 : s₂ < s₃)
    (hp1 : k₁ + s₁ • v ∈ F) (hp2 : k₁ + s₂ • v ∈ F) (hp3 : k₁ + s₃ • v ∈ F) : False := by
  let t := (s₂ - s₁) / (s₃ - s₁); have h13 : 0 < s₃ - s₁ := sub_pos.mpr (h12.trans h23)
  have hne {a b : ℝ} (hab : a ≠ b) : k₁ + a • v ≠ k₁ + b • v :=
    fun h ↦ hab (smul_left_injective ℝ hv (add_left_cancel h))
  refine absurd_convex_comb_inward hconv hp1 hp2 hp3 (hne h12.ne) (hne h23.ne')
    (div_pos (sub_pos.mpr h12) h13) ((div_lt_one h13).mpr (sub_lt_sub_right h23 _)) (w := 0) ?_
    (by simp)
  have hc : (1 - t) * (s₁ - s₂) + t * (s₃ - s₂) = 0 := by dsimp [t]; field_simp [h13.ne']; ring
  rw [show (1 - t) • ((k₁ + s₁ • v) - (k₁ + s₂ • v)) + t • ((k₁ + s₃ • v) - (k₁ + s₂ • v)) =
    ((1 - t) * (s₁ - s₂) + t * (s₃ - s₂)) • v by module, hc, zero_smul]

/-- Central-symmetry parallelogram bound (`C = 2`): for a centrally symmetric strictly convex
Fermi curve `F`, away from `diagProd F ∪ antipodalGraphProd F`, every fiber of `sumMap` has
cardinality at most `2`. -/
theorem parallelogram_centrallySymmetric {F : FermiCurve} (hconv : F.IsStrictlyConvex)
    (hcs : F.IsCentrallySymmetric) :
    ∃ X : Set ProdPlane, X ⊆ prodCurve F F ∧ MeasurableSet X ∧
      μHE[2] (prodCurve F F \ X) = 0 ∧
      ∀ E : Set ProdPlane, E ⊆ X → ∀ q : Plane,
        fiberMultiplicity sumMap E q ≤ 2 ∧ (E ∩ sumMap ⁻¹' {q}).Finite ∧
          (E ∩ sumMap ⁻¹' {q}).ncard ≤ 2 := by
  obtain ⟨c, hc⟩ := FermiCurve.isCentrallySymmetric_iff.mp hcs
  have ha_eq := antipodal_eq_sub_of_isCentrallySymmetric hconv hc
  let Y := (prodCurve F F ∩ diagProd F) ∪ (prodCurve F F ∩ antipodalGraphProd F)
  let X := prodCurve F F \ (diagProd F ∪ antipodalGraphProd F)
  refine ⟨X, sdiff_subset, (show X = prodCurve F F \ Y by ext z; simp [X, Y]; tauto) ▸
      (measurableSet_prodCurve F F).diff
        (((measurableSet_prodCurve F F).inter (isClosed_diagProd F).measurableSet).union
          (antipodalGraphProd_compact_and_null F hconv).1.isClosed.measurableSet),
    (show prodCurve F F \ X = Y by ext z; simp [X, Y]; tauto) ▸ measure_union_null
      (euclideanHausdorffMeasure_diagProd_eq_zero F)
      (euclideanHausdorffMeasure_antipodalGraphProd_eq_zero hconv), fun E hEX q ↦ ?_⟩
  let S_q := X ∩ sumMap ⁻¹' {q}
  have hS_bd : S_q.Finite ∧ S_q.ncard ≤ 2 := by
    by_cases hqc : q = c
    · have hempty : S_q = ∅ := eq_empty_of_forall_notMem fun z ⟨⟨hzF, hnot⟩, hsum⟩ ↦
        hnot (Or.inr (mem_antipodalGraphProd.mpr (ha_eq _ (mem_prodCurve.mp hzF).1 ▸
          eq_sub_of_add_eq' (hqc ▸ (sumMap_apply z ▸ hsum)))))
      exact ⟨hempty ▸ finite_empty, by rw [hempty]; simp⟩
    · let v := q - c; let w := rot90 v; have hv0 : v ≠ 0 := sub_ne_zero.mpr hqc
      have hkv {z : ProdPlane} (hz : z ∈ S_q) : z.fst - v ∈ F := by
        rw [show z.fst - v = c - z.snd by
          dsimp [v]; rw [← (sumMap_apply z ▸ hz.2 : z.fst + z.snd = q)]; abel]
        exact hc _ (mem_prodCurve.mp hz.1.1).2
      let h : ProdPlane → ℝ := fun z ↦ ⟪z.fst, w⟫_ℝ
      have h_inj : InjOn h S_q := fun z₁ hz₁ z₂ hz₂ hh ↦ by_contra fun hne ↦ by
        have hz1a := (mem_prodCurve.mp hz₁.1.1).1; have hz2a := (mem_prodCurve.mp hz₂.1.1).1
        have hfst_ne : z₁.fst ≠ z₂.fst := fun hfe ↦ hne <| (WithLp.equiv 2 _).injective
          (Prod.ext hfe <| by
            have h1 : z₁.fst + z₁.snd = q := hz₁.2
            have h2 : z₂.fst + z₂.snd = q := hz₂.2
            rw [hfe] at h1
            exact add_left_cancel (h1.trans h2.symm))
        obtain ⟨lam, hlam⟩ := eq_smul_of_inner_rot90_eq_zero hv0
          (by rw [inner_sub_left]; exact sub_eq_zero.mpr hh.symm)
        have hlam_ne : lam ≠ 0 := fun h0 ↦
          hfst_ne (sub_eq_zero.mp (by rwa [h0, zero_smul] at hlam)).symm
        have hz2_eq : z₂.fst = z₁.fst + lam • v := eq_add_of_sub_eq' hlam
        have hm1F : z₁.fst + (-1 : ℝ) • v ∈ F := by
          simpa [neg_one_smul, sub_eq_add_neg] using hkv hz₁
        have h0F : z₁.fst + (0 : ℝ) • v ∈ F := by simpa using hz1a
        rcases lt_trichotomy lam (-1) with hlt1 | rfl | hgt1
        · exact three_collinear_absurd hconv hv0 hlt1 (by norm_num) (hz2_eq ▸ hz2a) hm1F h0F
        · exact three_collinear_absurd hconv hv0 (by norm_num : (-2 : ℝ) < -1) (by norm_num)
            (by rw [show z₁.fst + (-2 : ℝ) • v = z₂.fst - v by rw [hz2_eq]; module]
                exact hkv hz₂) hm1F h0F
        · rcases lt_or_gt_of_ne hlam_ne with hneg | hpos
          · exact three_collinear_absurd hconv hv0 hgt1 hneg hm1F (hz2_eq ▸ hz2a) h0F
          · exact three_collinear_absurd hconv hv0 (by norm_num : (-1 : ℝ) < 0) hpos
              hm1F h0F (hz2_eq ▸ hz2a)
      have hno3 {z₁ z₂ z₃ : ProdPlane} (hz₁ : z₁ ∈ S_q) (hz₂ : z₂ ∈ S_q) (hz₃ : z₃ ∈ S_q)
          (h12 : h z₁ < h z₂) (h23 : h z₂ < h z₃) : False := by
        let k₁ := z₁.fst; let k₂ := z₂.fst; let k₃ := z₃.fst
        have hk₁ := (mem_prodCurve.mp hz₁.1.1).1; have hk₂ := (mem_prodCurve.mp hz₂.1.1).1
        have hk₃ := (mem_prodCurve.mp hz₃.1.1).1; let t := (h z₂ - h z₁) / (h z₃ - h z₁)
        have h13 : 0 < h z₃ - h z₁ := sub_pos.mpr (h12.trans h23)
        have ht0 := div_pos (sub_pos.mpr h12) h13
        have ht1 : t < 1 := (div_lt_one h13).mpr (sub_lt_sub_right h23 _)
        obtain ⟨α, hα⟩ := eq_smul_of_inner_rot90_eq_zero hv0
          (u := (1 - t) • (k₁ - k₂) + t • (k₃ - k₂)) (by
            have : ⟪(1 - t) • (k₁ - k₂) + t • (k₃ - k₂), w⟫_ℝ =
                (1 - t) * (h z₁ - h z₂) + t * (h z₃ - h z₂) := by
              simp only [h, k₁, k₂, k₃, inner_add_left, inner_sub_left, real_inner_smul_left]
            rw [this]; dsimp [t]; field_simp [h13.ne']; ring)
        have hkv_ne : k₂ - v ≠ k₂ := fun h' ↦ hv0 (sub_eq_self.mp h')
        have hsc := (FermiCurve.isStrictlyConvex_iff.mp hconv).2.2
        rcases le_or_gt 0 α with hα_nn | hα_neg
        · exact absurd_convex_comb_inward hconv hk₁ hk₂ hk₃ (fun h' ↦ h12.ne (by simp [h, h']))
            (fun h' ↦ h23.ne (by simp [h, h'])) ht0 ht1 hα (by
              have hpos := hsc k₂ hk₂ (k₂ - v) (hkv hz₂) hkv_ne.symm
              rw [show (k₂ - v) - k₂ = -v by abel, inner_neg_left] at hpos
              rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hα_nn (by linarith))
        · exact absurd_convex_comb_inward hconv (hkv hz₁) (hkv hz₂) (hkv hz₃)
            (by simpa [sub_left_inj] using fun h' ↦ h12.ne (by simp [h, h']))
            (by simpa [sub_left_inj] using fun h' ↦ h23.ne (by simp [h, h'])) ht0 ht1 (w := α • v)
            (by rw [← hα]; module) (by
              have hpos := hsc (k₂ - v) (hkv hz₂) k₂ hk₂ hkv_ne
              rw [show k₂ - (k₂ - v) = v by abel] at hpos
              rw [real_inner_smul_left]; exact mul_nonpos_of_nonpos_of_nonneg hα_neg.le hpos.le)
      have hnot3 (T : Finset ProdPlane) (hTS : (↑T : Set ProdPlane) ⊆ S_q) : T.card ≤ 2 :=
        by_contra fun hgt ↦ by
          obtain ⟨U, hUT, hU⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ T.card)
          let fU := (U.image h).orderEmbOfFin (by rw [Finset.card_image_of_injOn
            (h_inj.mono ((Finset.coe_subset.mpr hUT).trans hTS)), hU])
          choose z hzU hz_eq using fun i : Fin 3 ↦
            Finset.mem_image.mp (Finset.orderEmbOfFin_mem (U.image h) _ i)
          exact hno3 (hTS (hUT (hzU 0))) (hTS (hUT (hzU 1))) (hTS (hUT (hzU 2)))
            (by rw [hz_eq 0, hz_eq 1]; exact fU.strictMono (by decide))
            (by rw [hz_eq 1, hz_eq 2]; exact fU.strictMono (by decide))
      have hfin : S_q.Finite := by_contra fun hinf ↦
        let ⟨T, hTS, _⟩ := Set.Infinite.exists_subset_card_eq hinf 3
        absurd (hnot3 T hTS) (by omega)
      exact ⟨hfin, by rw [Set.ncard_eq_toFinset_card _ hfin]; exact hnot3 hfin.toFinset (by simp)⟩
  have hfinE : (E ∩ sumMap ⁻¹' {q}).Finite := hS_bd.1.subset (inter_subset_inter_left _ hEX)
  have hcardE := (Set.ncard_le_ncard (inter_subset_inter_left _ hEX) hS_bd.1).trans hS_bd.2
  exact ⟨by rw [fiberMultiplicity_eq_ncard_of_finite hfinE]; exact_mod_cast hcardE, hfinE, hcardE⟩

/-! ### Section 5: Remarks 3.1 and 3.2 -/

/-- Remark 3.1: the product of two sector arcs from a sectorization `S` of `F` has strictly
positive `2`-dimensional Hausdorff measure (`l ^ 2 > 0`), so it cannot lie in a null set. -/
theorem remark3_1_sector_prod_pos_measure {F : FermiCurve} {l : ℝ} {S : Set (Set Plane)}
    (hS : F.IsSectorization l S) {s₁ s₂ : Set Plane} (hs₁ : s₁ ∈ S) (hs₂ : s₂ ∈ S)
    {N : Set ProdPlane} (hN : μHE[2] N = 0) :
    ¬ ((WithLp.equiv 2 (Plane × Plane)) ⁻¹'
        ((s₁ ∩ (F : Set Plane)) ×ˢ (s₂ ∩ (F : Set Plane))) ⊆ N) := fun hsub ↦ by
  rcases (FermiCurve.isSectorization_iff.mp hS) with ⟨hl, _, harc, _, _⟩
  have h1 := harc s₁ hs₁; have h2 := harc s₂ hs₂; have h0 := measure_mono_null hsub hN
  rw [euclideanHausdorffMeasure_prodCurve_box h1.measurableSet h2.measurableSet
      h1.subset_carrier h2.subset_carrier, h1.euclideanHausdorffMeasure_eq,
    h2.euclideanHausdorffMeasure_eq] at h0
  exact lt_irrefl 0 (h0 ▸ ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hl).ne'
    (ENNReal.ofReal_pos.mpr hl).ne')

/-- Remark 3.2: for any `C^2` Fermi curve whose antipodal fibers `{k' | F.IsAntipodal k k'}` are
finite at each `k ∈ F`, the antipodal relation `{(k₁, k₂) ∈ F × F | F.IsAntipodal k₁ k₂}` has
`2`-dimensional Hausdorff measure `0`. -/
theorem remark3_2_antipodalRel_null {F : FermiCurve} (hcr : F.IsCr 2)
    (hfin : ∀ k ∈ F, {k' | F.IsAntipodal k k'}.Finite) :
    μHE[2] {z ∈ prodCurve F F | F.IsAntipodal z.fst z.snd} = 0 := by
  have hcd := (FermiCurve.isCr_iff.mp hcr).2.2.continuous_deriv (by norm_num)
  let R : Set (ℝ × ℝ) := (Ico 0 F.length ×ˢ Ico 0 F.length) ∩ {p | p.2 ≠ p.1} ∩
    ({p | deriv F.param p.2 = deriv F.param p.1} ∪
      {p | deriv F.param p.2 = -deriv F.param p.1})
  have hR_meas : MeasurableSet R := ((measurableSet_Ico.prod measurableSet_Ico).inter
    (isOpen_ne_fun continuous_snd continuous_fst).measurableSet).inter
    ((isClosed_eq (hcd.comp continuous_snd) (hcd.comp continuous_fst)).measurableSet.union
      (isClosed_eq (hcd.comp continuous_snd) (hcd.comp continuous_fst).neg).measurableSet)
  have hslice_null (s : ℝ) : (volume : Measure ℝ) (Prod.mk s ⁻¹' R) = 0 := by
    by_cases hs : s ∈ Ico 0 F.length
    · have hfin_pre :
          (Ico 0 F.length ∩ (F.param ⁻¹' {k' | F.IsAntipodal (F.param s) k'})).Finite :=
        ((hfin _ (F.param_mem s)).subset ((image_mono inter_subset_right).trans
          (image_preimage_subset _ _))).of_finite_image (F.injOn_Ico.mono inter_subset_left)
      have hfin_slice : (Prod.mk s ⁻¹' R).Finite :=
        hfin_pre.subset fun t (ht : (s, t) ∈ R) ↦ by
          rcases ht with ⟨⟨⟨_, htm⟩, hts⟩, hpos | hneg⟩
          · have hpos' : deriv F.param t = deriv F.param s := hpos
            exact ⟨htm, FermiCurve.isAntipodal_iff.mpr ⟨F.param_mem s, F.param_mem t,
              fun h ↦ hts (F.injOn_Ico htm hs h), 1, one_ne_zero,
              by simp [F.unitTangent_param, hpos']⟩⟩
          · have hneg' : deriv F.param t = -deriv F.param s := hneg
            exact ⟨htm, FermiCurve.isAntipodal_iff.mpr ⟨F.param_mem s, F.param_mem t,
              fun h ↦ hts (F.injOn_Ico htm hs h), -1, neg_ne_zero.mpr one_ne_zero,
              by simp [F.unitTangent_param, hneg']⟩⟩
      exact hfin_slice.countable.measure_zero _
    · exact (eq_empty_of_forall_notMem fun t (ht : (s, t) ∈ R) ↦ hs ht.1.1.1 :
        Prod.mk s ⁻¹' R = ∅) ▸ measure_empty
  have hS_haus : μHE[2] (planeProdMeasEquiv ⁻¹' R) = 0 := by
    rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2,
      measurePreserving_planeProdMeasEquiv.measure_preimage hR_meas.nullMeasurableSet,
      Measure.volume_eq_prod,
      Measure.measure_prod_null_of_ae_null hR_meas (Filter.Eventually.of_forall hslice_null)]
  have hsub : {z ∈ prodCurve F F | F.IsAntipodal z.fst z.snd} ⊆
      prodCurveParam F F '' (planeProdMeasEquiv ⁻¹' R) := by
    rintro z ⟨hz, ha⟩
    rcases F.param_image_Ico.symm ▸ FermiCurve.mem_coe.mpr (mem_prodCurve.mp hz).1 with ⟨s, hs, hps⟩
    rcases F.param_image_Ico.symm ▸ FermiCurve.mem_coe.mpr (mem_prodCurve.mp hz).2 with ⟨t, ht, hpt⟩
    change F.param s = z.fst at hps; change F.param t = z.snd at hpt
    rw [← hps, ← hpt] at ha; rcases (FermiCurve.isAntipodal_iff.mp ha) with ⟨_, _, hne, _, _, htq⟩
    rw [F.unitTangent_param, F.unitTangent_param] at htq
    have hnorm := congr_arg norm htq
    rw [F.unit_speed, norm_smul, Real.norm_eq_abs, F.unit_speed, mul_one] at hnorm
    have heqv : planeProdMeasEquiv (WithLp.toLp 2 ![s, t]) = (s, t) := rfl
    refine ⟨WithLp.toLp 2 ![s, t], ?_,
      (WithLp.equiv 2 _).injective (Prod.ext (by simp [hps]) (by simp [hpt]))⟩
    rw [mem_preimage, heqv]; refine ⟨⟨⟨hs, ht⟩, fun h ↦ hne (congrArg F.param h)⟩, ?_⟩
    rcases (abs_eq zero_le_one).mp hnorm.symm with rfl | rfl <;> [left; right] <;> simpa using htq
  have hle := ((lipschitzWith_prodCurveParam F F).lipschitzOnWith
    (s := planeProdMeasEquiv ⁻¹' R)).euclideanHausdorffMeasure_image_le 2
  rw [hS_haus, mul_zero] at hle; exact measure_mono_null hsub (nonpos_iff_eq_zero.mp hle)

end Papers.arxiv_2109_02135
