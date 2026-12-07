module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Ygouf, "Isoperiodic Dynamics in
   Rank 1 Affine Invariant Orbifolds", arXiv:2101.01436v1, https://arxiv.org/abs/2101.01436v1, DOI:
   https://doi.org/10.1093/imrn/rnab153. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01436.RankOneIsoperiodic

import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SpinOppenheim
import Mathlib.Analysis.Convex.Basic

/-!
# Relative-Period Rank-1 Cone Model ($g = 1$, $d = 3$)

Concrete `[Nontrivial]` relative-period model (`TorusRelPeriodCone`, $g = 1$, $d = 3$) with
genuine $2$-dimensional relative-period isoperiodic leaves (`torusRelFoliation`), verifying
`IsRankOnePeriodSubmanifold`, leaf nontriviality and separation, closedness of every leaf, and a
negative witness refuting `IsRankOneIsoperiodicOrbifold` on a disconnected trivial-action space.

## Main declarations

- `Papers.arxiv_2101_01436.torusRelPeriodConeOpen`,
  `Papers.arxiv_2101_01436.TorusRelPeriodCone`,
  `Papers.arxiv_2101_01436.torusRelConeArea`,
  `Papers.arxiv_2101_01436.torusRelFoliation`,
  `Papers.arxiv_2101_01436.connectedSpace_unitAreaLocus_torusRelPeriodCone`,
  `Papers.arxiv_2101_01436.isRankOnePeriodSubmanifold_torusRelPeriodCone`,
  `Papers.arxiv_2101_01436.isRankOnePeriodSubmanifold_torusRelPeriodCone_via_affine`,
  `Papers.arxiv_2101_01436.exists_ne_mem_mIsoperiodicLeaf_torusRelPeriodCone`,
  `Papers.arxiv_2101_01436.exists_not_mem_mIsoperiodicLeaf_torusRelPeriodCone`,
  `Papers.arxiv_2101_01436.isClosed_mIsoperiodicLeaf_torusRelPeriodCone`,
  `Papers.arxiv_2101_01436.not_isRankOneIsoperiodicOrbifold_bool_trivial`.

## Source correspondence

- Non-vacuity and sharpness models for Definition 1 and Proposition 1 of
  `isoperiodic_in_rank_1.tex` (`arXiv:2101.01436v1`).

## Formalization notes

None.
-/

public section

noncomputable section

open Dynamics Filter Matrix Set Topology
open scoped Dynamics Manifold MatrixGroups Pointwise

namespace Papers.arxiv_2101_01436

section RelativePeriodModel

/-- Positive-area open period cone `{p : PeriodSpace 3 | 0 < p.1 0 * p.2 1 - p.1 1 * p.2 0}` for
genus `g = 1` with `1`-dimensional complex relative period (`d = 3 = abelianPeriodDim 1 2`). -/
@[expose]
def torusRelPeriodConeOpen : TopologicalSpace.Opens (PeriodSpace 3) :=
  ⟨{p : PeriodSpace 3 | 0 < p.1 0 * p.2 1 - p.1 1 * p.2 0},
    isOpen_lt continuous_const (by fun_prop)⟩

/-- Concrete `3`-complex-dimensional relative-period cone `TorusRelPeriodCone ⊆ PeriodSpace 3`
with genus `1` absolute symplectic area and `2` real relative-period directions. -/
abbrev TorusRelPeriodCone : Type := torusRelPeriodConeOpen

/-- Quadratic symplectic area `p.1 0 * p.2 1 - p.1 1 * p.2 0` on `TorusRelPeriodCone`. -/
@[expose]
def torusRelConeArea (p : TorusRelPeriodCone) : ℝ := p.1.1 0 * p.1.2 1 - p.1.1 1 * p.1.2 0

/-- Definitional formula for `torusRelConeArea`. -/
lemma torusRelConeArea_def (p : TorusRelPeriodCone) :
    torusRelConeArea p = p.1.1 0 * p.1.2 1 - p.1.1 1 * p.1.2 0 := rfl

private lemma torusRelArea_eq_stdSymplectic (p : PeriodSpace 3) :
    p.1 0 * p.2 1 - p.1 1 * p.2 0 =
      stdSymplecticForm 1 (absPeriodLinearProj (by decide : 2 * 1 ≤ 3) p.1)
        (absPeriodLinearProj (by decide : 2 * 1 ≤ 3) p.2) := by
  rw [stdSymplecticForm_def, Fin.sum_univ_one]
  rfl

private lemma torusRelArea_sl2_eq (g : SL(2, ℝ)) (p : PeriodSpace 3) :
    (prodMatTwoRealAct (Fin 3 → ℝ) g.1 p).1 0 * (prodMatTwoRealAct (Fin 3 → ℝ) g.1 p).2 1 -
      (prodMatTwoRealAct (Fin 3 → ℝ) g.1 p).1 1 * (prodMatTwoRealAct (Fin 3 → ℝ) g.1 p).2 0 =
      p.1 0 * p.2 1 - p.1 1 * p.2 0 := by
  have hdet : g.1 0 0 * g.1 1 1 - g.1 0 1 * g.1 1 0 = 1 := by
    have h := g.2; rwa [Matrix.det_fin_two] at h
  simp only [prodMatTwoRealAct_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (p.1 0 * p.2 1 - p.1 1 * p.2 0) * hdet

/-- Nonempty witness on `TorusRelPeriodCone`. -/
scoped instance instNonemptyTorusRelPeriodCone : Nonempty TorusRelPeriodCone :=
  ⟨⟨(![1, 0, 0], ![0, 1, 0]), by simp [torusRelPeriodConeOpen]⟩⟩

/-- Nontriviality witness on `TorusRelPeriodCone`. -/
scoped instance instNontrivialTorusRelPeriodCone : Nontrivial TorusRelPeriodCone :=
  ⟨⟨⟨(![1, 0, 0], ![0, 1, 0]), by simp [torusRelPeriodConeOpen]⟩,
    ⟨(![1, 0, 1], ![0, 1, 0]), by simp [torusRelPeriodConeOpen]⟩,
    fun h ↦ by have h2 := congrArg (fun p : TorusRelPeriodCone ↦ p.1.1 2) h; norm_num at h2⟩⟩

/-- Linear left $\mathrm{SL}_2(\mathbb{R})$-action on `TorusRelPeriodCone`. -/
scoped instance instMulActionSL2TorusRelPeriodCone : MulAction SL(2, ℝ) TorusRelPeriodCone where
  smul g p := ⟨prodMatTwoRealAct (Fin 3 → ℝ) g.1 p.1, by
    change 0 < _; rw [torusRelArea_sl2_eq]; exact p.2⟩
  one_smul p := Subtype.ext <| by change prodMatTwoRealAct (Fin 3 → ℝ) 1 p.1 = p.1; simp
  mul_smul g₁ g₂ p := Subtype.ext <| by
    change prodMatTwoRealAct (Fin 3 → ℝ) (g₁.1 * g₂.1) p.1 =
      prodMatTwoRealAct (Fin 3 → ℝ) g₁.1 (prodMatTwoRealAct (Fin 3 → ℝ) g₂.1 p.1); simp

/-- Positive-scalar radial dilation action on `TorusRelPeriodCone`. -/
scoped instance instMulActionPosRealTorusRelPeriodCone :
    MulAction {r : ℝ // 0 < r} TorusRelPeriodCone where
  smul r p := ⟨((r : ℝ) • p.1.1, (r : ℝ) • p.1.2), by
    change 0 < ((r : ℝ) * p.1.1 0) * ((r : ℝ) * p.1.2 1) -
      ((r : ℝ) * p.1.1 1) * ((r : ℝ) * p.1.2 0)
    have hp : 0 < p.1.1 0 * p.1.2 1 - p.1.1 1 * p.1.2 0 := p.2
    nlinarith [sq_pos_of_pos r.2]⟩
  one_smul p := Subtype.ext <| Prod.ext (one_smul ℝ p.1.1) (one_smul ℝ p.1.2)
  mul_smul r₁ r₂ p := Subtype.ext <| Prod.ext (mul_smul (r₁ : ℝ) (r₂ : ℝ) p.1.1)
    (mul_smul (r₁ : ℝ) (r₂ : ℝ) p.1.2)

private lemma torusRelPeriodCone_chart_apply
    {e : OpenPartialHomeomorph TorusRelPeriodCone (PeriodSpace 3)}
    (he : e ∈ atlas (PeriodSpace 3) TorusRelPeriodCone) (y : TorusRelPeriodCone) : e y = y.1 := by
  obtain ⟨_, rfl⟩ := TopologicalSpace.Opens.chart_eq (s := torusRelPeriodConeOpen) inferInstance he
  rfl

private lemma torusRelPeriodCone_chart_source
    {e : OpenPartialHomeomorph TorusRelPeriodCone (PeriodSpace 3)}
    (he : e ∈ atlas (PeriodSpace 3) TorusRelPeriodCone) : e.source = Set.univ := by
  obtain ⟨_, rfl⟩ := TopologicalSpace.Opens.chart_eq (s := torusRelPeriodConeOpen) inferInstance he
  ext y; simp [OpenPartialHomeomorph.subtypeRestr]

/-- `TorusRelPeriodCone` with `torusRelConeArea` is a $3$-dimensional integral period manifold. -/
scoped instance isIntegralPeriodManifold_torusRelPeriodCone :
    IsIntegralPeriodManifold 3 TorusRelPeriodCone torusRelConeArea where
  isQuadraticConeScaling :=
    { continuous_area := by
        change Continuous (fun p : TorusRelPeriodCone ↦ p.1.1 0 * p.1.2 1 - p.1.1 1 * p.1.2 0)
        fun_prop
      continuousSMul := ⟨Continuous.subtype_mk (by fun_prop) _⟩
      area_pos := fun p ↦ p.2
      area_smul := fun r p ↦ by
        change ((r : ℝ) * p.1.1 0) * ((r : ℝ) * p.1.2 1) -
          ((r : ℝ) * p.1.1 1) * ((r : ℝ) * p.1.2 0) =
          (r : ℝ) ^ 2 * (p.1.1 0 * p.1.2 1 - p.1.1 1 * p.1.2 0); ring }
  continuousSMul_sl2 := ⟨by
    have hfst : Continuous (fun gp : SL(2, ℝ) × TorusRelPeriodCone ↦ gp.2.1.1) := by fun_prop
    have hsnd : Continuous (fun gp : SL(2, ℝ) × TorusRelPeriodCone ↦ gp.2.1.2) := by fun_prop
    have he (i j : Fin 2) :
        Continuous (fun gp : SL(2, ℝ) × TorusRelPeriodCone ↦ gp.1.1 i j) :=
      (continuous_apply_apply i j).comp (continuous_induced_dom.comp continuous_fst)
    exact Continuous.subtype_mk ((((he 0 0).smul hfst).add ((he 0 1).smul hsnd)).prodMk
      (((he 1 0).smul hfst).add ((he 1 1).smul hsnd))) _⟩
  area_sl2_invariant := fun g p ↦ torusRelArea_sl2_eq g p.1
  smul_comm_posReal := fun g r p ↦ Subtype.ext <|
    map_smul (prodMatTwoRealAct (Fin 3 → ℝ) g.1) (r : ℝ) p.1
  integral_transitions := fun e₁ e₂ he₁ he₂ _ _ ↦ ⟨Set.univ, 1, isOpen_univ, trivial, by
      rw [torusRelPeriodCone_chart_source he₁, torusRelPeriodCone_chart_source he₂, inter_univ],
    fun y _ ↦ by
      rw [torusRelPeriodCone_chart_apply he₁, torusRelPeriodCone_chart_apply he₂]; simp⟩
  local_sl2_linear := fun e he _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    ⟨by rw [torusRelPeriodCone_chart_source he]; trivial,
     by rw [torusRelPeriodCone_chart_apply he, torusRelPeriodCone_chart_apply he]; rfl⟩
  local_posReal_linear := fun e he _ _ ↦ Filter.Eventually.of_forall fun _ ↦
    ⟨by rw [torusRelPeriodCone_chart_source he]; trivial,
     by rw [torusRelPeriodCone_chart_apply he, torusRelPeriodCone_chart_apply he]; rfl⟩

/-- Ambient isoperiodic foliation on `unitAreaLocus torusRelConeArea`: two unit-area points lie in
the same ambient leaf iff they share the same absolute genus-$1$ period pair. -/
@[expose]
def torusRelFoliation (x : unitAreaLocus torusRelConeArea) : Set (unitAreaLocus torusRelConeArea) :=
  {y | absPeriodProj (by decide : 2 * 1 ≤ 3) y.1.1 = absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1}

/-- Definitional formula for `torusRelFoliation`. -/
lemma torusRelFoliation_def (x : unitAreaLocus torusRelConeArea) :
    torusRelFoliation x = {y | absPeriodProj (by decide : 2 * 1 ≤ 3) y.1.1 =
      absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1} := rfl

/-- Membership characterization for `torusRelFoliation`. -/
@[simp, grind =] lemma mem_torusRelFoliation_iff {x y : unitAreaLocus torusRelConeArea} :
    y ∈ torusRelFoliation x ↔
      absPeriodProj (by decide : 2 * 1 ≤ 3) y.1.1 =
        absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1 := Iff.rfl

private def torusRelUnitBase (u v : ℝ) : unitAreaLocus torusRelConeArea :=
  ⟨⟨(![1, 0, u], ![0, 1, v]), by simp [torusRelPeriodConeOpen]⟩, by simp [torusRelConeArea]⟩

/-- Connectedness of `unitAreaLocus torusRelConeArea` via the continuous surjection
`SL(2, ℝ) × (ℝ × ℝ) → unitAreaLocus torusRelConeArea`. -/
theorem connectedSpace_unitAreaLocus_torusRelPeriodCone :
    ConnectedSpace (unitAreaLocus torusRelConeArea) := by
  have _ : ConnectedSpace SL(2, ℝ) := connectedSpace_specialLinearGroup 2
  let φ : SL(2, ℝ) × ℝ × ℝ → unitAreaLocus torusRelConeArea := fun p ↦
    ⟨⟨(![p.1.1 0 0, p.1.1 0 1, p.2.1], ![p.1.1 1 0, p.1.1 1 1, p.2.2]), by
      change 0 < p.1.1 0 0 * p.1.1 1 1 - p.1.1 0 1 * p.1.1 1 0
      have hdet := p.1.2; rw [Matrix.det_fin_two] at hdet; rw [hdet]; exact zero_lt_one⟩,
      by change p.1.1 0 0 * p.1.1 1 1 - p.1.1 0 1 * p.1.1 1 0 = 1
         have hdet := p.1.2; rwa [Matrix.det_fin_two] at hdet⟩
  have hval_cont : Continuous (fun g : SL(2, ℝ) ↦ g.1) := continuous_induced_dom
  have hφ_cont : Continuous φ := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      (continuous_pi fun i ↦ ?_) (continuous_pi fun i ↦ ?_)) _) _
    · fin_cases i
      · exact (((continuous_apply_apply (0 : Fin 2) (0 : Fin 2)).comp hval_cont).comp
          continuous_fst)
      · exact (((continuous_apply_apply (0 : Fin 2) (1 : Fin 2)).comp hval_cont).comp
          continuous_fst)
      · exact continuous_fst.comp continuous_snd
    · fin_cases i
      · exact (((continuous_apply_apply (1 : Fin 2) (0 : Fin 2)).comp hval_cont).comp
          continuous_fst)
      · exact (((continuous_apply_apply (1 : Fin 2) (1 : Fin 2)).comp hval_cont).comp
          continuous_fst)
      · exact continuous_snd.comp continuous_snd
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    let B : SL(2, ℝ) :=
      ⟨Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then y.1.1.1 0 else y.1.1.1 1)
        else (if j = 0 then y.1.1.2 0 else y.1.1.2 1),
       by rw [Matrix.det_fin_two]; exact y.2⟩
    refine ⟨(B, y.1.1.1 2, y.1.1.2 2), Subtype.ext <| Subtype.ext ?_⟩
    ext i <;> fin_cases i <;> simp [φ, B]
  rw [connectedSpace_iff_univ, ← hφ_surj.range_eq, ← Set.image_univ]
  exact isConnected_univ.image φ hφ_cont.continuousOn

/-- **Positive `[Nontrivial]` rank-1 period-chart witness**: the $3$-dimensional relative-period
cone `TorusRelPeriodCone` with unit-area locus `M = Set.univ` and ambient absolute-period
foliation `torusRelFoliation` satisfies `IsRankOnePeriodSubmanifold 1 3`. -/
scoped instance isRankOnePeriodSubmanifold_torusRelPeriodCone :
    IsRankOnePeriodSubmanifold 1 3 (by decide) torusRelConeArea torusRelFoliation Set.univ := by
  let instUL := unitAreaSpecialLinearAct torusRelConeArea
    (IsIntegralPeriodManifold.area_sl2_invariant (d := 3) (A := torusRelConeArea))
  refine isRankOnePeriodSubmanifold_of_convex_chart
    (connectedSpace_iff_univ.mp connectedSpace_unitAreaLocus_torusRelPeriodCone) isClosed_univ
    (fun _ _ _ ↦ trivial) (fun _ ↦ rfl) (fun h ↦ by ext z; simp [h.symm])
    (fun B x ↦ by
      ext y; simp only [mem_torusRelFoliation_iff, mem_image]
      constructor
      · intro hy
        refine ⟨instUL.smul B⁻¹ y, ?_, by
          change instUL.smul B (instUL.smul B⁻¹ y) = y
          have h1 : instUL.smul B (instUL.smul B⁻¹ y) = instUL.smul (B * B⁻¹) y :=
            (instUL.mul_smul B B⁻¹ y).symm
          have hone : instUL.smul (1 : SL(2, ℝ)) y = y := instUL.one_smul y
          rw [h1, mul_inv_cancel, hone]⟩
        change absPeriodProj (by decide : 2 * 1 ≤ 3) (instUL.smul B⁻¹ y).1.1 =
          absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1
        have hcoe : (instUL.smul B⁻¹ y).1.1 = prodMatTwoRealAct (Fin 3 → ℝ) B⁻¹.1 y.1.1 := rfl
        have hcoe_x : (instUL.smul B x).1.1 = prodMatTwoRealAct (Fin 3 → ℝ) B.1 x.1.1 := rfl
        rw [hcoe, absPeriodProj_prodMatTwoRealAct]
        change absPeriodProj (by decide : 2 * 1 ≤ 3) y.1.1 =
          absPeriodProj (by decide : 2 * 1 ≤ 3) (instUL.smul B x).1.1 at hy
        rw [hcoe_x, absPeriodProj_prodMatTwoRealAct] at hy
        rw [hy]
        have hmul : (B⁻¹ : SL(2, ℝ)).1 * B.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        change (prodMatTwoRealAct (Fin 2 → ℝ) B⁻¹.1 ∘ₗ
          prodMatTwoRealAct (Fin 2 → ℝ) B.1) (absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1) =
          absPeriodProj (by decide : 2 * 1 ≤ 3) x.1.1
        rw [← prodMatTwoRealAct_mul, hmul, prodMatTwoRealAct_one, LinearMap.id_apply]
      · rintro ⟨z, hz, rfl⟩
        have hcoe_z : (instUL.smul B z).1.1 = prodMatTwoRealAct (Fin 3 → ℝ) B.1 z.1.1 := rfl
        have hcoe_x : (instUL.smul B x).1.1 = prodMatTwoRealAct (Fin 3 → ℝ) B.1 x.1.1 := rfl
        change absPeriodProj (by decide : 2 * 1 ≤ 3) (instUL.smul B z).1.1 =
          absPeriodProj (by decide : 2 * 1 ≤ 3) (instUL.smul B x).1.1
        rw [hcoe_z, hcoe_x, absPeriodProj_prodMatTwoRealAct,
          absPeriodProj_prodMatTwoRealAct, hz])
    (fun e {y₁ y₂} he _ _ habs ↦ by
      have hy₁ : e y₁.1 = y₁.1.1 := torusRelPeriodCone_chart_apply he y₁.1
      have hy₂ : e y₂.1 = y₂.1.1 := torusRelPeriodCone_chart_apply he y₂.1
      rw [hy₁, hy₂] at habs
      exact habs.symm)
    (fun x ↦ ?_)
  let e := chartAt (PeriodSpace 3) x.1.1
  have he : e ∈ atlas (PeriodSpace 3) TorusRelPeriodCone := chart_mem_atlas _ x.1.1
  obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp torusRelPeriodConeOpen.2 x.1.1.1 x.1.1.2
  let U : Set TorusRelPeriodCone := Subtype.val ⁻¹' Metric.ball x.1.1.1 r
  have hUo : IsOpen U := Metric.isOpen_ball.preimage continuous_subtype_val
  have hxU : x.1.1 ∈ U := Metric.mem_ball_self hr
  have hUsrc : U ⊆ e.source := by rw [torusRelPeriodCone_chart_source he]; exact subset_univ _
  have heU_eq : e '' U = Metric.ball x.1.1.1 r := by
    ext z; simp only [mem_image, U, mem_preimage]
    constructor
    · rintro ⟨w, hw, rfl⟩; rwa [torusRelPeriodCone_chart_apply he]
    · intro hz; refine ⟨⟨z, hr_ball hz⟩, hz, ?_⟩
      exact torusRelPeriodCone_chart_apply he ⟨z, hr_ball hz⟩
  have hdim : Module.finrank ℝ ((⊤ : Submodule ℝ (Fin 3 → ℝ)).map
      (absPeriodLinearProj (by decide : 2 * 1 ≤ 3))) = 2 := by
    have hsurj : Function.Surjective (absPeriodLinearProj (by decide : 2 * 1 ≤ 3)) := fun v ↦
      ⟨![v 0, v 1, 0], by ext i; fin_cases i <;> rfl⟩
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
  refine ⟨e, 1, fun _ ↦ ⊤, U, he, Nat.zero_lt_one, hUo, hxU, hUsrc, heU_eq ▸ convex_ball _ _,
    fun _ ↦ hdim, fun _ _ ↦ ⟨fun _ ↦ ⟨0, ⟨trivial, trivial⟩⟩, fun _ ↦ trivial⟩, fun y _ ↦ ?_⟩
  rw [torusRelPeriodCone_chart_apply he y, torusRelConeArea_def, torusRelArea_eq_stdSymplectic]

/-- **Joint satisfiability witness for
`isRankOnePeriodSubmanifold_of_isAffineInvariantSubmanifold`**: the $3$-dimensional relative-period
cone `TorusRelPeriodCone` satisfies all hypotheses of the affine-invariant-submanifold bridge
(`IsAffineInvariantSubmanifold`, `hA_symp`, and guarded non-redundant branch rank condition
`hrank`), yielding `IsRankOnePeriodSubmanifold 1 3`. -/
theorem isRankOnePeriodSubmanifold_torusRelPeriodCone_via_affine :
    IsRankOnePeriodSubmanifold 1 3 (by decide) torusRelConeArea torusRelFoliation Set.univ := by
  refine isRankOnePeriodSubmanifold_of_isAffineInvariantSubmanifold
    (isAffineInvariantSubmanifold_univ (d := 3) (by decide) torusRelConeArea)
    (connectedSpace_iff_univ.mp connectedSpace_unitAreaLocus_torusRelPeriodCone)
    isRankOnePeriodSubmanifold_torusRelPeriodCone.mem_F_self
    isRankOnePeriodSubmanifold_torusRelPeriodCone.F_eq_of_mem
    isRankOnePeriodSubmanifold_torusRelPeriodCone.F_sl2_equivariant
    (fun e {y₁ y₂} he _ _ habs ↦ by
      rw [torusRelPeriodCone_chart_apply he, torusRelPeriodCone_chart_apply he] at habs
      exact habs.symm)
    (fun e he y _ ↦ by
      rw [torusRelPeriodCone_chart_apply he y, torusRelConeArea_def, torusRelArea_eq_stdSymplectic])
    (fun e _ V _ he _ _ _ _ _ j ⟨_, hpU, hpV⟩ ↦ ?_)
  obtain ⟨y, -, rfl⟩ := hpU
  let W : Submodule ℝ (Fin 2 → ℝ) := (V j).map (absPeriodLinearProj (by decide : 2 * 1 ≤ 3))
  have hle : Module.finrank ℝ W ≤ 2 := by
    have h := Submodule.finrank_le W
    simpa [Module.finrank_fin_fun] using h
  have hu : absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).1 ∈ W :=
    Submodule.mem_map_of_mem hpV.1
  have hv : absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).2 ∈ W :=
    Submodule.mem_map_of_mem hpV.2
  have hpos : 0 < stdSymplecticForm 1
      (absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).1)
      (absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).2) := by
    rw [torusRelPeriodCone_chart_apply he y, ← torusRelArea_eq_stdSymplectic]
    exact y.2
  let f : Fin 2 → W :=
    ![⟨absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).1, hu⟩,
      ⟨absPeriodLinearProj (by decide : 2 * 1 ≤ 3) (e y).2, hv⟩]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : c 0 • (f 0 : Fin 2 → ℝ) + c 1 • (f 1 : Fin 2 → ℝ) = 0 := by
      have := congrArg Subtype.val hc
      simpa [Fin.sum_univ_two] using this
    have hc0 : c 0 = 0 := by
      have h0 : stdSymplecticForm 1 (c 0 • (f 0 : Fin 2 → ℝ) + c 1 • (f 1 : Fin 2 → ℝ))
          (f 1 : Fin 2 → ℝ) = 0 := by
        rw [hval, map_zero, LinearMap.zero_apply]
      rw [(stdSymplecticForm 1).add_left, (stdSymplecticForm 1).smul_left,
        (stdSymplecticForm 1).smul_left, stdSymplecticForm_isAlt 1 (f 1 : Fin 2 → ℝ),
        mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_right hpos.ne'
    have hc1 : c 1 = 0 := by
      have h1 : stdSymplecticForm 1 (f 0 : Fin 2 → ℝ)
          (c 0 • (f 0 : Fin 2 → ℝ) + c 1 • (f 1 : Fin 2 → ℝ)) = 0 := by
        rw [hval, map_zero]
      rw [(stdSymplecticForm 1).add_right, (stdSymplecticForm 1).smul_right,
        (stdSymplecticForm 1).smul_right, stdSymplecticForm_isAlt 1 (f 0 : Fin 2 → ℝ),
        mul_zero, zero_add] at h1
      exact (mul_eq_zero.mp h1).resolve_right hpos.ne'
    intro i; fin_cases i <;> assumption
  have hge : 2 ≤ Module.finrank ℝ W := by
    simpa using hli.fintype_card_le_finrank
  exact le_antisymm hle hge

/-- **Nontrivial 2D relative-period leaf witness**: on `TorusRelPeriodCone`, shifting the
relative period coordinate yields two distinct points in the same `mIsoperiodicLeaf`. -/
theorem exists_ne_mem_mIsoperiodicLeaf_torusRelPeriodCone :
    ∃ x y : (Set.univ : Set (unitAreaLocus torusRelConeArea)),
      x ≠ y ∧ y ∈ mIsoperiodicLeaf torusRelFoliation Set.univ x := by
  let x : (Set.univ : Set (unitAreaLocus torusRelConeArea)) :=
    ⟨torusRelUnitBase 0 0, trivial⟩
  let y : (Set.univ : Set (unitAreaLocus torusRelConeArea)) :=
    ⟨torusRelUnitBase 1 0, trivial⟩
  refine ⟨x, y, fun h ↦ by
    have h2 : (torusRelUnitBase 0 0).1.1.1 2 = (torusRelUnitBase 1 0).1.1.1 2 :=
      congrArg (fun z : (Set.univ : Set _) ↦ z.1.1.1.1 2) h
    norm_num [torusRelUnitBase] at h2, ?_⟩
  let γ : unitInterval → (Set.univ : Set (unitAreaLocus torusRelConeArea)) := fun t ↦
    ⟨torusRelUnitBase t.1 0, trivial⟩
  have hγ_cont : Continuous γ := Continuous.subtype_mk
    (Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_subtype_val)
      continuous_const) _) _) _
  have hγ_mem : ∀ t : unitInterval, γ t ∈
      ((↑) : ↑(Set.univ : Set (unitAreaLocus torusRelConeArea)) →
        unitAreaLocus torusRelConeArea) ⁻¹' torusRelFoliation x.1 := fun t ↦ by
    change absPeriodProj (by decide : 2 * 1 ≤ 3) (torusRelUnitBase t.1 0).1.1 =
      absPeriodProj (by decide : 2 * 1 ≤ 3) (torusRelUnitBase 0 0).1.1
    ext i <;> fin_cases i <;> rfl
  exact (isPreconnected_univ.image γ hγ_cont.continuousOn).subset_connectedComponentIn
    ⟨0, trivial, rfl⟩ (by rintro _ ⟨t, _, rfl⟩; exact hγ_mem t) ⟨1, trivial, rfl⟩

/-- **Separation witness across leaves**: on `TorusRelPeriodCone`, there exist two points in
different $\mathcal{M}$-isoperiodic leaves (so the leaf space is nontrivial). -/
theorem exists_not_mem_mIsoperiodicLeaf_torusRelPeriodCone :
    ∃ x y : (Set.univ : Set (unitAreaLocus torusRelConeArea)),
      y ∉ mIsoperiodicLeaf torusRelFoliation Set.univ x := by
  let x : (Set.univ : Set (unitAreaLocus torusRelConeArea)) :=
    ⟨torusRelUnitBase 0 0, trivial⟩
  let y : (Set.univ : Set (unitAreaLocus torusRelConeArea)) :=
    ⟨⟨⟨(![2, 0, 0], ![0, 1 / 2, 0]), by norm_num [torusRelPeriodConeOpen]⟩,
      by norm_num [torusRelConeArea]⟩, trivial⟩
  refine ⟨x, y, fun h ↦ ?_⟩
  have hmem := mIsoperiodicLeaf_subset_preimage torusRelFoliation Set.univ x h
  rw [mem_preimage, mem_torusRelFoliation_iff] at hmem
  have h0 : (2 : ℝ) = 1 := congrArg (fun p : PeriodSpace 2 ↦ p.1 0) hmem
  norm_num at h0

/-- **Closed-leaf witness on `TorusRelPeriodCone`**: every $\mathcal{M}$-isoperiodic leaf in the
$3$-dimensional relative-period cone is closed. -/
theorem isClosed_mIsoperiodicLeaf_torusRelPeriodCone
    (y : (Set.univ : Set (unitAreaLocus torusRelConeArea))) :
    IsClosed (mIsoperiodicLeaf torusRelFoliation Set.univ y) := by
  let F : Set (Set.univ : Set (unitAreaLocus torusRelConeArea)) :=
    Subtype.val ⁻¹' torusRelFoliation y.1
  have hF_closed : IsClosed F := by
    have hcont : Continuous (fun z : (Set.univ : Set (unitAreaLocus torusRelConeArea)) ↦
        absPeriodProj (by decide : 2 * 1 ≤ 3) z.1.1.1) :=
      (continuous_absPeriodProj (by decide : 2 * 1 ≤ 3)).comp
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val))
    exact isClosed_eq hcont continuous_const
  have hyF : y ∈ F := rfl
  rw [mIsoperiodicLeaf_def, connectedComponentIn_eq_image hyF]
  exact hF_closed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- **Negative `[Nontrivial]` witness for `IsRankOneIsoperiodicOrbifold`**: on the discrete
two-point space `Bool` with trivial `SL(2, ℝ)`-action and singleton leaves, connectedness and
local transversality fail. -/
theorem not_isRankOneIsoperiodicOrbifold_bool_trivial :
    let tBool : TopologicalSpace Bool := ⊥
    let actBool : MulAction SL(2, ℝ) Bool :=
      { smul := fun _ b ↦ b, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    ¬ @IsRankOneIsoperiodicOrbifold SL(2, ℝ) _ _ Bool tBool actBool
        (fun b : Bool ↦ ({b} : Set Bool)) := by
  intro tBool actBool hR
  have hconn := @IsRankOneIsoperiodicOrbifold.connectedSpace SL(2, ℝ) _ _ Bool tBool actBool
    (fun b : Bool ↦ ({b} : Set Bool)) hR
  have hopen : IsOpen[tBool] ({true} : Set Bool) := trivial
  have hclosed : IsClosed[tBool] ({true} : Set Bool) := by
    rw [← @isOpen_compl_iff Bool ({true} : Set Bool) tBool]; trivial
  have hclopen : @IsClopen Bool tBool ({true} : Set Bool) := ⟨hclosed, hopen⟩
  have huniv := @IsClopen.eq_univ Bool tBool hconn.toPreconnectedSpace _ hclopen
    ⟨true, mem_singleton true⟩
  have hmem : (false : Bool) ∈ ({true} : Set Bool) := huniv ▸ trivial
  simp at hmem

end RelativePeriodModel

end Papers.arxiv_2101_01436
end
