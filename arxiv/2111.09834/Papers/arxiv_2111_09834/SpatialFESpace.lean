module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehanzeb Chaudhry, Don Estep, Trevor
   Giannini, Zachary Stevens, Simon Tavener, "Error estimation for the time to a threshold value
   in evolutionary partial differential equations", arXiv:2111.09834v3,
   https://arxiv.org/abs/2111.09834, DOI: https://doi.org/10.1007/s10543-023-00947-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09834.SpaceTimeGalerkin
public import TauCeti.Analysis.Sobolev.W1p.Interval.Representative

import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace

/-!
# One-Dimensional Conforming Spatial Finite Element Spaces $V^{q_s}$

Formalization of the one-dimensional conforming piecewise-polynomial spatial finite element spaces
$V^{q_s} \subset H^1(0, D)$ and $V^{q_s}_0 \subset H_0^1(0, D)$ of Section 2.2 of Chaudhry,
Estep, Giannini, Stevens, and Tavener, *"Error estimation for the time to a threshold value in
evolutionary partial differential equations"* (`PDE_NSQOI_BIT.tex`).

## Main declarations

* `spatialPiecewisePoly`, `spatialPiecewisePoly_def`, `mem_spatialPiecewisePoly_iff`,
  `spatialPiecewisePoly_mono_degree`: continuous piecewise-polynomial functions of degree `q_s`
  on a 1D subdivision `x_mesh`.
* `spatialFESpace`, `spatialFESpace_def`, `mem_spatialFESpace_iff`, `spatialFESpace_mono_degree`:
  conforming `H^1(0, D)` spatial finite element subspace.
* `spatialFEZeroSpace`, `spatialFEZeroSpace_def`, `mem_spatialFEZeroSpace_iff`,
  `spatialFEZeroSpace_mono_degree`: conforming `H_0^1(0, D)` spatial finite element subspace.
* `existsUnique_mem_spatialFESpace_of_mem_spatialPiecewisePoly`,
  `existsUnique_mem_spatialFEZeroSpace_iff`: unique Sobolev lifting theorems for continuous
  piecewise-polynomial data on `[0, D]`.
* `exists_spatialFESpace_strict_mono_witness`: strict degree-monotonicity witnesses for
  `spatialFESpace` (`q = 0 < 1`) and `spatialFEZeroSpace` (`q = 1 < 2`).

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 2.2` (`V^{q_s}`, line 137).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set TopologicalSpace
open scoped Polynomial

section SpatialFE

/-- Continuous piecewise-polynomial space `V^{q_s}` of degree `q_s` on the 1D mesh `x_mesh`. -/
def spatialPiecewisePoly (q_s : ℕ) {N_x : ℕ} (x_mesh : Fin (N_x + 1) → ℝ) : Submodule ℝ (ℝ → ℝ) :=
  spaceTimeTrialSpace (⊤ : Submodule ℝ ℝ) q_s x_mesh
    (fun n ↦ uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s)

theorem spatialPiecewisePoly_def (q_s : ℕ) {N_x : ℕ} (x_mesh : Fin (N_x + 1) → ℝ) :
    spatialPiecewisePoly q_s x_mesh = spaceTimeTrialSpace (⊤ : Submodule ℝ ℝ) q_s x_mesh
      (fun n ↦ uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s) := by rfl

@[simp, grind =]
theorem mem_spatialPiecewisePoly_iff {q_s N_x : ℕ} {x_mesh : Fin (N_x + 1) → ℝ} {g : ℝ → ℝ} :
    g ∈ spatialPiecewisePoly q_s x_mesh ↔ ContinuousOn g (Set.Icc (x_mesh 0)
      (x_mesh (Fin.last N_x))) ∧ ∀ n : Fin N_x, ∃ w ∈ slabSpace (⊤ : Submodule ℝ ℝ) q_s
      (uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s),
      Set.EqOn g w (Set.Icc (x_mesh n.castSucc) (x_mesh n.succ)) := by
  rw [spatialPiecewisePoly_def, mem_spaceTimeTrialSpace_iff]

/-- Degree monotonicity `spatialPiecewisePoly q₁ x_mesh ≤ spatialPiecewisePoly q₂ x_mesh`. -/
theorem spatialPiecewisePoly_mono_degree {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {N_x : ℕ}
    {x_mesh : Fin (N_x + 1) → ℝ} (hx : StrictMono x_mesh) :
    spatialPiecewisePoly q₁ x_mesh ≤ spatialPiecewisePoly q₂ x_mesh := fun _ hu ↦ by
  obtain ⟨hc, hs⟩ := mem_spatialPiecewisePoly_iff.mp hu
  exact mem_spatialPiecewisePoly_iff.mpr ⟨hc, fun n ↦
    let ⟨w, hw, heq⟩ := hs n
    let hlt := hx n.castSucc_lt_succ
    ⟨w, slabSpace_mono_degree ⊤ hq (uniformSlabNodes_injective hlt q₁)
      (uniformSlabNodes_injective hlt q₂) hw, heq⟩⟩

/-- Conforming `H¹(0, D)` subspace of continuous piecewise polynomials of degree `q_s`. -/
def spatialFESpace {D : ℝ} (hD : 0 < D) (q_s : ℕ) {N_x : ℕ} (x_mesh : Fin (N_x + 1) → ℝ) :
    Submodule ℝ (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2) :=
  (spatialPiecewisePoly q_s x_mesh).comap
    ({ toFun := fun u x ↦ TauCeti.W1p.intervalRepresentativeL hD u (Set.projIcc 0 D hD.le x)
       map_add' := fun _ _ ↦ by ext; simp
       map_smul' := fun _ _ ↦ by ext; simp } :
      TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2 →ₗ[ℝ] (ℝ → ℝ))

theorem spatialFESpace_def {D : ℝ} (hD : 0 < D) (q_s : ℕ) {N_x : ℕ} (x_mesh : Fin (N_x + 1) → ℝ) :
    (spatialFESpace hD q_s x_mesh : Set (TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)) =
      {u | (fun x ↦ TauCeti.W1p.intervalRepresentativeL hD u
        (Set.projIcc 0 D hD.le x)) ∈ spatialPiecewisePoly q_s x_mesh} := by rfl

@[simp, grind =]
theorem mem_spatialFESpace_iff {D : ℝ} {hD : 0 < D} {q_s N_x : ℕ}
    {x_mesh : Fin (N_x + 1) → ℝ} {u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2} :
    u ∈ spatialFESpace hD q_s x_mesh ↔ (fun x ↦ TauCeti.W1p.intervalRepresentativeL hD u
      (Set.projIcc 0 D hD.le x)) ∈ spatialPiecewisePoly q_s x_mesh := by rfl

/-- Degree monotonicity `spatialFESpace hD q₁ x_mesh ≤ spatialFESpace hD q₂ x_mesh`. -/
theorem spatialFESpace_mono_degree {D : ℝ} (hD : 0 < D) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {N_x : ℕ}
    {x_mesh : Fin (N_x + 1) → ℝ} (hx : StrictMono x_mesh) :
    spatialFESpace hD q₁ x_mesh ≤ spatialFESpace hD q₂ x_mesh :=
  fun _ hu ↦ mem_spatialFESpace_iff.mpr
    (spatialPiecewisePoly_mono_degree hq hx (mem_spatialFESpace_iff.mp hu))

/-- Conforming `H₀¹(0, D)` subspace obtained by pulling back `spatialFESpace` along
`W₀^{1,2}(0, D) →ₗ[ℝ] W^{1,2}(0, D)`. -/
def spatialFEZeroSpace {D : ℝ} (hD : 0 < D) (q_s : ℕ) {N_x : ℕ} (x_mesh : Fin (N_x + 1) → ℝ) :
    Submodule ℝ (TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2) :=
  (spatialFESpace hD q_s x_mesh).comap
    (TauCeti.w1p0Submodule volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2).toSubmodule.subtype

theorem spatialFEZeroSpace_def {D : ℝ} (hD : 0 < D) (q_s : ℕ) {N_x : ℕ}
    (x_mesh : Fin (N_x + 1) → ℝ) : spatialFEZeroSpace hD q_s x_mesh = (spatialFESpace hD q_s
      x_mesh).comap (TauCeti.w1p0Submodule volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩
        2).toSubmodule.subtype := by rfl

@[simp, grind =]
theorem mem_spatialFEZeroSpace_iff {D : ℝ} {hD : 0 < D} {q_s N_x : ℕ}
    {x_mesh : Fin (N_x + 1) → ℝ} {u : TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2} :
    u ∈ spatialFEZeroSpace hD q_s x_mesh ↔ (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D,
      isOpen_Ioo⟩ 2) ∈ spatialFESpace hD q_s x_mesh := by rfl

/-- Degree monotonicity `spatialFEZeroSpace hD q₁ x_mesh ≤ spatialFEZeroSpace hD q₂ x_mesh`. -/
theorem spatialFEZeroSpace_mono_degree {D : ℝ} (hD : 0 < D) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂) {N_x : ℕ}
    {x_mesh : Fin (N_x + 1) → ℝ} (hx : StrictMono x_mesh) :
    spatialFEZeroSpace hD q₁ x_mesh ≤ spatialFEZeroSpace hD q₂ x_mesh :=
  fun _ hu ↦ mem_spatialFEZeroSpace_iff.mpr
    (spatialFESpace_mono_degree hD hq hx (mem_spatialFEZeroSpace_iff.mp hu))

/-- Every `g ∈ spatialPiecewisePoly q_s x_mesh` lifts to a unique `u ∈ spatialFESpace` agreeing
with `g` on `[0, D]`. -/
theorem existsUnique_mem_spatialFESpace_of_mem_spatialPiecewisePoly
    {D : ℝ} (hD : 0 < D) {q_s N_x : ℕ} {x_mesh : Fin (N_x + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x_mesh 0 D) {g : ℝ → ℝ}
    (hg : g ∈ spatialPiecewisePoly q_s x_mesh) :
    ∃! u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2, u ∈ spatialFESpace hD q_s x_mesh ∧
      ∀ x : Set.Icc 0 D, TauCeti.W1p.intervalRepresentativeL hD u x = g x := by
  have hg' := mem_spatialPiecewisePoly_iff.mp hg
  have hsub : ∀ n : Fin N_x, Set.Icc (x_mesh n.castSucc) (x_mesh n.succ) ⊆ Set.Icc 0 D :=
    fun n ↦ Set.Icc_subset_Icc (hx.isIntervalSubdivision.apply_zero ▸
      (hx.isIntervalSubdivision.mem_Icc n.castSucc).1)
      (hx.isIntervalSubdivision.apply_last ▸ (hx.isIntervalSubdivision.mem_Icc n.succ).2)
  choose c hc using show ∀ n : Fin N_x, ∃ c : Fin (q_s + 1) → ℝ, Set.EqOn g (slabExpansion
      (uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s) c)
      (Set.Icc (x_mesh n.castSucc) (x_mesh n.succ)) from fun n ↦ by
    obtain ⟨_, hw, he⟩ := hg'.2 n
    obtain ⟨c, -, rfl⟩ := mem_slabSpace_iff.mp hw
    exact ⟨c, he⟩
  have hd : ∀ n : Fin N_x, ∀ x ∈ Set.Ioo (x_mesh n.castSucc) (x_mesh n.succ), HasDerivAt g
      (slabTimeDeriv (uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s) (c n) x) x :=
    fun n x hxI ↦ (hasDerivAt_slabExpansion _ (c n) x).congr_of_eventuallyEq
      (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hxI) fun y hy ↦ hc n (Ioo_subset_Icc_self hy))
  let U : Set ℝ := ⋃ n : Fin N_x, Set.Ioo (x_mesh n.castSucc) (x_mesh n.succ)
  have hIoo_sub : Set.Ioo 0 D \ Set.range x_mesh ⊆ U := fun x ⟨hxI, hx_not⟩ ↦ by
    have hxIoc := Ioo_subset_Ioc_self hxI
    rw [← hx.isIntervalSubdivision.iUnion_Ioc_castSucc_succ, Set.mem_iUnion] at hxIoc
    obtain ⟨n, hn⟩ := hxIoc
    exact Set.mem_iUnion.mpr ⟨n, ⟨hn.1, lt_of_le_of_ne hn.2 fun h ↦ hx_not ⟨n.succ, h.symm⟩⟩⟩
  have hU_sub : U ⊆ Set.Ioo 0 D := Set.iUnion_subset fun n _ hxI ↦
    ⟨lt_of_le_of_lt (hx.isIntervalSubdivision.apply_zero ▸
      (hx.isIntervalSubdivision.mem_Icc n.castSucc).1) hxI.1, lt_of_lt_of_le hxI.2
      (hx.isIntervalSubdivision.apply_last ▸ (hx.isIntervalSubdivision.mem_Icc n.succ).2)⟩
  have hU_ae : U =ᵐ[volume] Set.Ioo 0 D := by
    rw [MeasureTheory.ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_eq_empty.mpr hU_sub).subset (by simp),
      measure_mono_null (fun _ ⟨h1, h2⟩ ↦ by_contra fun hn ↦ h2 (hIoo_sub ⟨h1, hn⟩))
        ((Set.countable_range x_mesh).measure_zero _)⟩
  choose B hB0 hB using show ∀ n : Fin N_x, ∃ B ≥ 0, ∀ x ∈ Set.Icc (x_mesh n.castSucc)
      (x_mesh n.succ), ‖slabTimeDeriv (uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s)
      (c n) x‖ ≤ B from fun n ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_slabTimeDeriv _ (c n)).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hxI ↦ (hB x hxI).trans (le_max_left _ _)⟩
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) D)) := ⟨by simp⟩
  have h_memLp : MemLp (deriv g) 2 (volume.restrict (Set.Ioo 0 D)) := by
    refine MemLp.of_bound ?_ (∑ n : Fin N_x, B n) ?_
    · rw [← Measure.restrict_congr_set hU_ae]; dsimp only [U]; rw [aestronglyMeasurable_iUnion_iff]
      intro n
      refine (continuous_slabTimeDeriv (uniformSlabNodes (x_mesh n.castSucc) (x_mesh n.succ) q_s)
        (c n)).aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hxI; exact (hd n x hxI).deriv.symm
    · filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae
        ((Set.countable_range x_mesh).ae_notMem volume)] with x hxI hx_not
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hIoo_sub ⟨hxI, hx_not⟩); rw [(hd n x hn).deriv]
      exact (hB n x (Ioo_subset_Icc_self hn)).trans
        (Finset.single_le_sum (fun m _ ↦ hB0 m) (Finset.mem_univ n))
  have hg_ac : AbsolutelyContinuousOnInterval g 0 D := by
    refine (by rw [uIcc_of_le hD.le]; simpa only [hx.isIntervalSubdivision.apply_zero,
        hx.isIntervalSubdivision.apply_last] using hg'.1 : ContinuousOn g (uIcc 0 D))
      |>.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (Set.countable_range x_mesh)
      (fun x ⟨hxI, hx_not⟩ ↦ ?_)
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hD.le).mpr (h_memLp.integrable one_le_two))
    rw [min_eq_left hD.le, max_eq_right hD.le] at hxI
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hIoo_sub ⟨hxI, hx_not⟩)
    exact (hd n x hn).deriv ▸ hd n x hn
  obtain ⟨u, hu, hu_uniq⟩ := TauCeti.W1p.existsUnique_intervalRepresentativeL_eq hD hg_ac h_memLp
  refine ⟨u, ⟨mem_spatialFESpace_iff.mpr (mem_spatialPiecewisePoly_iff.mpr ⟨?_, fun n ↦ ?_⟩), hu⟩,
    fun v ⟨_, hv⟩ ↦ hu_uniq v hv⟩
  · rw [hx.isIntervalSubdivision.apply_zero, hx.isIntervalSubdivision.apply_last]
    exact ((TauCeti.W1p.intervalRepresentativeL hD u).continuous.comp
      continuous_projIcc).continuousOn
  · obtain ⟨w, hw, heq⟩ := hg'.2 n; refine ⟨w, hw, fun x hxI ↦ ?_⟩
    dsimp only; rw [Set.projIcc_of_mem hD.le (hsub n hxI), hu ⟨x, hsub n hxI⟩, heq hxI]

/-- A piecewise polynomial `g ∈ spatialPiecewisePoly q_s x_mesh` lifts to a unique element of
`spatialFEZeroSpace hD q_s x_mesh` iff `g 0 = 0 ∧ g D = 0`. -/
theorem existsUnique_mem_spatialFEZeroSpace_iff
    {D : ℝ} (hD : 0 < D) {q_s N_x : ℕ} {x_mesh : Fin (N_x + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x_mesh 0 D) {g : ℝ → ℝ}
    (hg : g ∈ spatialPiecewisePoly q_s x_mesh) :
    (∃! u : TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2,
      u ∈ spatialFEZeroSpace hD q_s x_mesh ∧ ∀ x : Set.Icc 0 D, TauCeti.W1p.intervalRepresentativeL
        hD (u : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2) x = g x) ↔
      g 0 = 0 ∧ g D = 0 := by
  refine ⟨fun ⟨u, ⟨_, hu⟩, _⟩ ↦ ?_, fun ⟨hg0, hgD⟩ ↦ ?_⟩
  · have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule hD u.2
    rw [TauCeti.W1p.intervalTraceL_apply] at htr
    exact ⟨(hu ⟨0, Set.left_mem_Icc.mpr hD.le⟩).symm.trans (congrArg Prod.fst htr),
      (hu ⟨D, Set.right_mem_Icc.mpr hD.le⟩).symm.trans (congrArg Prod.snd htr)⟩
  · obtain ⟨u, ⟨hu_fe, hu_eq⟩, hu_uniq⟩ :=
      existsUnique_mem_spatialFESpace_of_mem_spatialPiecewisePoly hD hx hg
    have hu_tr : TauCeti.W1p.intervalTraceL hD u = 0 := by
      rw [TauCeti.W1p.intervalTraceL_apply]
      exact Prod.ext ((hu_eq ⟨0, Set.left_mem_Icc.mpr hD.le⟩).trans hg0)
        ((hu_eq ⟨D, Set.right_mem_Icc.mpr hD.le⟩).trans hgD)
    exact ⟨⟨u, (TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero (by simp) hD u).mpr hu_tr⟩,
      ⟨mem_spatialFEZeroSpace_iff.mpr hu_fe, hu_eq⟩, fun v ⟨hv_fe, hv_eq⟩ ↦ Subtype.ext
        (hu_uniq (v : TauCeti.W1p volume ⟨Set.Ioo (0 : ℝ) D, isOpen_Ioo⟩ 2)
          ⟨mem_spatialFEZeroSpace_iff.mp hv_fe, hv_eq⟩)⟩

end SpatialFE

section Witness

private lemma lagrange_basis_zero_eq_C :
    ∃ C : ℝ, Lagrange.basis Finset.univ (uniformSlabNodes 0 1 0) 0 = Polynomial.C C :=
  ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by rw [Lagrange.natDegree_basis
    (uniformSlabNodes_injective zero_lt_one 0).injOn (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin])⟩

/-- Strict degree-monotonicity witness for `spatialFESpace` and `spatialFEZeroSpace` on `(0, 1)`. -/
theorem exists_spatialFESpace_strict_mono_witness :
    ∃ (x_mesh : Fin 2 → ℝ), Order.IsStrictIntervalSubdivision x_mesh 0 1 ∧
      spatialFESpace zero_lt_one 0 x_mesh < spatialFESpace zero_lt_one 1 x_mesh ∧
      spatialFEZeroSpace zero_lt_one 1 x_mesh < spatialFEZeroSpace zero_lt_one 2 x_mesh := by
  let x_mesh : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  have hx : Order.IsStrictIntervalSubdivision x_mesh 0 1 :=
    Order.isStrictIntervalSubdivision_two_iff.mpr zero_lt_one
  refine ⟨x_mesh, hx, lt_of_le_of_ne (spatialFESpace_mono_degree zero_lt_one zero_le_one
    hx.strictMono) fun heq ↦ ?_, lt_of_le_of_ne (spatialFEZeroSpace_mono_degree zero_lt_one
    (by decide) hx.strictMono) fun heq ↦ ?_⟩
  · have hcoord : TauCeti.W1p.intervalCoord (a := (0 : ℝ)) (b := 1) (p := 2) ∈
        spatialFESpace zero_lt_one 1 x_mesh :=
      mem_spatialFESpace_iff.mpr (mem_spatialPiecewisePoly_iff.mpr
        ⟨((TauCeti.W1p.intervalRepresentativeL zero_lt_one
            TauCeti.W1p.intervalCoord).continuous.comp continuous_projIcc).continuousOn,
          fun n : Fin 1 ↦ by
          fin_cases n; refine ⟨_, poly_smul_mem_slabSpace (uniformSlabNodes_injective zero_lt_one 1)
            (p := Polynomial.X) (v := (1 : ℝ)) (by simp) Submodule.mem_top, fun x hxI ↦ ?_⟩
          dsimp only; rw [Set.projIcc_of_mem zero_le_one hxI,
            TauCeti.W1p.intervalRepresentativeL_intervalCoord]; simp⟩)
    rw [← heq] at hcoord
    obtain ⟨_, hw0, heq0⟩ :=
      (mem_spatialPiecewisePoly_iff.mp (mem_spatialFESpace_iff.mp hcoord)).2 0
    obtain ⟨c, -, rfl⟩ := mem_slabSpace_iff.mp hw0
    obtain ⟨C, hC⟩ := lagrange_basis_zero_eq_C
    have hx0 : x_mesh (Fin.castSucc 0) = 0 := by simp [x_mesh]
    have hx1 : x_mesh (Fin.succ 0) = 1 := by simp [x_mesh]
    have hev : ∀ x ∈ Set.Icc (0 : ℝ) 1, x = C * c 0 := fun x hxI ↦ by
      have h := heq0 (by rwa [hx0, hx1]); dsimp only at h
      rwa [Set.projIcc_of_mem zero_le_one hxI, TauCeti.W1p.intervalRepresentativeL_intervalCoord,
        slabExpansion_apply, hx0, hx1, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hC,
        Polynomial.eval_C, smul_eq_mul] at h
    have := hev 0 ⟨le_rfl, zero_le_one⟩; have := hev 1 ⟨zero_le_one, le_rfl⟩; linarith
  · let g : ℝ → ℝ := fun x ↦ x * (1 - x)
    have hdeg_g : (Polynomial.X * (1 - Polynomial.X) : ℝ[X]).natDegree ≤ 2 := by compute_degree!
    have hg : g ∈ spatialPiecewisePoly 2 x_mesh := mem_spatialPiecewisePoly_iff.mpr
      ⟨(continuous_id.mul (continuous_const.sub continuous_id)).continuousOn, fun n : Fin 1 ↦
        ⟨_, poly_smul_mem_slabSpace (uniformSlabNodes_injective (hx.apply_castSucc_lt_succ n) 2)
          (p := Polynomial.X * (1 - Polynomial.X)) (v := (1 : ℝ)) hdeg_g Submodule.mem_top,
          fun _ _ ↦ by simp [g]⟩⟩
    obtain ⟨u, ⟨hu2, hu_eq⟩, -⟩ :=
      (existsUnique_mem_spatialFEZeroSpace_iff zero_lt_one hx hg).mpr (by simp [g])
    rw [← heq, mem_spatialFEZeroSpace_iff] at hu2
    obtain ⟨_, hw1, heq1⟩ := (mem_spatialPiecewisePoly_iff.mp (mem_spatialFESpace_iff.mp hu2)).2 0
    obtain ⟨c, -, rfl⟩ := mem_slabSpace_iff.mp hw1
    have hx0 : x_mesh (Fin.castSucc 0) = 0 := by simp [x_mesh]
    have hx1 : x_mesh (Fin.succ 0) = 1 := by simp [x_mesh]
    have hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t = slabExpansion (uniformSlabNodes 0 1 1) c t :=
      fun t ht ↦ by
        have ht0 := heq1 (by rwa [hx0, hx1]); dsimp only at ht0
        rwa [Set.projIcc_of_mem zero_le_one ht, hx0, hx1, hu_eq ⟨t, ht⟩] at ht0
    have hn0 : uniformSlabNodes 0 1 1 0 = 0 := by rw [uniformSlabNodes_apply_of_pos one_pos]; simp
    have hn1 : uniformSlabNodes 0 1 1 1 = 1 := by rw [uniformSlabNodes_apply_of_pos one_pos]; simp
    have hc : ∀ j : Fin 2, c j = 0 := fun j ↦ by
      fin_cases j
      · have h0 := hz _ (uniformSlabNodes_mem_Icc zero_le_one 1 0)
        rw [slabExpansion_node (uniformSlabNodes_injective zero_lt_one 1), hn0] at h0
        simpa [g] using h0.symm
      · have h1 := hz _ (uniformSlabNodes_mem_Icc zero_le_one 1 1)
        rw [slabExpansion_node (uniformSlabNodes_injective zero_lt_one 1), hn1] at h1
        simpa [g] using h1.symm
    have hhalf := hz (1 / 2) (by norm_num)
    rw [show c = 0 from funext hc, slabExpansion_zero] at hhalf; dsimp only [g] at hhalf
    norm_num at hhalf

end Witness

end Papers.arxiv_2111_09834

end
