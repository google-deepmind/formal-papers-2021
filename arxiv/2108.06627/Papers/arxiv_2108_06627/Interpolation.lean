module

public import PaperLib.NumericalAnalysis.FiniteElement.BrambleHilbert
public import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.GlobalSpace
public import PaperLib.Order.Interval.Subdivision
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.NumericalAnalysis.FiniteElement.IntervalLagrange.Shape
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# One-Dimensional Subdivisions, Quadratic Bubbles, and Third-Order Interpolation Remainder

Mesh-size bounds, uniform subdivisions, cellwise `P¹` hat basis values and derivatives, global
mesh quadratic bubbles, and local second-order (`H²`) and third-order (`H³`) endpoint linear
interpolation remainder estimates for Baiying Dong and Zhilin Li, *A simple third order compact
finite element method for 1D BVP* (`arXiv:2108.06627v1`, https://arxiv.org/abs/2108.06627).

## Main declarations

* Mesh size & uniform subdivisions: `subdivisionMeshSize`,
  `subdivisionMeshSize_def`, `cell_sub_le_subdivisionMeshSize`,
  `subdivisionMeshSize_pos`, `subdivisionMeshSize_nonneg`,
  `subdivisionMeshSize_le_length`, `uniformSubdivision`,
  `uniformSubdivision_def`, `uniformSubdivision_apply`,
  `uniformSubdivision_zero`, `uniformSubdivision_last`,
  `isStrictIntervalSubdivision_uniformSubdivision`,
  `subdivisionMeshSize_uniformSubdivision`.
* Cellwise hat basis values, derivatives & supports: `globalHatBasis_castSucc_eq`,
  `hasDerivAt_globalHatBasis_castSucc`, `globalHatBasis_succ_eq`,
  `hasDerivAt_globalHatBasis_succ`, `globalHatBasis_eq_zero_of_ne`,
  `hasDerivAt_globalHatBasis_eq_zero_of_ne`,
  `globalHatBasis_uniformSubdivision_eq`,
  `globalHatBasis_interior_eq_zero_of_notMem_Icc`,
  `globalHatBasis_mul_eq_zero_of_far`.
* Global mesh quadratic bubbles: `singleCellBubble`,
  `singleCellBubble_def`, `continuous_singleCellBubble`,
  `subdivisionCellBubble`, `subdivisionCellBubble_def`,
  `continuous_subdivisionCellBubble`,
  `subdivisionCellBubble_eq_on_cell`, `subdivisionCellBubble_node`,
  `subdivisionCellBubble_eq_zero_of_notMem_Icc`,
  `hasDerivAt_subdivisionCellBubble`,
  `deriv_subdivisionCellBubble_of_mem_Ioo`,
  `abs_subdivisionCellBubble_le_cell`,
  `abs_subdivisionCellBubble_le`,
  `abs_deriv_subdivisionCellBubble_le`.
* Local `H²` & `H³` endpoint linear interpolation remainders:
  `zero_endpoint_taylor_integral_identity`,
  `zero_endpoint_deriv_integral_rep`,
  `zero_endpoint_value_integral_rep`,
  `zero_endpoint_deriv_sq_le`, `zero_endpoint_value_sq_le`,
  `zero_endpoint_deriv_l2_sq_le`, `zero_endpoint_value_l2_sq_le`,
  `zero_endpoint_deriv_abs_le_of_bound`,
  `zero_endpoint_value_abs_le_of_bound`,
  `zero_endpoint_bubble_remainder_eq`,
  `zero_endpoint_bubble_deriv_remainder_eq`,
  `cubic_bubble_interp_l2_sq_le`,
  `cubic_bubble_interp_deriv_l2_sq_le`,
  `endpointLinearInterp_bubble_l2_sq_le`,
  `endpointLinearInterp_bubble_deriv_l2_sq_le`.

## Source correspondence

* `Third_order_1D_FEM_v1.tex`:
  * Section 2 (lines 157–195): mesh parameter `h = max_{i} |x_{i+1} - x_i|` and piecewise linear
    hat functions `\phi_i(x)` on uniform subdivisions.
  * Section 3 (lines 230–235) and Section 4 (lines 259–266): local
    element `[x_k, x_{k+1}]` quadratic-bubble interpolation expansion
    `u(x) = u_h^I(x) + (1 / 2) (x - x_k) (x - x_{k+1}) u''(x) + O(h^3)`.

## Formalization notes

* Section 2 (line 161) of the preprint writes `h = \max_{1 \le i \le n} |x_{i+1} - x_i|` for nodes
  `x_0 < x_1 < \dots < x_n`, which omits `i = 0` (`x_1 - x_0`) and accesses `x_{n+1}` at `i = n`;
  for a subdivision `mesh : Fin (N + 2) → ℝ` (`N + 1` cells), `subdivisionMeshSize mesh` takes the
  maximum over all `k : Fin (N + 1)` of `mesh k.succ - mesh k.castSucc`.
* Section 2 (line 173 & display eqs. lines 180–185) assumes a uniform mesh step `h` while the mesh
  in line 159 is general; the general cellwise hat-function formulas are stated for arbitrary
  `StrictMono mesh` and specialized to `uniformSubdivision xl xr N` in
  `globalHatBasis_uniformSubdivision_eq`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2108_06627

open FiniteElement PaperLib.FiniteElement

/-- Global `P¹` nodal hat basis function on `mesh` (alias for `FreeKnotSpline.hatBasis`). -/
abbrev globalHatBasis {N : ℕ} (mesh : Fin (N + 2) → ℝ) (i : Fin (N + 2)) (x : ℝ) : ℝ :=
  FreeKnotSpline.hatBasis mesh i x

/-- Continuity of `globalHatBasis` on `[xl, xr]` for a strict interval subdivision. -/
theorem continuousOn_globalHatBasis {N : ℕ} {xl xr : ℝ} {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsStrictIntervalSubdivision mesh xl xr) (i : Fin (N + 2)) :
    ContinuousOn (globalHatBasis mesh i) (Set.Icc xl xr) := by
  simpa [hmesh.isIntervalSubdivision.apply_zero, hmesh.isIntervalSubdivision.apply_last] using
    FreeKnotSpline.continuousOn_hatBasis hmesh.strictMono i

/-- Kronecker-delta nodal property of `globalHatBasis`. -/
theorem globalHatBasis_knot {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh)
    (i j : Fin (N + 2)) : globalHatBasis mesh i (mesh j) = if i = j then 1 else 0 :=
  FreeKnotSpline.hatBasis_knot hmono i j

/-! ### 1. Subdivision Mesh Size & Uniform Subdivisions -/

section SubdivisionMesh

/-- Mesh size `h = max_{k} (mesh (k + 1) - mesh k)` of a finite subdivision
`mesh : Fin (N + 2) → ℝ`. -/
def subdivisionMeshSize {N : ℕ} (mesh : Fin (N + 2) → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (N + 1) ↦ mesh k.succ - mesh k.castSucc

/-- Definitional unfolding of `subdivisionMeshSize`. -/
theorem subdivisionMeshSize_def {N : ℕ} (mesh : Fin (N + 2) → ℝ) :
    subdivisionMeshSize mesh =
      Finset.univ.sup' Finset.univ_nonempty
        fun k : Fin (N + 1) ↦ mesh k.succ - mesh k.castSucc := by
  rfl

/-- Every cell width `mesh k.succ - mesh k.castSucc` is bounded by `subdivisionMeshSize mesh`. -/
theorem cell_sub_le_subdivisionMeshSize {N : ℕ} (mesh : Fin (N + 2) → ℝ) (k : Fin (N + 1)) :
    mesh k.succ - mesh k.castSucc ≤ subdivisionMeshSize mesh := by
  rw [subdivisionMeshSize_def]
  exact Finset.le_sup' (fun j : Fin (N + 1) ↦ mesh j.succ - mesh j.castSucc) (Finset.mem_univ k)

/-- The mesh size of any strictly monotone subdivision is strictly positive. -/
theorem subdivisionMeshSize_pos {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh) :
    0 < subdivisionMeshSize mesh :=
  (sub_pos.mpr (hmono (Fin.castSucc_lt_succ (i := (0 : Fin (N + 1)))))).trans_le
    (cell_sub_le_subdivisionMeshSize mesh 0)

/-- The mesh size of any monotone subdivision is nonnegative. -/
theorem subdivisionMeshSize_nonneg {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : Monotone mesh) :
    0 ≤ subdivisionMeshSize mesh :=
  (sub_nonneg.mpr (hmono (Fin.castSucc_le_succ (0 : Fin (N + 1))))).trans
    (cell_sub_le_subdivisionMeshSize mesh 0)

/-- Every interval subdivision of `[xl, xr]` has mesh size at most `xr - xl`. -/
theorem subdivisionMeshSize_le_length {N : ℕ} {xl xr : ℝ} {mesh : Fin (N + 2) → ℝ}
    (hmesh : Order.IsIntervalSubdivision mesh xl xr) :
    subdivisionMeshSize mesh ≤ xr - xl := by
  rw [subdivisionMeshSize_def]
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have hk0 : xl ≤ mesh k.castSucc := hmesh.apply_zero ▸ hmesh.monotone (Fin.zero_le _)
  have hk1 : mesh k.succ ≤ xr := hmesh.apply_last ▸ hmesh.monotone (Fin.le_last _)
  linarith

/-- Uniform `(N + 1)`-cell subdivision of `[xl, xr]` with nodes `xl + i * ((xr - xl) / (N + 1))`. -/
def uniformSubdivision (xl xr : ℝ) (N : ℕ) (i : Fin (N + 2)) : ℝ :=
  xl + (i : ℝ) * ((xr - xl) / (N + 1 : ℝ))

/-- Definitional unfolding of `uniformSubdivision`. -/
theorem uniformSubdivision_def (xl xr : ℝ) (N : ℕ) (i : Fin (N + 2)) :
    uniformSubdivision xl xr N i = xl + (i : ℝ) * ((xr - xl) / (N + 1 : ℝ)) := by rfl

/-- Pointwise evaluation of `uniformSubdivision`. -/
@[grind =]
theorem uniformSubdivision_apply (xl xr : ℝ) (N : ℕ) (i : Fin (N + 2)) :
    uniformSubdivision xl xr N i = xl + (i : ℝ) * ((xr - xl) / (N + 1 : ℝ)) := by rfl

@[simp]
theorem uniformSubdivision_zero (xl xr : ℝ) (N : ℕ) :
    uniformSubdivision xl xr N 0 = xl := by simp [uniformSubdivision_def]

@[simp]
theorem uniformSubdivision_last (xl xr : ℝ) (N : ℕ) :
    uniformSubdivision xl xr N (Fin.last (N + 1)) = xr := by
  rw [uniformSubdivision_def, Fin.val_last, Nat.cast_add, Nat.cast_one]
  have hne : (N : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hne]; ring

private lemma uniformSubdivision_succ_sub (xl xr : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformSubdivision xl xr N k.succ - uniformSubdivision xl xr N k.castSucc =
      (xr - xl) / (N + 1 : ℝ) := by
  simp only [uniformSubdivision_apply, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- For `xl < xr`, `uniformSubdivision xl xr N` is a strict interval subdivision of `[xl, xr]`. -/
theorem isStrictIntervalSubdivision_uniformSubdivision {xl xr : ℝ} (hlr : xl < xr) (N : ℕ) :
    Order.IsStrictIntervalSubdivision (uniformSubdivision xl xr N) xl xr := by
  refine Order.isStrictIntervalSubdivision_iff.mpr ⟨fun i j hij ↦ ?_,
    uniformSubdivision_zero xl xr N, uniformSubdivision_last xl xr N⟩
  rw [uniformSubdivision_apply, uniformSubdivision_apply]
  have hpos : 0 < (xr - xl) / (N + 1 : ℝ) := div_pos (sub_pos.mpr hlr) (by positivity)
  have hlt : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  gcongr

/-- The mesh size of `uniformSubdivision xl xr N` equals `(xr - xl) / (N + 1)`. -/
theorem subdivisionMeshSize_uniformSubdivision (xl xr : ℝ) (N : ℕ) :
    subdivisionMeshSize (uniformSubdivision xl xr N) = (xr - xl) / (N + 1 : ℝ) := by
  rw [subdivisionMeshSize_def]
  refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ (uniformSubdivision_succ_sub xl xr N k).le) ?_
  calc
    (xr - xl) / (N + 1 : ℝ)
        = uniformSubdivision xl xr N (0 : Fin (N + 1)).succ -
          uniformSubdivision xl xr N (0 : Fin (N + 1)).castSucc :=
      (uniformSubdivision_succ_sub xl xr N 0).symm
    _ ≤ Finset.univ.sup' Finset.univ_nonempty
          (fun k : Fin (N + 1) ↦
            uniformSubdivision xl xr N k.succ - uniformSubdivision xl xr N k.castSucc) :=
      Finset.le_sup' (fun k : Fin (N + 1) ↦
        uniformSubdivision xl xr N k.succ - uniformSubdivision xl xr N k.castSucc)
        (Finset.mem_univ 0)

end SubdivisionMesh

/-! ### 2. Cellwise Values, Derivatives, and Supports of `globalHatBasis` -/

section HatBasisCells

variable {N : ℕ} {mesh : Fin (N + 2) → ℝ}

/-- Left-endpoint hat basis value on cell `[mesh k.castSucc, mesh k.succ]`. -/
theorem globalHatBasis_castSucc_eq (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasis mesh k.castSucc x = (mesh k.succ - x) / (mesh k.succ - mesh k.castSucc) := by
  simpa [p1LocalToGlobal_zero, linearLagrangeShape_zero] using
    hatBasis_eq_linearLagrangeShape hmono k 0 (mem_elemCell_iff.mpr hx)

/-- Left-endpoint hat basis derivative on open cell `(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_globalHatBasis_castSucc (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (globalHatBasis mesh k.castSucc) (-1 / (mesh k.succ - mesh k.castSucc)) x := by
  have h := hasDerivAt_hatBasis_of_mem_Ioo hmono k.castSucc hx
  simp only [ite_true, linearLagrangeShapeDeriv_zero] at h
  simpa [neg_div, one_div] using h

/-- Right-endpoint hat basis value on cell `[mesh k.castSucc, mesh k.succ]`. -/
theorem globalHatBasis_succ_eq (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasis mesh k.succ x = (x - mesh k.castSucc) / (mesh k.succ - mesh k.castSucc) := by
  simpa [p1LocalToGlobal_one, linearLagrangeShape_one] using
    hatBasis_eq_linearLagrangeShape hmono k 1 (mem_elemCell_iff.mpr hx)

/-- Right-endpoint hat basis derivative on open cell `(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_globalHatBasis_succ (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (globalHatBasis mesh k.succ) (1 / (mesh k.succ - mesh k.castSucc)) x := by
  have h := hasDerivAt_hatBasis_of_mem_Ioo hmono k.succ hx
  have hne : k.succ ≠ k.castSucc := Fin.castSucc_lt_succ.ne'
  simp only [hne, ite_false, ite_true, linearLagrangeShapeDeriv_one] at h
  simpa [one_div] using h

/-- Non-incident hat basis functions vanish on `[mesh k.castSucc, mesh k.succ]`. -/
theorem globalHatBasis_eq_zero_of_ne (hmono : StrictMono mesh) {j : Fin (N + 2)}
    {k : Fin (N + 1)} (hj0 : j ≠ k.castSucc) (hj1 : j ≠ k.succ) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    globalHatBasis mesh j x = 0 :=
  FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne hmono hj0 hj1 hx

/-- Non-incident hat basis functions have zero derivative on `(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_globalHatBasis_eq_zero_of_ne (hmono : StrictMono mesh) {j : Fin (N + 2)}
    {k : Fin (N + 1)} (hj0 : j ≠ k.castSucc) (hj1 : j ≠ k.succ) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (globalHatBasis mesh j) 0 x := by
  simpa [hj0, hj1] using hasDerivAt_hatBasis_of_mem_Ioo hmono j hx

/-- Piecewise formula for the interior hat function `i.succ.castSucc` (`i : Fin N`) on the
uniform subdivision `uniformSubdivision xl xr N` (with step `h = (xr - xl) / (N + 1)`). -/
theorem globalHatBasis_uniformSubdivision_eq {xl xr : ℝ} (hlr : xl < xr) (N : ℕ) (i : Fin N)
    (x : ℝ) :
    globalHatBasis (uniformSubdivision xl xr N) i.succ.castSucc x =
      if x ∈ Ico (uniformSubdivision xl xr N i.castSucc.castSucc)
          (uniformSubdivision xl xr N i.succ.castSucc) then
        (x - uniformSubdivision xl xr N i.castSucc.castSucc) / ((xr - xl) / (N + 1 : ℝ))
      else if x ∈ Ico (uniformSubdivision xl xr N i.succ.castSucc)
          (uniformSubdivision xl xr N i.succ.succ) then
        (uniformSubdivision xl xr N i.succ.succ - x) / ((xr - xl) / (N + 1 : ℝ))
      else 0 := by
  let mesh := uniformSubdivision xl xr N
  have hsub := isStrictIntervalSubdivision_uniformSubdivision hlr N
  have hmono : StrictMono mesh := hsub.strictMono
  have hstepL : mesh i.castSucc.succ - mesh i.castSucc.castSucc = (xr - xl) / (N + 1 : ℝ) :=
    uniformSubdivision_succ_sub xl xr N i.castSucc
  have hstepR : mesh i.succ.succ - mesh i.succ.castSucc = (xr - xl) / (N + 1 : ℝ) :=
    uniformSubdivision_succ_sub xl xr N i.succ
  by_cases hL : x ∈ Ico (mesh i.castSucc.castSucc) (mesh i.succ.castSucc)
  · rw [ite_eq_left hL]
    have hL' : x ∈ Icc (mesh i.castSucc.castSucc) (mesh i.castSucc.succ) :=
      ⟨hL.1, (Fin.succ_castSucc i ▸ hL.2).le⟩
    have hv := globalHatBasis_succ_eq hmono i.castSucc hL'
    rw [Fin.succ_castSucc] at hv
    rw [hv, ← hstepL, Fin.succ_castSucc]
  · rw [ite_eq_right hL]
    by_cases hR : x ∈ Ico (mesh i.succ.castSucc) (mesh i.succ.succ)
    · rw [ite_eq_left hR]
      have hR' : x ∈ Icc (mesh i.succ.castSucc) (mesh i.succ.succ) := ⟨hR.1, hR.2.le⟩
      have hv := globalHatBasis_castSucc_eq hmono i.succ hR'
      rw [hv, ← hstepR]
    · rw [ite_eq_right hR]
      by_cases hx_mem : x ∈ Icc (mesh 0) (mesh (Fin.last (N + 1)))
      · have hx_cov : x ∈ Ico (mesh 0) (mesh (Fin.last (N + 1))) ∪
            {mesh (Fin.last (N + 1))} := by
          rwa [Set.Ico_union_right (hmono.monotone (Fin.zero_le _))]
        rcases hx_cov with hx_ico | hx_last
        · have hsub0 : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
            Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
          rw [← hsub0.iUnion_Ico_castSucc_succ, Set.mem_iUnion] at hx_ico
          obtain ⟨k, hk⟩ := hx_ico
          have hk0 : i.succ.castSucc ≠ k.castSucc := fun heq ↦
            hR ((Fin.ext (by simpa [Fin.val_castSucc] using (congrArg Fin.val heq).symm) :
              k = i.succ) ▸ hk)
          have hk1 : i.succ.castSucc ≠ k.succ := by
            intro heq
            have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_succ] at hv
            have hk_eq : k = i.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
            apply hL; rw [← Fin.succ_castSucc, ← hk_eq]; exact hk
          exact globalHatBasis_eq_zero_of_ne hmono hk0 hk1 ⟨hk.1, hk.2.le⟩
        · rw [Set.mem_singleton_iff] at hx_last
          rw [hx_last, globalHatBasis_knot hmono]
          refine ite_eq_right fun heq ↦ ?_
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last] at hv; omega
      · exact FreeKnotSpline.hatBasis_eq_zero_of_notMem mesh i.succ.castSucc hx_mem

/-- Outside `[mesh i.castSucc.castSucc, mesh i.succ.succ]`, the interior hat basis function
`globalHatBasis mesh i.succ.castSucc` vanishes identically. -/
theorem globalHatBasis_interior_eq_zero_of_notMem_Icc (hmono : StrictMono mesh) (i : Fin N)
    {x : ℝ} (hx : x ∉ Icc (mesh i.castSucc.castSucc) (mesh i.succ.succ)) :
    globalHatBasis mesh i.succ.castSucc x = 0 := by
  by_cases hx_dom : x ∈ Icc (mesh 0) (mesh (Fin.last (N + 1)))
  · have hsub : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
      Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at hx_dom
    obtain ⟨k, hk⟩ := hx_dom
    have hne0 : i.succ.castSucc ≠ k.castSucc := by
      intro heq
      have hk_eq : k = i.succ := Fin.ext (by
        simpa only [Fin.val_castSucc] using (congrArg Fin.val heq).symm)
      subst hk_eq
      exact hx
        ⟨(hmono.monotone (Fin.castSucc_le_castSucc_iff.mpr i.castSucc_lt_succ.le)).trans hk.1,
        hk.2⟩
    have hne1 : i.succ.castSucc ≠ k.succ := by
      intro heq
      have hv := congrArg Fin.val heq; simp only [Fin.val_castSucc, Fin.val_succ] at hv
      have hk_eq : k = i.castSucc := Fin.ext (by simp only [Fin.val_castSucc]; omega)
      subst hk_eq
      exact hx ⟨hk.1, hk.2.trans (hmono.monotone (Fin.succ_le_succ_iff.mpr i.castSucc_lt_succ.le))⟩
    exact globalHatBasis_eq_zero_of_ne hmono hne0 hne1 hk
  · exact FreeKnotSpline.hatBasis_eq_zero_of_notMem mesh i.succ.castSucc hx_dom

/-- Tridiagonal disjointness of `globalHatBasis`: if `|i - j| ≥ 2`, then the pointwise product
`globalHatBasis mesh i x * globalHatBasis mesh j x` vanishes everywhere on `ℝ`. -/
theorem globalHatBasis_mul_eq_zero_of_far (hmono : StrictMono mesh) {i j : Fin (N + 2)}
    (hfar : i.val + 1 < j.val ∨ j.val + 1 < i.val) (x : ℝ) :
    globalHatBasis mesh i x * globalHatBasis mesh j x = 0 := by
  by_cases hx_dom : x ∈ Icc (mesh 0) (mesh (Fin.last (N + 1)))
  · have hsub : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
      Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at hx_dom
    obtain ⟨k, hk⟩ := hx_dom
    have hki : (i ≠ k.castSucc ∧ i ≠ k.succ) ∨ (j ≠ k.castSucc ∧ j ≠ k.succ) := by
      by_cases hi : i = k.castSucc ∨ i = k.succ
      · right
        rcases hi with rfl | rfl
        · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
          · have hv := congrArg Fin.val hj; rw [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val hj
            rw [Fin.val_castSucc] at hfar; rw [Fin.val_succ] at hv; omega
        · refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
          · have hv := congrArg Fin.val hj
            rw [Fin.val_succ] at hfar; rw [Fin.val_castSucc] at hv; omega
          · have hv := congrArg Fin.val hj; rw [Fin.val_succ] at hv hfar; omega
      · push Not at hi; exact Or.inl hi
    rcases hki with ⟨hi0, hi1⟩ | ⟨hj0, hj1⟩
    · rw [globalHatBasis_eq_zero_of_ne hmono hi0 hi1 hk, zero_mul]
    · rw [globalHatBasis_eq_zero_of_ne hmono hj0 hj1 hk, mul_zero]
  · rw [globalHatBasis, FreeKnotSpline.hatBasis_eq_zero_of_notMem mesh i hx_dom, zero_mul]

end HatBasisCells

/-! ### 3. Global Mesh Quadratic Bubble (`singleCellBubble` & `subdivisionCellBubble`) -/

section CellBubble

/-- Single-cell quadratic bubble supported on `[a, b]`: `(x - a) * (x - b)` on `Icc a b` and `0`
outside. -/
def singleCellBubble (a b x : ℝ) : ℝ :=
  if x ∈ Icc a b then (x - a) * (x - b) else 0

/-- Definitional unfolding of `singleCellBubble`. -/
theorem singleCellBubble_def (a b x : ℝ) :
    singleCellBubble a b x = if x ∈ Icc a b then (x - a) * (x - b) else 0 := by
  rfl

@[simp]
theorem singleCellBubble_of_mem {a b x : ℝ} (hx : x ∈ Icc a b) :
    singleCellBubble a b x = (x - a) * (x - b) :=
  ite_eq_left hx

@[simp]
theorem singleCellBubble_of_notMem {a b x : ℝ} (hx : x ∉ Icc a b) :
    singleCellBubble a b x = 0 :=
  ite_eq_right hx

@[simp]
theorem singleCellBubble_left (a b : ℝ) : singleCellBubble a b a = 0 := by
  rw [singleCellBubble_def]
  split_ifs <;> simp

@[simp]
theorem singleCellBubble_right (a b : ℝ) : singleCellBubble a b b = 0 := by
  rw [singleCellBubble_def]
  split_ifs <;> simp

/-- Global continuity of `singleCellBubble a b`. -/
theorem continuous_singleCellBubble (a b : ℝ) :
    Continuous (singleCellBubble a b) := by
  rw [← continuousOn_univ]
  have hcov : (Iic a ∪ Icc a b) ∪ Ici b = (univ : Set ℝ) := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    rcases le_total x a with h | h
    · exact Or.inl (Or.inl h)
    · rcases le_total x b with h' | h'
      exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']
  have hM : ContinuousOn (singleCellBubble a b) (Icc a b) :=
    ((continuous_id.sub continuous_const).mul
      (continuous_id.sub continuous_const)).continuousOn.congr fun _ hx ↦
      singleCellBubble_of_mem hx
  have hL : ContinuousOn (singleCellBubble a b) (Iic a) := continuousOn_const.congr fun x hx ↦
    (lt_or_eq_of_le hx).elim
      (fun h ↦ singleCellBubble_of_notMem fun hm ↦ not_le_of_gt h hm.1)
      (fun h ↦ h ▸ singleCellBubble_left a b)
  have hR : ContinuousOn (singleCellBubble a b) (Ici b) := continuousOn_const.congr fun x hx ↦
    (eq_or_lt_of_le hx).elim
      (fun h ↦ h ▸ singleCellBubble_right a b)
      (fun h ↦ singleCellBubble_of_notMem fun hm ↦ not_le_of_gt h hm.2)
  rw [← hcov]
  exact (hL.union_of_isClosed hM isClosed_Iic isClosed_Icc).union_of_isClosed
    hR (isClosed_Iic.union isClosed_Icc) isClosed_Ici

/-- Global mesh quadratic bubble formed by summing `singleCellBubble` across all cells of
`mesh`. -/
def subdivisionCellBubble {N : ℕ} (mesh : Fin (N + 2) → ℝ) (x : ℝ) : ℝ :=
  ∑ k : Fin (N + 1), singleCellBubble (mesh k.castSucc) (mesh k.succ) x

/-- Definitional unfolding of `subdivisionCellBubble`. -/
theorem subdivisionCellBubble_def {N : ℕ} (mesh : Fin (N + 2) → ℝ) (x : ℝ) :
    subdivisionCellBubble mesh x =
      ∑ k : Fin (N + 1), singleCellBubble (mesh k.castSucc) (mesh k.succ) x := by
  rfl

/-- Global continuity of `subdivisionCellBubble mesh` for any subdivision `mesh`. -/
theorem continuous_subdivisionCellBubble {N : ℕ} (mesh : Fin (N + 2) → ℝ) :
    Continuous (subdivisionCellBubble mesh) := by
  have hfun : subdivisionCellBubble mesh =
      fun x ↦ ∑ k : Fin (N + 1), singleCellBubble (mesh k.castSucc) (mesh k.succ) x :=
    funext (subdivisionCellBubble_def mesh)
  rw [hfun]
  exact continuous_finsetSum _ fun k _ ↦
    continuous_singleCellBubble (mesh k.castSucc) (mesh k.succ)

/-- On each closed cell `[mesh k.castSucc, mesh k.succ]` of a strict subdivision,
`subdivisionCellBubble mesh x` equals `(x - mesh k.castSucc) * (x - mesh k.succ)`. -/
theorem subdivisionCellBubble_eq_on_cell {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh)
    (k : Fin (N + 1)) {x : ℝ} (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    subdivisionCellBubble mesh x = (x - mesh k.castSucc) * (x - mesh k.succ) := by
  rw [subdivisionCellBubble_def, Finset.sum_eq_single k]
  · exact singleCellBubble_of_mem hx
  · intro j _ hjk
    by_cases hj : x ∈ Icc (mesh j.castSucc) (mesh j.succ)
    · rw [singleCellBubble_of_mem hj]
      rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hle : j.succ ≤ k.castSucc :=
          Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hlt)
        have hxj : x = mesh j.succ := le_antisymm hj.2 ((hmono.monotone hle).trans hx.1)
        simp [hxj]
      · have hle : k.succ ≤ j.castSucc :=
          Fin.le_iff_val_le_val.mpr (by simp only [Fin.val_succ, Fin.val_castSucc]; exact hgt)
        have hxj : x = mesh j.castSucc := le_antisymm (hx.2.trans (hmono.monotone hle)) hj.1
        simp [hxj]
    · exact singleCellBubble_of_notMem hj
  · exact fun hk ↦ absurd (Finset.mem_univ k) hk

/-- `subdivisionCellBubble mesh` vanishes at every node `mesh j` of a strict subdivision. -/
@[simp]
theorem subdivisionCellBubble_node {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh)
    (j : Fin (N + 2)) : subdivisionCellBubble mesh (mesh j) = 0 := by
  refine Fin.lastCases ?_ (fun k ↦ ?_) j
  · have hmem : mesh (Fin.last (N + 1)) ∈
        Icc (mesh (Fin.last N).castSucc) (mesh (Fin.last N).succ) :=
      ⟨(hmono (Fin.castSucc_lt_succ (i := Fin.last N))).le, by rw [Fin.succ_last]⟩
    rw [subdivisionCellBubble_eq_on_cell hmono (Fin.last N) hmem, Fin.succ_last, sub_self, mul_zero]
  · have hmem : mesh k.castSucc ∈ Icc (mesh k.castSucc) (mesh k.succ) :=
      ⟨le_rfl, (hmono (Fin.castSucc_lt_succ (i := k))).le⟩
    rw [subdivisionCellBubble_eq_on_cell hmono k hmem, sub_self, zero_mul]

/-- Outside `[mesh 0, mesh (Fin.last (N + 1))]`, `subdivisionCellBubble mesh` vanishes
identically. -/
theorem subdivisionCellBubble_eq_zero_of_notMem_Icc {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : Monotone mesh) {x : ℝ} (hx : x ∉ Icc (mesh 0) (mesh (Fin.last (N + 1)))) :
    subdivisionCellBubble mesh x = 0 := by
  rw [subdivisionCellBubble_def]
  exact Finset.sum_eq_zero fun k _ ↦ singleCellBubble_of_notMem fun hmem ↦
    hx (Icc_subset_Icc (hmono (Fin.zero_le _)) (hmono (Fin.le_last _)) hmem)

/-- Differentiability of `subdivisionCellBubble mesh` on every open cell
`(mesh k.castSucc, mesh k.succ)`. -/
theorem hasDerivAt_subdivisionCellBubble {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    HasDerivAt (subdivisionCellBubble mesh) (2 * x - mesh k.castSucc - mesh k.succ) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ (y - mesh k.castSucc) * (y - mesh k.succ))
      (2 * x - mesh k.castSucc - mesh k.succ) x := by
    have h1 := (hasDerivAt_id x).sub_const (mesh k.castSucc)
    have h2 := (hasDerivAt_id x).sub_const (mesh k.succ)
    refine (h1.mul h2).congr_deriv ?_
    change 1 * (x - mesh k.succ) + (x - mesh k.castSucc) * 1 = _
    ring
  exact hd.congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦
      subdivisionCellBubble_eq_on_cell hmono k (Ioo_subset_Icc_self hy)

/-- Derivative formula for `subdivisionCellBubble mesh` on `(mesh k.castSucc, mesh k.succ)`. -/
theorem deriv_subdivisionCellBubble_of_mem_Ioo {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    deriv (subdivisionCellBubble mesh) x = 2 * x - mesh k.castSucc - mesh k.succ :=
  (hasDerivAt_subdivisionCellBubble hmono k hx).deriv

/-- Cellwise quadratic-bubble bound `|(x - a)(x - b)| ≤ (b - a)^2 / 4` on
`Icc (mesh k.castSucc) (mesh k.succ)`. -/
theorem abs_subdivisionCellBubble_le_cell {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (hmono : StrictMono mesh) (k : Fin (N + 1)) {x : ℝ}
    (hx : x ∈ Icc (mesh k.castSucc) (mesh k.succ)) :
    |subdivisionCellBubble mesh x| ≤ (mesh k.succ - mesh k.castSucc) ^ 2 / 4 := by
  rw [subdivisionCellBubble_eq_on_cell hmono k hx, abs_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1) (sub_nonpos.mpr hx.2))]
  nlinarith [sq_nonneg (2 * x - mesh k.castSucc - mesh k.succ)]

/-- Global uniform bound `|subdivisionCellBubble mesh x| ≤ subdivisionMeshSize mesh ^ 2 / 4`. -/
theorem abs_subdivisionCellBubble_le {N : ℕ} {mesh : Fin (N + 2) → ℝ} (hmono : StrictMono mesh)
    (x : ℝ) : |subdivisionCellBubble mesh x| ≤ subdivisionMeshSize mesh ^ 2 / 4 := by
  by_cases hx : x ∈ Icc (mesh 0) (mesh (Fin.last (N + 1)))
  · have hsub : Order.IsIntervalSubdivision mesh (mesh 0) (mesh (Fin.last (N + 1))) :=
      Order.isIntervalSubdivision_iff.mpr ⟨hmono.monotone, rfl, rfl⟩
    rw [← hsub.iUnion_Icc_castSucc_succ (Nat.succ_pos N), Set.mem_iUnion] at hx
    obtain ⟨k, hk⟩ := hx
    have hcell := abs_subdivisionCellBubble_le_cell hmono k hk
    have hsq : (mesh k.succ - mesh k.castSucc) ^ 2 ≤ subdivisionMeshSize mesh ^ 2 :=
      pow_le_pow_left₀ (sub_nonneg.mpr (hmono.monotone (Fin.castSucc_le_succ k)))
        (cell_sub_le_subdivisionMeshSize mesh k) 2
    linarith
  · rw [subdivisionCellBubble_eq_zero_of_notMem_Icc hmono.monotone hx, abs_zero]
    positivity

/-- Derivative bound for `subdivisionCellBubble` on `(mesh k.castSucc, mesh k.succ)`. -/
theorem abs_deriv_subdivisionCellBubble_le {N : ℕ} {mesh : Fin (N + 2) → ℝ}
    (k : Fin (N + 1)) {x : ℝ} (hx : x ∈ Ioo (mesh k.castSucc) (mesh k.succ)) :
    |2 * x - mesh k.castSucc - mesh k.succ| ≤ mesh k.succ - mesh k.castSucc := by
  rw [abs_le]; constructor <;> linarith [hx.1, hx.2]

end CellBubble

/-! ### 4. Local 1D Endpoint Linear Interpolation & Quadratic-Bubble Remainder -/

section LocalInterpolationRemainder

private lemma memLp_two_intervalIntegrable {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) : IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).2 (hf.integrable one_le_two)

private lemma memLp_two_sq_integrableOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    IntegrableOn (fun s ↦ (f s) ^ 2) (Ioo a b) volume := hf.integrable_sq

private lemma intervalIntegrable_sub_mul_of_memLp {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc a b)
    {x : ℝ} (hx : x ∈ Icc a b) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    IntervalIntegrable (fun s ↦ (t - s) * g s) volume x t := by
  have hgI := memLp_two_intervalIntegrable hab hg
  have hg_xt : IntervalIntegrable g volume x t :=
    hgI.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab]))
  exact hg_xt.continuousOn_mul (continuous_const.sub continuous_id).continuousOn

private lemma l2_cs_sq_Ioo {u v : ℝ} {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo u v))) (hg : MemLp g 2 (volume.restrict (Ioo u v))) :
    (∫ s in Ioo u v, f s * g s) ^ 2 ≤
      (∫ s in Ioo u v, (f s) ^ 2) * ∫ s in Ioo u v, (g s) ^ 2 := by
  have hinner : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ s in Ioo u v, f s * g s := by
    rw [L2.inner_def]
    refine integral_congr_ae ((hf.coeFn_toLp.and hg.coeFn_toLp).mono fun s ⟨h1, h2⟩ ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  have hnorm (h : ℝ → ℝ) (hh : MemLp h 2 (volume.restrict (Ioo u v))) :
      ‖hh.toLp h‖ ^ 2 = ∫ s in Ioo u v, (h s) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (hh.coeFn_toLp.mono fun s hs ↦ by
      dsimp only
      rw [RCLike.inner_apply, conj_trivial, hs, sq])
  calc
    (∫ s in Ioo u v, f s * g s) ^ 2 = |inner ℝ (hf.toLp f) (hg.toLp g)| ^ 2 := by
      rw [hinner, sq_abs]
    _ ≤ (‖hf.toLp f‖ * ‖hg.toLp g‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
    _ = (∫ s in Ioo u v, (f s) ^ 2) * ∫ s in Ioo u v, (g s) ^ 2 := by
      rw [mul_pow, hnorm f hf, hnorm g hg]

private lemma sq_integral_sub_mul_le_of_le {a b x t : ℝ} (hx : x ∈ Icc a b)
    (ht : t ∈ Icc a b) (hxt : x ≤ t) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    (∫ s in x..t, (t - s) * g s) ^ 2 ≤
      ((t - x) ^ 3 / 3) * ∫ s in Ioo x t, (g s) ^ 2 := by
  have hsub : Ioo x t ⊆ Ioo a b := Ioo_subset_Ioo hx.1 ht.2
  have hg_xt : MemLp g 2 (volume.restrict (Ioo x t)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf_xt : MemLp (fun s : ℝ ↦ t - s) 2 (volume.restrict (Ioo x t)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo x t)) := ⟨by simp [Real.volume_Ioo]⟩
    exact MemLp.of_bound
      ((continuous_const.sub continuous_id).continuousOn.aestronglyMeasurable measurableSet_Ioo)
      (t - x) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
        linarith [hs.1])
  have hint_f : ∫ s in Ioo x t, (t - s) ^ 2 = (t - x) ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hxt]
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(t - r) ^ 3 / 3) ((t - s) ^ 2) s := fun s ↦ by
      have hp := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).pow 3
      refine (hp.neg.div_const 3).congr_deriv ?_
      change -(↑3 * (t - s) ^ (3 - 1) * (0 - 1)) / 3 = (t - s) ^ 2
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (((continuous_const.sub continuous_id).pow 2).intervalIntegrable x t)]
    ring
  rw [intervalIntegral.integral_of_le hxt, integral_Ioc_eq_integral_Ioo]
  exact (l2_cs_sq_Ioo hf_xt hg_xt).trans_eq (by rw [hint_f])

private lemma sq_integral_sub_mul_le_of_ge {a b x t : ℝ} (hx : x ∈ Icc a b)
    (ht : t ∈ Icc a b) (htx : t ≤ x) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    (∫ s in x..t, (t - s) * g s) ^ 2 ≤
      ((x - t) ^ 3 / 3) * ∫ s in Ioo t x, (g s) ^ 2 := by
  have hsub : Ioo t x ⊆ Ioo a b := Ioo_subset_Ioo ht.1 hx.2
  have hg_tx : MemLp g 2 (volume.restrict (Ioo t x)) :=
    hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hf_tx : MemLp (fun s : ℝ ↦ s - t) 2 (volume.restrict (Ioo t x)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo t x)) := ⟨by simp [Real.volume_Ioo]⟩
    exact MemLp.of_bound
      ((continuous_id.sub continuous_const).continuousOn.aestronglyMeasurable measurableSet_Ioo)
      (x - t) ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
        linarith [hs.2])
  have hint_f : ∫ s in Ioo t x, (s - t) ^ 2 = (x - t) ^ 3 / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le htx]
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (r - t) ^ 3 / 3) ((s - t) ^ 2) s := fun s ↦ by
      have hp := ((hasDerivAt_id s).sub_const t).pow 3
      refine (hp.div_const 3).congr_deriv ?_
      change ↑3 * (s - t) ^ (3 - 1) * 1 / 3 = (s - t) ^ 2
      norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable t x)]
    ring
  have hswap : (∫ s in x..t, (t - s) * g s) ^ 2 = (∫ s in Ioo t x, (s - t) * g s) ^ 2 := by
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le htx,
      integral_Ioc_eq_integral_Ioo, ← integral_neg]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun s ↦ by ring)
  rw [hswap]
  exact (l2_cs_sq_Ioo hf_tx hg_tx).trans_eq (by rw [hint_f])

/-- **Two-endpoint Taylor integral identity** on `[a, b]`: if `w` and `w₁` satisfy the
fundamental theorem of calculus `w t - w s = ∫ r in s..t, w₁ r` and
`w₁ t - w₁ s = ∫ r in s..t, w₂ r` for all `s, t ∈ Icc a b`, then
`w t - w x - (t - x) * w₁ x = ∫ s in x..t, (t - s) * w₂ s` for all `x, t ∈ Icc a b`. -/
theorem zero_endpoint_taylor_integral_identity {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x t : ℝ} (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) :
    w t - w x - (t - x) * w₁ x = ∫ s in x..t, (t - s) * w₂ s := by
  have hw₂I : IntervalIntegrable w₂ volume a b := memLp_two_intervalIntegrable hab.le hw₂
  have hsub : uIcc x t ⊆ Icc a b := uIcc_subset_Icc hx ht
  have hw₂_xt : IntervalIntegrable w₂ volume x t :=
    hw₂I.mono_set (by rwa [uIcc_of_le hab.le])
  have hw₁_eq : ∀ s ∈ uIcc x t, w₁ s = w₁ x + ∫ r in x..s, w₂ r := fun s hs ↦ by
    linarith [hftc₂ x hx s (hsub hs)]
  have hφ : ContDiff ℝ 1 (fun s : ℝ ↦ -(t - s)) := (contDiff_const.sub contDiff_id).neg
  have hderiv : ∀ s : ℝ, deriv (fun r : ℝ ↦ -(t - r)) s = 1 := fun s ↦ by
    have hd : HasDerivAt (fun r : ℝ ↦ -(t - r)) 1 s := by
      have h1 := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).neg
      exact h1.congr_deriv (by ring)
    exact hd.deriv
  have hibp_xt (hxt : x ≤ t) :
      ∫ s in x..t, (1 : ℝ) * (∫ r in x..s, w₂ r) =
        -(t - t) * (∫ r in x..t, w₂ r) - ∫ s in x..t, (-(t - s)) * w₂ s := by
    have hibp := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le hxt hφ hw₂_xt
    simpa [hderiv, smul_eq_mul] using hibp
  rcases le_or_gt x t with hxt | htx
  · have h1 := hftc₁ x hx t ht
    have hw₁I : IntervalIntegrable (fun _ : ℝ ↦ w₁ x) volume x t := intervalIntegrable_const
    have hprimI : IntervalIntegrable (fun s : ℝ ↦ ∫ r in x..s, w₂ r) volume x t := by
      have hprimC : ContinuousOn (fun s : ℝ ↦ ∫ r in x..s, w₂ r) (Icc x t) := by
        simpa [uIcc_of_le hxt] using
          intervalIntegral.continuousOn_primitive_interval' hw₂_xt left_mem_uIcc
      exact hprimC.intervalIntegrable_of_Icc hxt
    have hcongr : ∫ s in x..t, w₁ s =
        (∫ _ in x..t, w₁ x) + ∫ s in x..t, ∫ r in x..s, w₂ r := by
      rw [← intervalIntegral.integral_add hw₁I hprimI]
      refine intervalIntegral.integral_congr fun s hs ↦ hw₁_eq s hs
    have hI := hibp_xt hxt
    simp only [one_mul, sub_self, neg_zero, zero_mul, zero_sub, neg_mul,
      intervalIntegral.integral_neg, neg_neg] at hI
    rw [h1, hcongr, intervalIntegral.integral_const, smul_eq_mul, hI]
    ring
  · have h1 : w x - w t = ∫ r in t..x, w₁ r := hftc₁ t ht x hx
    have hw₁I : IntervalIntegrable (fun _ : ℝ ↦ w₁ x) volume t x := intervalIntegrable_const
    have hw₂_tx : IntervalIntegrable w₂ volume t x := hw₂_xt.symm
    have hprimC : ContinuousOn (fun s : ℝ ↦ ∫ r in t..s, w₂ r) (Icc t x) := by
      simpa [uIcc_of_le htx.le] using
        intervalIntegral.continuousOn_primitive_interval' hw₂_tx left_mem_uIcc
    have hprimI : IntervalIntegrable (fun s : ℝ ↦ ∫ r in t..s, w₂ r) volume t x :=
      hprimC.intervalIntegrable_of_Icc htx.le
    have hsub_tx : uIcc t x ⊆ Icc a b := uIcc_subset_Icc ht hx
    have hw₁_eq_t : ∀ s ∈ uIcc t x, w₁ s = w₁ x - ∫ r in s..x, w₂ r := fun s hs ↦ by
      linarith [hftc₂ s (hsub_tx hs) x hx]
    have hcongr : ∫ s in t..x, w₁ s =
        (∫ _ in t..x, w₁ x) - ∫ s in t..x, (∫ r in t..x, w₂ r) -
          (∫ r in t..s, w₂ r) := by
      have hdiffI : IntervalIntegrable (fun s : ℝ ↦ (∫ r in t..x, w₂ r) - ∫ r in t..s, w₂ r)
          volume t x := intervalIntegrable_const.sub hprimI
      rw [← intervalIntegral.integral_sub hw₁I hdiffI]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [intervalIntegral.integral_interval_sub_left hw₂_tx
        (hw₂_tx.mono_set (uIcc_subset_uIcc_left hs))]
      exact hw₁_eq_t s hs
    have hφ2 : ContDiff ℝ 1 (fun s : ℝ ↦ t - s) := contDiff_const.sub contDiff_id
    have hderiv2 : ∀ s : ℝ, deriv (fun r : ℝ ↦ t - r) s = -1 := fun s ↦ by
      have hd : HasDerivAt (fun r : ℝ ↦ t - r) (-1) s :=
        ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by ring)
      exact hd.deriv
    have hibp_tx := TauCeti.intervalIntegral.integral_deriv_smul_primitive_eq_sub_of_le
      htx.le hφ2 hw₂_tx
    simp only [hderiv2, smul_eq_mul, neg_one_mul] at hibp_tx
    have hint_t_sub :
        ∫ s in t..x, (∫ r in t..x, w₂ r) - ∫ r in t..s, w₂ r =
          (x - t) * (∫ r in t..x, w₂ r) - ∫ s in t..x, ∫ r in t..s, w₂ r := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hprimI,
        intervalIntegral.integral_const, smul_eq_mul]
    have hint_prim :
        ∫ s in t..x, ∫ r in t..s, w₂ r =
          -(t - x) * (∫ r in t..x, w₂ r) + ∫ s in t..x, (t - s) * w₂ s := by
      rw [intervalIntegral.integral_neg] at hibp_tx
      linarith
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hint_t_sub, hint_prim] at h1
    rw [intervalIntegral.integral_symm t x]
    linarith [show -(x - t) = t - x by ring]

/-- **First-derivative integral representation** for zero-endpoint errors (`w a = w b = 0`):
`(b - a) * w₁ x = (∫ s in x..a, (a - s) * w₂ s) - ∫ s in x..b, (b - s) * w₂ s`. -/
theorem zero_endpoint_deriv_integral_rep {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    (b - a) * w₁ x = (∫ s in x..a, (a - s) * w₂ s) - ∫ s in x..b, (b - s) * w₂ s := by
  have ha := zero_endpoint_taylor_integral_identity hab hftc₁ hw₂ hftc₂ hx
    (left_mem_Icc.mpr hab.le)
  have hb := zero_endpoint_taylor_integral_identity hab hftc₁ hw₂ hftc₂ hx
    (right_mem_Icc.mpr hab.le)
  rw [hwa, zero_sub] at ha
  rw [hwb, zero_sub] at hb
  linarith

/-- **Pointwise value integral representation** for zero-endpoint errors (`w a = w b = 0`):
`-(b - a) * w x =`
`(b - x) * (∫ s in x..a, (a - s) * w₂ s) - (a - x) * (∫ s in x..b, (b - s) * w₂ s)`. -/
theorem zero_endpoint_value_integral_rep {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    -(b - a) * w x =
      (b - x) * (∫ s in x..a, (a - s) * w₂ s) -
        (a - x) * (∫ s in x..b, (b - s) * w₂ s) := by
  have ha := zero_endpoint_taylor_integral_identity hab hftc₁ hw₂ hftc₂ hx
    (left_mem_Icc.mpr hab.le)
  have hb := zero_endpoint_taylor_integral_identity hab hftc₁ hw₂ hftc₂ hx
    (right_mem_Icc.mpr hab.le)
  rw [hwa, zero_sub] at ha
  rw [hwb, zero_sub] at hb
  have hcomb : (b - x) * (-w x - (a - x) * w₁ x) - (a - x) * (-w x - (b - x) * w₁ x) =
      -(b - a) * w x := by ring
  rw [← hcomb, ha, hb]

private lemma memLp_continuousOn_Ioo {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
    MemLp f 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
    ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ hC s (Ioo_subset_Icc_self hs))

private lemma memLp_sub_apply_const_Ioo {a b : ℝ} (x : ℝ) {w₂ : ℝ → ℝ}
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b))) :
    MemLp (fun s ↦ w₂ s - w₂ x) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  exact hw₂.sub (memLp_const (w₂ x))

private lemma integral_Ioo_const_mul_le {a b C : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioo a b) volume) (hpt : ∀ x ∈ Ioo a b, f x ≤ C) :
    ∫ x in Ioo a b, f x ≤ (b - a) * C := by
  have hconst : IntegrableOn (fun _ : ℝ ↦ C) (Ioo a b) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  calc
    ∫ x in Ioo a b, f x ≤ ∫ _ in Ioo a b, C := setIntegral_mono_on hf hconst measurableSet_Ioo hpt
    _ = (b - a) * C := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]

private lemma split_Ioo_sq_integral_le {a b x : ℝ} (hx : x ∈ Icc a b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    (∫ s in Ioo a x, (g s) ^ 2) + ∫ s in Ioo x b, (g s) ^ 2 ≤
      ∫ s in Ioo a b, (g s) ^ 2 := by
  have hdisj : Disjoint (Ioo a x) (Ioo x b) := Set.disjoint_left.mpr fun s hs1 hs2 ↦
    (hs1.2.trans hs2.1).false
  have hunion : Ioo a x ∪ Ioo x b ⊆ Ioo a b :=
    Set.union_subset (Ioo_subset_Ioo_right hx.2) (Ioo_subset_Ioo_left hx.1)
  have hsq := memLp_two_sq_integrableOn hg
  rw [← setIntegral_union hdisj measurableSet_Ioo (hsq.mono_set (Ioo_subset_Ioo_right hx.2))
    (hsq.mono_set (Ioo_subset_Ioo_left hx.1))]
  exact setIntegral_mono_set hsq (ae_of_all _ fun _ ↦ sq_nonneg _) hunion.eventuallySubset

private lemma value_sq_bound_aux {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    ((b - x) * (∫ s in x..a, (a - s) * g s) -
      (a - x) * (∫ s in x..b, (b - s) * g s)) ^ 2 ≤
      (b - a) ^ 5 * ∫ s in Ioo a b, (g s) ^ 2 := by
  have h1 := sq_integral_sub_mul_le_of_ge hx (left_mem_Icc.mpr hab.le) hx.1 hg
  have h2 := sq_integral_sub_mul_le_of_le hx (right_mem_Icc.mpr hab.le) hx.2 hg
  have hadd := split_Ioo_sq_integral_le hx hg
  have hbx_nn : 0 ≤ b - x := sub_nonneg.mpr hx.2
  have hxa_nn : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hI_nn : 0 ≤ ∫ s in Ioo a b, (g s) ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    sq_nonneg _
  have hsplit : ((b - x) * (∫ s in x..a, (a - s) * g s) -
      (a - x) * (∫ s in x..b, (b - s) * g s)) ^ 2 ≤
      2 * ((b - x) ^ 2 * (∫ s in x..a, (a - s) * g s) ^ 2 +
        (x - a) ^ 2 * (∫ s in x..b, (b - s) * g s) ^ 2) := by
    nlinarith [sq_nonneg ((b - x) * (∫ s in x..a, (a - s) * g s) +
      (a - x) * (∫ s in x..b, (b - s) * g s))]
  have hT1 : (b - x) ^ 2 * (∫ s in x..a, (a - s) * g s) ^ 2 ≤
      ((b - a) ^ 5 / 3) * ∫ s in Ioo a x, (g s) ^ 2 :=
    (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans <|
      (mul_le_mul (pow_le_pow_left₀ hbx_nn (sub_le_sub_left hx.1 b) 2)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hxa_nn (sub_le_sub_right hx.2 a) 3)
            (by positivity))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (div_nonneg (pow_nonneg hxa_nn 3) (by positivity))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
        (sq_nonneg _)).trans_eq (by ring)
  have hT2 : (x - a) ^ 2 * (∫ s in x..b, (b - s) * g s) ^ 2 ≤
      ((b - a) ^ 5 / 3) * ∫ s in Ioo x b, (g s) ^ 2 :=
    (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans <|
      (mul_le_mul (pow_le_pow_left₀ hxa_nn (sub_le_sub_right hx.2 a) 2)
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ hbx_nn (sub_le_sub_left hx.1 b) 3)
            (by positivity))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
        (mul_nonneg (div_nonneg (pow_nonneg hbx_nn 3) (by positivity))
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
        (sq_nonneg _)).trans_eq (by ring)
  have htot : (b - x) ^ 2 * (∫ s in x..a, (a - s) * g s) ^ 2 +
      (x - a) ^ 2 * (∫ s in x..b, (b - s) * g s) ^ 2 ≤
      ((b - a) ^ 5 / 3) * ∫ s in Ioo a b, (g s) ^ 2 := by
    calc
      (b - x) ^ 2 * (∫ s in x..a, (a - s) * g s) ^ 2 +
          (x - a) ^ 2 * (∫ s in x..b, (b - s) * g s) ^ 2
          ≤ ((b - a) ^ 5 / 3) * ((∫ s in Ioo a x, (g s) ^ 2) + ∫ s in Ioo x b, (g s) ^ 2) := by
        rw [mul_add]; exact add_le_add hT1 hT2
      _ ≤ ((b - a) ^ 5 / 3) * ∫ s in Ioo a b, (g s) ^ 2 :=
        mul_le_mul_of_nonneg_left hadd (div_nonneg (pow_nonneg (sub_pos.mpr hab).le 5)
          (by positivity))
  nlinarith [mul_nonneg (pow_nonneg (sub_pos.mpr hab).le 5) hI_nn]

private lemma deriv_sq_bound_aux {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioo a b))) :
    ((∫ s in x..a, (a - s) * g s) - ∫ s in x..b, (b - s) * g s) ^ 2 ≤
      (2 / 3 : ℝ) * (b - a) ^ 3 * ∫ s in Ioo a b, (g s) ^ 2 := by
  have h1 := sq_integral_sub_mul_le_of_ge hx (left_mem_Icc.mpr hab.le) hx.1 hg
  have h2 := sq_integral_sub_mul_le_of_le hx (right_mem_Icc.mpr hab.le) hx.2 hg
  have hadd := split_Ioo_sq_integral_le hx hg
  have hmain : ((∫ s in x..a, (a - s) * g s) - ∫ s in x..b, (b - s) * g s) ^ 2 ≤
      2 * ((∫ s in x..a, (a - s) * g s) ^ 2 + (∫ s in x..b, (b - s) * g s) ^ 2) := by
    nlinarith [sq_nonneg ((∫ s in x..a, (a - s) * g s) + ∫ s in x..b, (b - s) * g s)]
  have h1' : (∫ s in x..a, (a - s) * g s) ^ 2 ≤ ((b - a) ^ 3 / 3) * ∫ s in Ioo a x, (g s) ^ 2 :=
    h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) 3) (by positivity))
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have h2' : (∫ s in x..b, (b - s) * g s) ^ 2 ≤ ((b - a) ^ 3 / 3) * ∫ s in Ioo x b, (g s) ^ 2 :=
    h2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sub_nonneg.mpr hx.2) (sub_le_sub_left hx.1 b) 3) (by positivity))
      (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _))
  have htot : (∫ s in x..a, (a - s) * g s) ^ 2 + (∫ s in x..b, (b - s) * g s) ^ 2 ≤
      ((b - a) ^ 3 / 3) * ∫ s in Ioo a b, (g s) ^ 2 := by
    calc
      (∫ s in x..a, (a - s) * g s) ^ 2 + (∫ s in x..b, (b - s) * g s) ^ 2
          ≤ ((b - a) ^ 3 / 3) * ((∫ s in Ioo a x, (g s) ^ 2) + ∫ s in Ioo x b, (g s) ^ 2) := by
        rw [mul_add]; exact add_le_add h1' h2'
      _ ≤ ((b - a) ^ 3 / 3) * ∫ s in Ioo a b, (g s) ^ 2 :=
        mul_le_mul_of_nonneg_left hadd (div_nonneg (pow_nonneg (sub_pos.mpr hab).le 3)
          (by positivity))
  linarith

/-- **Pointwise first-derivative `H²` interpolation error bound**: for `w a = w b = 0`,
`∀ x ∈ Icc a b, |w₁ x| ^ 2 ≤ (b - a) * ∫ s in Ioo a b, (w₂ s) ^ 2`. -/
theorem zero_endpoint_deriv_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |w₁ x| ^ 2 ≤ (b - a) * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
  have hrep := zero_endpoint_deriv_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hba : 0 < b - a := sub_pos.mpr hab
  have hI_nn : 0 ≤ ∫ s in Ioo a b, (w₂ s) ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    sq_nonneg _
  have hsq : ((b - a) * w₁ x) ^ 2 ≤ (b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
    rw [hrep]
    have h23 := deriv_sq_bound_aux hab hx hw₂
    nlinarith [mul_nonneg (pow_nonneg hba.le 3) hI_nn]
  rw [sq_abs]
  have hmul : (b - a) ^ 2 * (w₁ x) ^ 2 ≤ (b - a) ^ 2 * ((b - a) * ∫ s in Ioo a b, (w₂ s) ^ 2) := by
    linarith [show ((b - a) * w₁ x) ^ 2 = (b - a) ^ 2 * (w₁ x) ^ 2 by ring,
      show (b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2 =
        (b - a) ^ 2 * ((b - a) * ∫ s in Ioo a b, (w₂ s) ^ 2) by ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hba 2)

/-- **Pointwise value `H²` interpolation error bound**: for `w a = w b = 0`,
`∀ x ∈ Icc a b, |w x| ^ 2 ≤ (b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2`. -/
theorem zero_endpoint_value_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    |w x| ^ 2 ≤ (b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
  have hrep := zero_endpoint_value_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hba : 0 < b - a := sub_pos.mpr hab
  have hprod : (-(b - a) * w x) ^ 2 ≤ (b - a) ^ 5 * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
    rw [hrep]
    exact value_sq_bound_aux hab hx hw₂
  rw [sq_abs]
  have hmul : (b - a) ^ 2 * (w x) ^ 2 ≤
      (b - a) ^ 2 * ((b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2) := by
    linarith [show (-(b - a) * w x) ^ 2 = (b - a) ^ 2 * (w x) ^ 2 by ring,
      show (b - a) ^ 5 * ∫ s in Ioo a b, (w₂ s) ^ 2 =
        (b - a) ^ 2 * ((b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2) by ring]
  exact le_of_mul_le_mul_left hmul (pow_pos hba 2)

/-- **`L²` first-derivative `H²` interpolation error bound**: for `w a = w b = 0`,
`∫ x in Ioo a b, (w₁ x) ^ 2 ≤ (b - a) ^ 2 * ∫ s in Ioo a b, (w₂ s) ^ 2`. -/
theorem zero_endpoint_deriv_l2_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0) (hw₁ : ContinuousOn w₁ (Icc a b))
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r) :
    ∫ x in Ioo a b, (w₁ x) ^ 2 ≤ (b - a) ^ 2 * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
  have hint : IntegrableOn (fun x ↦ (w₁ x) ^ 2) (Ioo a b) volume :=
    ((hw₁.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∀ x ∈ Ioo a b, (w₁ x) ^ 2 ≤ (b - a) * ∫ s in Ioo a b, (w₂ s) ^ 2 := fun x hx ↦ by
    simpa only [sq_abs] using zero_endpoint_deriv_sq_le hab hwa hwb hftc₁ hw₂ hftc₂
      (Ioo_subset_Icc_self hx)
  exact (integral_Ioo_const_mul_le hab.le hint hle).trans_eq (by ring)

/-- **`L²` value `H²` interpolation error bound**: for `w a = w b = 0`,
`∫ x in Ioo a b, (w x) ^ 2 ≤ (b - a) ^ 4 * ∫ s in Ioo a b, (w₂ s) ^ 2`. -/
theorem zero_endpoint_value_l2_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r) :
    ∫ x in Ioo a b, (w x) ^ 2 ≤ (b - a) ^ 4 * ∫ s in Ioo a b, (w₂ s) ^ 2 := by
  have hint : IntegrableOn (fun x ↦ (w x) ^ 2) (Ioo a b) volume :=
    ((hw.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hle : ∀ x ∈ Ioo a b, (w x) ^ 2 ≤ (b - a) ^ 3 * ∫ s in Ioo a b, (w₂ s) ^ 2 := fun x hx ↦ by
    simpa only [sq_abs] using zero_endpoint_value_sq_le hab hwa hwb hftc₁ hw₂ hftc₂
      (Ioo_subset_Icc_self hx)
  exact (integral_Ioo_const_mul_le hab.le hint hle).trans_eq (by ring)

private lemma abs_integral_sub_mul_le_of_bound {a b x t M : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (ht : t ∈ Icc a b) {g : ℝ → ℝ}
    (hgI : IntervalIntegrable g volume a b) (hgM : ∀ s ∈ Icc a b, |g s| ≤ M) :
    |∫ s in x..t, (t - s) * g s| ≤ (t - x) ^ 2 / 2 * M := by
  have hg_xt : IntervalIntegrable g volume x t :=
    hgI.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
  have hint : IntervalIntegrable (fun s ↦ (t - s) * g s) volume x t :=
    hg_xt.continuousOn_mul (continuous_const.sub continuous_id).continuousOn
  rcases le_or_gt x t with hxt | htx
  · have hnorm : |∫ s in x..t, (t - s) * g s| ≤ ∫ s in x..t, |(t - s) * g s| :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) hxt
    have hint_lin : IntervalIntegrable (fun s ↦ (t - s) * M) volume x t :=
      ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable x t
    have hmono := intervalIntegral.integral_mono_on hxt hint.abs hint_lin fun s hs ↦ by
      have hsIcc : s ∈ Icc a b := ⟨hx.1.trans hs.1, hs.2.trans ht.2⟩
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2)]
      exact mul_le_mul_of_nonneg_left (hgM s hsIcc) (sub_nonneg.mpr hs.2)
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(t - r) ^ 2 / 2 * M) ((t - s) * M) s :=
      fun s ↦ by
        have hp := ((hasDerivAt_const s t).sub (hasDerivAt_id s)).pow 2
        refine ((hp.neg.div_const 2).mul_const M).congr_deriv ?_
        change -(↑2 * (t - s) ^ (2 - 1) * (0 - 1)) / 2 * M = (t - s) * M
        norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s) hint_lin] at hmono
    exact hnorm.trans (hmono.trans_eq (by ring))
  · have hsymm : |∫ s in x..t, (t - s) * g s| = |∫ s in t..x, (s - t) * g s| := by
      have heq : ∫ s in t..x, (t - s) * g s = -(∫ s in t..x, (s - t) * g s) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun s _ ↦ by ring
      rw [intervalIntegral.integral_symm, abs_neg, heq, abs_neg]
    rw [hsymm]
    have hnorm : |∫ s in t..x, (s - t) * g s| ≤ ∫ s in t..x, |(s - t) * g s| :=
      intervalIntegral.abs_integral_le_integral_abs (μ := volume) htx.le
    have hint_s : IntervalIntegrable (fun s ↦ (s - t) * g s) volume t x :=
      hg_xt.symm.continuousOn_mul (continuous_id.sub continuous_const).continuousOn
    have hint_lin : IntervalIntegrable (fun s ↦ (s - t) * M) volume t x :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable t x
    have hmono := intervalIntegral.integral_mono_on htx.le hint_s.abs hint_lin fun s hs ↦ by
      have hsIcc : s ∈ Icc a b := ⟨ht.1.trans hs.1, hs.2.trans hx.2⟩
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      exact mul_le_mul_of_nonneg_left (hgM s hsIcc) (sub_nonneg.mpr hs.1)
    have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ (r - t) ^ 2 / 2 * M) ((s - t) * M) s :=
      fun s ↦ by
        have hp := ((hasDerivAt_id s).sub_const t).pow 2
        refine ((hp.div_const 2).mul_const M).congr_deriv ?_
        change ↑2 * (s - t) ^ (2 - 1) * 1 / 2 * M = (s - t) * M
        norm_num
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s) hint_lin] at hmono
    exact hnorm.trans (hmono.trans_eq (by ring))

/-- **Uniform first-derivative `L^∞` interpolation bound**: if `|w₂ s| ≤ M` on `[a, b]` and
`w a = w b = 0`, then `∀ x ∈ Icc a b, |w₁ x| ≤ (b - a) * M`. -/
theorem zero_endpoint_deriv_abs_le_of_bound {a b M : ℝ} (hab : a < b)
    {w w₁ w₂ : ℝ → ℝ} (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    (hw₂_bound : ∀ s ∈ Icc a b, |w₂ s| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |w₁ x| ≤ (b - a) * M := by
  have hrep := zero_endpoint_deriv_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hw₂I := memLp_two_intervalIntegrable hab.le hw₂
  have h1 := abs_integral_sub_mul_le_of_bound hab hx (left_mem_Icc.mpr hab.le) hw₂I hw₂_bound
  have h2 := abs_integral_sub_mul_le_of_bound hab hx (right_mem_Icc.mpr hab.le) hw₂I hw₂_bound
  have hba : 0 < b - a := sub_pos.mpr hab
  have hM : 0 ≤ M := (abs_nonneg (w₂ a)).trans (hw₂_bound a (left_mem_Icc.mpr hab.le))
  have hcomb : |(b - a) * w₁ x| ≤ (b - a) ^ 2 * M := by
    rw [hrep]
    have htri := abs_sub (∫ s in x..a, (a - s) * w₂ s) (∫ s in x..b, (b - s) * w₂ s)
    have hsq_sum : (a - x) ^ 2 + (b - x) ^ 2 ≤ 2 * (b - a) ^ 2 := by
      nlinarith [sq_le_sq' (by linarith [hx.1, hx.2] : -(b - a) ≤ a - x)
          (by linarith [hx.1, hx.2] : a - x ≤ b - a),
        sq_le_sq' (by linarith [hx.1, hx.2] : -(b - a) ≤ b - x)
          (by linarith [hx.1, hx.2] : b - x ≤ b - a)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2), hM]
  rw [abs_mul, abs_of_pos hba] at hcomb
  exact le_of_mul_le_mul_left (hcomb.trans_eq (by ring)) hba

/-- **Uniform pointwise `L^∞` interpolation bound**: if `|w₂ s| ≤ M` on `[a, b]` and
`w a = w b = 0`, then `∀ x ∈ Icc a b, |w x| ≤ (b - a) ^ 2 * M`. -/
theorem zero_endpoint_value_abs_le_of_bound {a b M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    {w w₁ w₂ : ℝ → ℝ} (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    (hw₂_bound : ∀ s ∈ Icc a b, |w₂ s| ≤ M) {x : ℝ} (hx : x ∈ Icc a b) :
    |w x| ≤ (b - a) ^ 2 * M := by
  have hrep := zero_endpoint_value_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hw₂I := memLp_two_intervalIntegrable hab.le hw₂
  have h1 := abs_integral_sub_mul_le_of_bound hab hx (left_mem_Icc.mpr hab.le) hw₂I hw₂_bound
  have h2 := abs_integral_sub_mul_le_of_bound hab hx (right_mem_Icc.mpr hab.le) hw₂I hw₂_bound
  have hba : 0 < b - a := sub_pos.mpr hab
  have hbx : |b - x| = b - x := abs_of_nonneg (sub_nonneg.mpr hx.2)
  have hax : |a - x| = x - a := by rw [abs_sub_comm]; exact abs_of_nonneg (sub_nonneg.mpr hx.1)
  have hcomb : |(b - a) * w x| ≤ (b - a) ^ 3 * M := by
    rw [show |(b - a) * w x| = |-(b - a) * w x| by rw [neg_mul, abs_neg], hrep]
    have htri := abs_sub ((b - x) * ∫ s in x..a, (a - s) * w₂ s)
      ((a - x) * ∫ s in x..b, (b - s) * w₂ s)
    rw [abs_mul, abs_mul, hbx, hax] at htri
    have hmul1 : (b - x) * |∫ s in x..a, (a - s) * w₂ s| ≤
        (b - x) * ((a - x) ^ 2 / 2 * M) := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hx.2)
    have hmul2 : (x - a) * |∫ s in x..b, (b - s) * w₂ s| ≤
        (x - a) * ((b - x) ^ 2 / 2 * M) := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hx.1)
    have hquarter : (b - x) * (x - a) ≤ (b - a) ^ 2 / 4 := by
      nlinarith [sq_nonneg ((b - x) - (x - a))]
    have hle : (b - x) * (x - a) * (b - a) / 2 ≤ (b - a) ^ 3 := by nlinarith [hquarter, hba]
    have hfinal : (b - x) * (x - a) * (b - a) / 2 * M ≤ (b - a) ^ 3 * M :=
      mul_le_mul_of_nonneg_right hle hM
    nlinarith [show (b - x) * ((a - x) ^ 2 / 2 * M) + (x - a) * ((b - x) ^ 2 / 2 * M) =
      (b - x) * (x - a) * (b - a) / 2 * M by ring]
  rw [abs_mul, abs_of_pos hba] at hcomb
  exact le_of_mul_le_mul_left (hcomb.trans_eq (by ring)) hba

private lemma integral_sub_const_linear_left (a x : ℝ) :
    ∫ s in x..a, (a - s) = (x - a) ^ 2 / 2 := by
  have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(a - r) ^ 2 / 2) (a - s) s := fun s ↦ by
    have hp := ((hasDerivAt_const s a).sub (hasDerivAt_id s)).pow 2
    refine (hp.neg.div_const 2).congr_deriv ?_
    change -(↑2 * (a - s) ^ (2 - 1) * (0 - 1)) / 2 = a - s
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
    ((continuous_const.sub continuous_id).intervalIntegrable x a)]
  ring

private lemma integral_sub_const_linear_right (b x : ℝ) :
    ∫ s in x..b, (b - s) = (b - x) ^ 2 / 2 := by
  have hprim : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -(b - r) ^ 2 / 2) (b - s) s := fun s ↦ by
    have hp := ((hasDerivAt_const s b).sub (hasDerivAt_id s)).pow 2
    refine (hp.neg.div_const 2).congr_deriv ?_
    change -(↑2 * (b - s) ^ (2 - 1) * (0 - 1)) / 2 = b - s
    norm_num
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
    ((continuous_const.sub continuous_id).intervalIntegrable x b)]
  ring

private lemma integral_sub_const_shift_left {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b)
    {w₂ : ℝ → ℝ} (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b))) :
    ∫ s in x..a, (a - s) * (w₂ s - w₂ x) =
      (∫ s in x..a, (a - s) * w₂ s) - ((x - a) ^ 2 / 2) * w₂ x := by
  have hIa := intervalIntegrable_sub_mul_of_memLp hab (left_mem_Icc.mpr hab) hx hw₂
  have hCa : IntervalIntegrable (fun s : ℝ ↦ (a - s) * w₂ x) volume x a :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable x a
  have hfun : (fun s : ℝ ↦ (a - s) * (w₂ s - w₂ x)) =
      fun s ↦ (a - s) * w₂ s - (a - s) * w₂ x := funext fun s ↦ by ring
  rw [hfun, intervalIntegral.integral_sub hIa hCa, intervalIntegral.integral_mul_const,
    integral_sub_const_linear_left]

private lemma integral_sub_const_shift_right {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b)
    {w₂ : ℝ → ℝ} (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b))) :
    ∫ s in x..b, (b - s) * (w₂ s - w₂ x) =
      (∫ s in x..b, (b - s) * w₂ s) - ((b - x) ^ 2 / 2) * w₂ x := by
  have hIb := intervalIntegrable_sub_mul_of_memLp hab (right_mem_Icc.mpr hab) hx hw₂
  have hCb : IntervalIntegrable (fun s : ℝ ↦ (b - s) * w₂ x) volume x b :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable x b
  have hfun : (fun s : ℝ ↦ (b - s) * (w₂ s - w₂ x)) =
      fun s ↦ (b - s) * w₂ s - (b - s) * w₂ x := funext fun s ↦ by ring
  rw [hfun, intervalIntegral.integral_sub hIb hCb, intervalIntegral.integral_mul_const,
    integral_sub_const_linear_right]

/-- **Exact quadratic-bubble remainder identity** (Section 3, lines 231–234):
for `w a = w b = 0`, subtracting the constant `w₂ x` term gives
`w x - (1 / 2) * ((x - a) * (x - b)) * w₂ x =`
`-((b - x) / (b - a)) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) +`
`((a - x) / (b - a)) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))`. -/
theorem zero_endpoint_bubble_remainder_eq {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x =
      -((b - x) / (b - a)) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) +
        ((a - x) / (b - a)) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x)) := by
  have hrep := zero_endpoint_value_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [integral_sub_const_shift_left hab.le hx hw₂, integral_sub_const_shift_right hab.le hx hw₂]
  have hw : w x = -((b - x) / (b - a)) * (∫ s in x..a, (a - s) * w₂ s) +
      ((a - x) / (b - a)) * (∫ s in x..b, (b - s) * w₂ s) := by
    field_simp [hba]
    linarith
  rw [hw]
  field_simp [hba]
  ring

/-- **Exact quadratic-bubble derivative remainder identity**:
`w₁ x - (1 / 2) * (2 * x - a - b) * w₂ x =`
`(1 / (b - a)) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) -`
`(1 / (b - a)) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))`. -/
theorem zero_endpoint_bubble_deriv_remainder_eq {a b : ℝ} (hab : a < b) {w w₁ w₂ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x =
      (1 / (b - a)) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) -
        (1 / (b - a)) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x)) := by
  have hrep := zero_endpoint_deriv_integral_rep hab hwa hwb hftc₁ hw₂ hftc₂ hx
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  rw [integral_sub_const_shift_left hab.le hx hw₂, integral_sub_const_shift_right hab.le hx hw₂]
  have hw₁x : w₁ x = (1 / (b - a)) * (∫ s in x..a, (a - s) * w₂ s) -
      (1 / (b - a)) * (∫ s in x..b, (b - s) * w₂ s) := by
    field_simp [hba]
    linarith
  rw [hw₁x]
  field_simp [hba]
  ring

private lemma sq_sub_le_mul_integral_sq_of_ftc {a b : ℝ} (hab : a < b) {w₂ w₃ : ℝ → ℝ}
    (hw₃ : MemLp w₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₂ t - w₂ s = ∫ r in s..t, w₃ r)
    {s x : ℝ} (hs : s ∈ Icc a b) (hx : x ∈ Icc a b) :
    (w₂ s - w₂ x) ^ 2 ≤ (b - a) * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
  wlog hxs : x ≤ s generalizing x s
  · linarith [this hx hs (le_of_not_ge hxs), show (w₂ s - w₂ x) ^ 2 = (w₂ x - w₂ s) ^ 2 by ring]
  have hsub : Ioo x s ⊆ Ioo a b := Ioo_subset_Ioo hx.1 hs.2
  have hw₃_xs : MemLp w₃ 2 (volume.restrict (Ioo x s)) :=
    hw₃.mono_measure (Measure.restrict_mono hsub le_rfl)
  have h1_xs : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (volume.restrict (Ioo x s)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo x s)) := ⟨by simp [Real.volume_Ioo]⟩
    exact memLp_const 1
  have h1_int : ∫ _ in Ioo x s, (1 : ℝ) ^ 2 = s - x := by
    rw [setIntegral_const, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hxs), smul_eq_mul, one_pow, mul_one]
  have hftc_eq : w₂ s - w₂ x = ∫ r in Ioo x s, (1 : ℝ) * w₃ r := by
    simp_rw [one_mul]
    rw [hftc₃ x hx s hs, intervalIntegral.integral_of_le hxs, integral_Ioc_eq_integral_Ioo]
  have hcs : (w₂ s - w₂ x) ^ 2 ≤ (s - x) * ∫ r in Ioo x s, (w₃ r) ^ 2 := by
    rw [hftc_eq]
    exact (l2_cs_sq_Ioo h1_xs hw₃_xs).trans_eq (by rw [h1_int])
  have hint_mono : ∫ r in Ioo x s, (w₃ r) ^ 2 ≤ ∫ r in Ioo a b, (w₃ r) ^ 2 :=
    setIntegral_mono_set (memLp_two_sq_integrableOn hw₃) (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsub.eventuallySubset
  exact hcs.trans (mul_le_mul (by linarith [hx.1, hs.2]) hint_mono
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) (sub_nonneg.mpr hab.le))

private lemma integral_sub_apply_sq_le {a b : ℝ} (hab : a < b) {w₂ w₃ : ℝ → ℝ}
    (hw₂ : MemLp w₂ 2 (volume.restrict (Ioo a b)))
    (hw₃ : MemLp w₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₂ t - w₂ s = ∫ r in s..t, w₃ r)
    {x : ℝ} (hx : x ∈ Icc a b) :
    ∫ s in Ioo a b, (w₂ s - w₂ x) ^ 2 ≤ (b - a) ^ 2 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
  have hint_g : IntegrableOn (fun s ↦ (w₂ s - w₂ x) ^ 2) (Ioo a b) volume :=
    memLp_two_sq_integrableOn (memLp_sub_apply_const_Ioo x hw₂)
  exact (integral_Ioo_const_mul_le hab.le hint_g fun s hs ↦
    sq_sub_le_mul_integral_sq_of_ftc hab hw₃ hftc₃ (Ioo_subset_Icc_self hs) hx).trans_eq (by ring)

/-- **Local third-order (`O(h³)`) quadratic-bubble `L²` interpolation remainder estimate**
(Section 3, lines 231–234): for `w a = w b = 0` and `w₂` with FTC derivative `w₃ ∈ L²(a, b)`,
`∫ x in Ioo a b, (w x - (1 / 2) * ((x - a) * (x - b)) * w₂ x) ^ 2 ≤`
`(b - a) ^ 6 * ∫ r in Ioo a b, (w₃ r) ^ 2`. -/
theorem cubic_bubble_interp_l2_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ w₃ : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : ContinuousOn w₂ (Icc a b))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    (hw₃ : MemLp w₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₂ t - w₂ s = ∫ r in s..t, w₃ r) :
    ∫ x in Ioo a b, (w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x) ^ 2 ≤
      (b - a) ^ 6 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
  have hw₂_mem := memLp_continuousOn_Ioo hw₂
  have hrem_cont : ContinuousOn (fun x ↦ w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x)
      (Icc a b) :=
    hw.sub ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_id.sub continuousOn_const))).mul hw₂)
  have hint : IntegrableOn (fun x ↦ (w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x) ^ 2)
      (Ioo a b) volume := ((hrem_cont.pow 2).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hba : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ x ∈ Ioo a b,
      (w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x) ^ 2 ≤
        (b - a) ^ 5 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
    intro x hx
    have hxIcc := Ioo_subset_Icc_self hx
    have hrep := zero_endpoint_bubble_remainder_eq hab hwa hwb hftc₁ hw₂_mem hftc₂ hxIcc
    have hval := value_sq_bound_aux hab hxIcc (memLp_sub_apply_const_Ioo x hw₂_mem)
    have hsub_sq := integral_sub_apply_sq_le hab hw₂_mem hw₃ hftc₃ hxIcc
    have hmain : (-(b - x) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) +
        (a - x) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))) ^ 2 ≤
        (b - a) ^ 7 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
      have heq : (-(b - x) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) +
          (a - x) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))) ^ 2 =
          ((b - x) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) -
            (a - x) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))) ^ 2 := by ring
      rw [heq]
      exact (hval.trans (mul_le_mul_of_nonneg_left hsub_sq (pow_nonneg hba.le 5))).trans_eq
        (by ring)
    have hmul : (b - a) ^ 2 * (w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x) ^ 2 ≤
        (b - a) ^ 2 * ((b - a) ^ 5 * ∫ r in Ioo a b, (w₃ r) ^ 2) := by
      have hlhs : (b - a) ^ 2 * (w x - (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₂ x) ^ 2 =
          (-(b - x) * (∫ s in x..a, (a - s) * (w₂ s - w₂ x)) +
            (a - x) * (∫ s in x..b, (b - s) * (w₂ s - w₂ x))) ^ 2 := by
        rw [hrep]
        field_simp [hba.ne']
      rw [hlhs]
      exact hmain.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul (pow_pos hba 2)
  exact (integral_Ioo_const_mul_le hab.le hint hpt).trans_eq (by ring)

/-- **Local second-order (`O(h²)`) quadratic-bubble derivative `L²` remainder estimate**:
`∫ x in Ioo a b,`
`(w₁ x - (1 / 2) * (2 * x - a - b) * w₂ x - (1 / 2) * ((x - a) * (x - b)) * w₃ x) ^ 2`
`≤ 2 * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2`. -/
theorem cubic_bubble_interp_deriv_l2_sq_le {a b : ℝ} (hab : a < b) {w w₁ w₂ w₃ : ℝ → ℝ}
    (hwa : w a = 0) (hwb : w b = 0) (hw₁ : ContinuousOn w₁ (Icc a b))
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w t - w s = ∫ r in s..t, w₁ r)
    (hw₂ : ContinuousOn w₂ (Icc a b))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₁ t - w₁ s = ∫ r in s..t, w₂ r)
    (hw₃ : MemLp w₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, w₂ t - w₂ s = ∫ r in s..t, w₃ r) :
    ∫ x in Ioo a b,
        (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x -
          (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤
      2 * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
  have hw₂_mem := memLp_continuousOn_Ioo hw₂
  have h1_cont : ContinuousOn (fun x ↦ w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) (Icc a b) :=
    hw₁.sub ((continuousOn_const.mul
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).sub
        continuousOn_const)).mul hw₂)
  have h1_mem := memLp_continuousOn_Ioo h1_cont
  have hba : 0 < b - a := sub_pos.mpr hab
  have h2_bd : ∀ x ∈ Ioo a b, |(1 / 2 : ℝ) * ((x - a) * (x - b))| ≤ (b - a) ^ 2 / 8 := fun x hx ↦ by
    have hnonpos : (x - a) * (x - b) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx.1.le) (sub_nonpos.mpr hx.2.le)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonpos hnonpos]
    nlinarith [sq_nonneg (2 * x - a - b)]
  have h2_mem : MemLp (fun x ↦ (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x)
      2 (volume.restrict (Ioo a b)) := by
    have hsm : AEStronglyMeasurable (fun x : ℝ ↦ (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x)
        (volume.restrict (Ioo a b)) :=
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_id.sub continuousOn_const))).aestronglyMeasurable
        measurableSet_Ioo).mul hw₃.aestronglyMeasurable
    refine (hw₃.const_mul ((b - a) ^ 2 / 8)).mono hsm
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ ?_)
    have hbd_nn : 0 ≤ (b - a) ^ 2 / 8 := div_nonneg (sq_nonneg _) (by norm_num)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    conv_lhs => rw [abs_mul]
    conv_rhs => rw [abs_mul, abs_of_nonneg hbd_nn]
    exact mul_le_mul_of_nonneg_right (h2_bd x hx) (abs_nonneg _)
  have hint_tot := (h1_mem.sub h2_mem).integrable_sq
  have hint_1 := h1_mem.integrable_sq
  have hint_2 := h2_mem.integrable_sq
  have hpt_1 : ∀ x ∈ Ioo a b,
      (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 ≤
        (2 / 3 : ℝ) * (b - a) ^ 3 * ∫ r in Ioo a b, (w₃ r) ^ 2 := fun x hx ↦ by
    have hxIcc := Ioo_subset_Icc_self hx
    have hrep := zero_endpoint_bubble_deriv_remainder_eq hab hwa hwb hftc₁ hw₂_mem hftc₂ hxIcc
    have hder := deriv_sq_bound_aux hab hxIcc (memLp_sub_apply_const_Ioo x hw₂_mem)
    have hsub_sq := integral_sub_apply_sq_le hab hw₂_mem hw₃ hftc₃ hxIcc
    have hmain : ((∫ s in x..a, (a - s) * (w₂ s - w₂ x)) -
        ∫ s in x..b, (b - s) * (w₂ s - w₂ x)) ^ 2 ≤
        (2 / 3 : ℝ) * (b - a) ^ 5 * ∫ r in Ioo a b, (w₃ r) ^ 2 :=
      (hder.trans (mul_le_mul_of_nonneg_left hsub_sq (by positivity))).trans_eq (by ring)
    have hmul : (b - a) ^ 2 * (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 ≤
        (b - a) ^ 2 * ((2 / 3 : ℝ) * (b - a) ^ 3 * ∫ r in Ioo a b, (w₃ r) ^ 2) := by
      have hlhs : (b - a) ^ 2 * (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 =
          ((∫ s in x..a, (a - s) * (w₂ s - w₂ x)) -
            ∫ s in x..b, (b - s) * (w₂ s - w₂ x)) ^ 2 := by rw [hrep]; field_simp [hba.ne']
      rw [hlhs]
      exact hmain.trans_eq (by ring)
    exact le_of_mul_le_mul_left hmul (pow_pos hba 2)
  have hI1 : ∫ x in Ioo a b, (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 ≤
      (2 / 3 : ℝ) * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2 :=
    (integral_Ioo_const_mul_le hab.le hint_1 hpt_1).trans_eq (by ring)
  have hI2 : ∫ x in Ioo a b, ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤
      ((b - a) ^ 4 / 64) * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
    have hconst_mul := (memLp_two_sq_integrableOn hw₃).const_mul ((b - a) ^ 4 / 64)
    have hpt_2 : ∀ x ∈ Ioo a b,
        ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤ ((b - a) ^ 4 / 64) * (w₃ x) ^ 2 := by
      intro x hx
      have hsq : ((1 / 2 : ℝ) * ((x - a) * (x - b))) ^ 2 ≤ (b - a) ^ 4 / 64 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (h2_bd x hx) 2).trans_eq (by ring)
      calc
        ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2
            = ((1 / 2 : ℝ) * ((x - a) * (x - b))) ^ 2 * (w₃ x) ^ 2 := by ring
        _ ≤ ((b - a) ^ 4 / 64) * (w₃ x) ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      ∫ x in Ioo a b, ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2
          ≤ ∫ x in Ioo a b, ((b - a) ^ 4 / 64) * (w₃ x) ^ 2 :=
        setIntegral_mono_on hint_2 hconst_mul measurableSet_Ioo hpt_2
      _ = ((b - a) ^ 4 / 64) * ∫ r in Ioo a b, (w₃ r) ^ 2 := integral_const_mul _ _
  have hsq_sum_int :
      ∫ x in Ioo a b, (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x -
        (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤
        (2 * ∫ x in Ioo a b, (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2) +
          2 * ∫ x in Ioo a b, ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 := by
    have hpt_sq : ∀ x ∈ Ioo a b,
        (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x -
          (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤
          2 * (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 +
            2 * ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 := fun x _ ↦ by
      nlinarith [sq_nonneg ((w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) +
        ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x))]
    have hmono := setIntegral_mono_on hint_tot
      ((hint_1.const_mul 2).add (hint_2.const_mul 2)) measurableSet_Ioo hpt_sq
    change ∫ x in Ioo a b, (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x -
        (1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2 ≤
      ∫ x in Ioo a b, (2 * (w₁ x - (1 / 2 : ℝ) * (2 * x - a - b) * w₂ x) ^ 2 +
        2 * ((1 / 2 : ℝ) * ((x - a) * (x - b)) * w₃ x) ^ 2) at hmono
    rw [integral_add (hint_1.const_mul 2) (hint_2.const_mul 2),
      integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hI3_nn : 0 ≤ ∫ r in Ioo a b, (w₃ r) ^ 2 := setIntegral_nonneg measurableSet_Ioo fun _ _ ↦
    sq_nonneg _
  have hcomb : 2 * ((2 / 3 : ℝ) * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2) +
      2 * (((b - a) ^ 4 / 64) * ∫ r in Ioo a b, (w₃ r) ^ 2) ≤
      2 * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2 := by
    calc
      2 * ((2 / 3 : ℝ) * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2) +
          2 * (((b - a) ^ 4 / 64) * ∫ r in Ioo a b, (w₃ r) ^ 2)
          = (2 * (2 / 3 : ℝ) + 2 * (1 / 64 : ℝ)) * ((b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2) := by
        ring
      _ ≤ 2 * (b - a) ^ 4 * ∫ r in Ioo a b, (w₃ r) ^ 2 :=
        (mul_le_mul_of_nonneg_right (by norm_num : 2 * (2 / 3 : ℝ) + 2 * (1 / 64 : ℝ) ≤ 2)
          (mul_nonneg (pow_nonneg hba.le 4) hI3_nn)).trans_eq (by ring)
  exact (hsq_sum_int.trans (add_le_add (mul_le_mul_of_nonneg_left hI1 zero_le_two)
    (mul_le_mul_of_nonneg_left hI2 zero_le_two))).trans hcomb

private lemma endpoint_sub_ftc {a b : ℝ} {u u₁ u₂ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Icc a b))
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u t - u s = ∫ r in s..t, u₁ r)
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u₁ t - u₁ s = ∫ r in s..t, u₂ r) :
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (u t - Real.endpointLinearInterp a b u t) - (u s - Real.endpointLinearInterp a b u s) =
        ∫ r in s..t, (u₁ r - (u b - u a) / (b - a))) ∧
    (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      (u₁ t - (u b - u a) / (b - a)) - (u₁ s - (u b - u a) / (b - a)) = ∫ r in s..t, u₂ r) := by
  refine ⟨fun s hs t ht ↦ ?_, fun s hs t ht ↦ ?_⟩
  · have hI : IntervalIntegrable u₁ volume s t :=
      (hu₁.mono (uIcc_subset_Icc hs ht)).intervalIntegrable
    have hC : IntervalIntegrable (fun _ : ℝ ↦ (u b - u a) / (b - a)) volume s t :=
      intervalIntegrable_const
    rw [intervalIntegral.integral_sub hI hC, ← hftc₁ s hs t ht, intervalIntegral.integral_const,
      smul_eq_mul]
    simp only [Real.endpointLinearInterp_def]
    ring
  · have hsub : (u₁ t - (u b - u a) / (b - a)) - (u₁ s - (u b - u a) / (b - a)) =
        u₁ t - u₁ s := by ring
    rw [hsub]
    exact hftc₂ s hs t ht

/-- **Corollary for arbitrary functions `u`** (Section 3, lines 231–234):
`∫ x in Ioo a b,`
`(u x - Real.endpointLinearInterp a b u x - (1 / 2) * ((x - a) * (x - b)) * u₂ x) ^ 2`
`≤ (b - a) ^ 6 * ∫ r in Ioo a b, (u₃ r) ^ 2`. -/
theorem endpointLinearInterp_bubble_l2_sq_le {a b : ℝ} (hab : a < b) {u u₁ u₂ u₃ : ℝ → ℝ}
    (hu : ContinuousOn u (Icc a b)) (hu₁ : ContinuousOn u₁ (Icc a b))
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u t - u s = ∫ r in s..t, u₁ r)
    (hu₂ : ContinuousOn u₂ (Icc a b))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u₁ t - u₁ s = ∫ r in s..t, u₂ r)
    (hu₃ : MemLp u₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u₂ t - u₂ s = ∫ r in s..t, u₃ r) :
    ∫ x in Ioo a b,
        (u x - Real.endpointLinearInterp a b u x -
          (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₂ x) ^ 2 ≤
      (b - a) ^ 6 * ∫ r in Ioo a b, (u₃ r) ^ 2 := by
  obtain ⟨hftc_w, hftc_w1⟩ := endpoint_sub_ftc hu₁ hftc₁ hftc₂
  exact cubic_bubble_interp_l2_sq_le hab
    (hu.sub (Real.continuous_endpointLinearInterp a b u).continuousOn)
    (by simp) (by simp [Real.endpointLinearInterp_right hab.ne])
    hftc_w hu₂ hftc_w1 hu₃ hftc₃

/-- **Derivative corollary for arbitrary functions `u`**:
`∫ x in Ioo a b, (u₁ x - (u b - u a) / (b - a) - (1 / 2) * (2 * x - a - b) * u₂ x -`
`(1 / 2) * ((x - a) * (x - b)) * u₃ x) ^ 2 ≤ 2 * (b - a) ^ 4 * ∫ r in Ioo a b, (u₃ r) ^ 2`. -/
theorem endpointLinearInterp_bubble_deriv_l2_sq_le {a b : ℝ} (hab : a < b) {u u₁ u₂ u₃ : ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (Icc a b))
    (hftc₁ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u t - u s = ∫ r in s..t, u₁ r)
    (hu₂ : ContinuousOn u₂ (Icc a b))
    (hftc₂ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u₁ t - u₁ s = ∫ r in s..t, u₂ r)
    (hu₃ : MemLp u₃ 2 (volume.restrict (Ioo a b)))
    (hftc₃ : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, u₂ t - u₂ s = ∫ r in s..t, u₃ r) :
    ∫ x in Ioo a b,
        (u₁ x - (u b - u a) / (b - a) - (1 / 2 : ℝ) * (2 * x - a - b) * u₂ x -
          (1 / 2 : ℝ) * ((x - a) * (x - b)) * u₃ x) ^ 2 ≤
      2 * (b - a) ^ 4 * ∫ r in Ioo a b, (u₃ r) ^ 2 := by
  obtain ⟨hftc_w, hftc_w1⟩ := endpoint_sub_ftc hu₁ hftc₁ hftc₂
  exact cubic_bubble_interp_deriv_l2_sq_le hab
    (by simp) (by simp [Real.endpointLinearInterp_right hab.ne])
    (hu₁.sub continuousOn_const) hftc_w hu₂ hftc_w1 hu₃ hftc₃

end LocalInterpolationRemainder

end Papers.arxiv_2108_06627

end

