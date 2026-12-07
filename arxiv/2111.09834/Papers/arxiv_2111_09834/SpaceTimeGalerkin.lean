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

public import PaperLib.Order.Interval.Subdivision
public import Mathlib.LinearAlgebra.Lagrange
public import Papers.arxiv_2111_09834.VariationalFormulation
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Space-Time Continuous Galerkin Discretization `cG(q_t, q_s)`

Formalization of Section 2.2 (`\S 2.2`) of Chaudhry, Estep, Giannini, Stevens, and Tavener,
*"Error estimation for the time to a threshold value in evolutionary partial differential
equations"* (`PDE_NSQOI_BIT.tex`).

## Main declarations

* Temporal Lagrange slab bases and spaces (`eq:FE_space`): `uniformSlabNodes`,
  `uniformSlabNodes_def`, `uniformSlabNodes_zero_deg`, `uniformSlabNodes_apply_of_pos`,
  `strictMono_uniformSlabNodes`, `uniformSlabNodes_injective`, `uniformSlabNodes_mem_Icc`,
  `slabExpansion`, `slabExpansion_def`, `slabExpansion_apply`, `slabTimeDeriv`,
  `slabTimeDeriv_def`, `slabTimeDeriv_apply`, `slabExpansion_zero`, `slabExpansion_add`,
  `slabExpansion_smul`, `slabExpansion_node`, `continuous_slabExpansion`,
  `continuous_slabTimeDeriv`,
  `hasDerivAt_slabExpansion`, `slabSpace`, `slabSpace_def`, `mem_slabSpace_iff`,
  `eval_mem_of_mem_slabSpace`, `continuous_of_mem_slabSpace`, `memLp_of_mem_slabSpace`,
  `eq_slabExpansion_eval_of_mem_slabSpace`, `poly_smul_mem_slabSpace`,
  `mem_slabSpace_iff_exists_monomial`, `mem_slabSpace_iff_exists_poly_sum`,
  `slabSpace_eq_of_injective`, `eq_of_eqOn_Icc_mem_slabSpace`, `slabSpace_mono_degree`,
  `slabTimeDeriv_mem_slabSpace`, `exists_hasDerivAt_mem_slabSpace`, `deriv_mem_slabSpace`.
* Global continuous-in-time space-time spaces and right derivatives: `spaceTimeTrialSpace`,
  `spaceTimeTrialSpace_def`, `mem_spaceTimeTrialSpace_iff`,
  `continuousOn_of_mem_spaceTimeTrialSpace`, `memLp_of_mem_spaceTimeTrialSpace`,
  `eval_mem_of_mem_spaceTimeTrialSpace`, `spaceTimeTrialSpace_eq_of_injective`,
  `hasDerivWithinAt_Ioi_of_mem_spaceTimeTrialSpace`,
  `intervalIntegrable_comp_derivWithin_Ioi_of_mem_spaceTimeTrialSpace`,
  `intervalIntegrable_comp_of_mem_spaceTimeTrialSpace`.
* Continuous Galerkin method (`eq:cG_forward`): `HasCGForward`, `hasCGForward_def`,
  `hasCGForward_iff`, `intervalIntegrable_lhs_of_mem_spaceTimeTrialSpace`,
  `hasCGForward_iff_lagrange_basis`, `hasCGForward_iff_monomial`,
  `hasCGForward_of_hasWeakTimeEvoForm`.
* Non-vacuity and separation witnesses: `exists_slabSpace_strict_mono_witness`,
  `exists_cG_consistency_and_nonSolution_witness`.

## Source correspondence

`PDE_NSQOI_BIT.tex`: `\S 2.2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2111_09834

open MeasureTheory Set Filter TopologicalSpace intervalIntegral
open scoped BigOperators ENNReal InnerProductSpace Polynomial Topology

/-! ### 1. Temporal Slab Nodes, Lagrange Expansions, and Slab Spaces -/

section SlabLagrange

/-- Equispaced nodal family on `[a, b]` for degree `q_t` (midpoint if `q_t = 0`). -/
def uniformSlabNodes (a b : ℝ) (q_t : ℕ) (j : Fin (q_t + 1)) : ℝ :=
  if q_t = 0 then (a + b) / 2 else a + ((j : ℕ) : ℝ) / (q_t : ℝ) * (b - a)

theorem uniformSlabNodes_def (a b : ℝ) (q_t : ℕ) (j : Fin (q_t + 1)) :
    uniformSlabNodes a b q_t j =
      if q_t = 0 then (a + b) / 2 else a + ((j : ℕ) : ℝ) / (q_t : ℝ) * (b - a) := by rfl

@[simp, grind =]
theorem uniformSlabNodes_zero_deg (a b : ℝ) (j : Fin 1) :
    uniformSlabNodes a b 0 j = (a + b) / 2 := by simp [uniformSlabNodes_def]

/-- Explicit formula for `uniformSlabNodes` when `0 < q_t`. -/
theorem uniformSlabNodes_apply_of_pos {a b : ℝ} {q_t : ℕ} (hq : 0 < q_t) (j : Fin (q_t + 1)) :
    uniformSlabNodes a b q_t j = a + ((j : ℕ) : ℝ) / (q_t : ℝ) * (b - a) := by
  simp [uniformSlabNodes_def, hq.ne']

/-- Strict monotonicity of `uniformSlabNodes` when `a < b` and `0 < q_t`. -/
theorem strictMono_uniformSlabNodes {a b : ℝ} (hab : a < b) {q_t : ℕ} (hq : 0 < q_t) :
    StrictMono (uniformSlabNodes a b q_t) := fun i j hij ↦ by
  rw [uniformSlabNodes_apply_of_pos hq i, uniformSlabNodes_apply_of_pos hq j]
  have : (0 : ℝ) < q_t := Nat.cast_pos.mpr hq
  have : 0 < b - a := sub_pos.mpr hab
  gcongr
  exact Nat.cast_lt.mpr hij

/-- Injectivity of `uniformSlabNodes` on any nondegenerate interval `a < b`. -/
theorem uniformSlabNodes_injective {a b : ℝ} (hab : a < b) (q_t : ℕ) :
    Function.Injective (uniformSlabNodes a b q_t) := by
  rcases Nat.eq_zero_or_pos q_t with rfl | hq
  · exact fun _ _ _ ↦ Fin.ext (by omega)
  · exact (strictMono_uniformSlabNodes hab hq).injective

/-- Every uniform slab node lies in `[a, b]` when `a ≤ b`. -/
theorem uniformSlabNodes_mem_Icc {a b : ℝ} (hab : a ≤ b) (q_t : ℕ) (j : Fin (q_t + 1)) :
    uniformSlabNodes a b q_t j ∈ Set.Icc a b := by
  rcases Nat.eq_zero_or_pos q_t with rfl | hq
  · rw [uniformSlabNodes_zero_deg]
    exact ⟨by linarith, by linarith⟩
  · rw [uniformSlabNodes_apply_of_pos hq]
    have hle : ((j : ℕ) : ℝ) / (q_t : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hq)).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))
    have h0 : 0 ≤ ((j : ℕ) : ℝ) / (q_t : ℝ) := by positivity
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    exact ⟨by nlinarith, by nlinarith⟩

end SlabLagrange

section SlabExpansion

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- Temporal Lagrange expansion `∑ j, l_j(t) • v_j` of degree `q_t`. -/
def slabExpansion {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) : W :=
  ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).eval t • v j

theorem slabExpansion_def {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) :
    slabExpansion τ v t = ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).eval t • v j := by
  rfl

theorem slabExpansion_apply {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) :
    slabExpansion τ v t = ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).eval t • v j := by
  rfl

/-- Explicit time derivative `∑ j, l_j'(t) • v_j` of a temporal Lagrange expansion. -/
def slabTimeDeriv {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) : W :=
  ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).derivative.eval t • v j

theorem slabTimeDeriv_def {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) :
    slabTimeDeriv τ v t =
      ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).derivative.eval t • v j := by rfl

theorem slabTimeDeriv_apply {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) (t : ℝ) :
    slabTimeDeriv τ v t =
      ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).derivative.eval t • v j := by rfl

@[simp, grind =]
theorem slabExpansion_zero {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) :
    slabExpansion τ (0 : Fin (q_t + 1) → W) = 0 := by ext t; simp [slabExpansion_def]

/-- Additivity of `slabExpansion` in the nodal coefficient vector. -/
theorem slabExpansion_add {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v₁ v₂ : Fin (q_t + 1) → W) :
    slabExpansion τ (v₁ + v₂) = slabExpansion τ v₁ + slabExpansion τ v₂ := by
  ext t
  simp [slabExpansion_def, smul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `slabExpansion` in the nodal coefficient vector. -/
theorem slabExpansion_smul {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (c : ℝ) (v : Fin (q_t + 1) → W) :
    slabExpansion τ (c • v) = c • slabExpansion τ v := by
  ext t
  simp [slabExpansion_def, Finset.smul_sum, smul_comm c]

/-- Nodal interpolation property `slabExpansion τ v (τ i) = v i` for injective nodes `τ`. -/
@[simp]
theorem slabExpansion_node {q_t : ℕ} {τ : Fin (q_t + 1) → ℝ} (hτ : Function.Injective τ)
    (v : Fin (q_t + 1) → W) (i : Fin (q_t + 1)) :
    slabExpansion τ v (τ i) = v i := by
  rw [slabExpansion_apply, Finset.sum_eq_single i]
  · rw [Lagrange.eval_basis_self hτ.injOn (Finset.mem_univ i), one_smul]
  · exact fun j _ hji ↦ by rw [Lagrange.eval_basis_of_ne hji (Finset.mem_univ i), zero_smul]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

end SlabExpansion

section SlabSpace

section SlabMemLp

variable {W : Type*} [SeminormedAddCommGroup W]

private theorem memLp_Ioo_of_continuousOn {w : ℝ → W} {a b : ℝ}
    (hc : ContinuousOn w (Set.Icc a b)) : MemLp w 2 (volume.restrict (Set.Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a b)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact MemLp.of_eNorm_bound ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ENNReal.ofReal_ne_top ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hC t (Ioo_subset_Icc_self ht)))

end SlabMemLp

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hasDerivAt_real_smul_const {c : ℝ → ℝ} {c' x : ℝ} (hc : HasDerivAt c c' x)
    (w₀ : W) : HasDerivAt (fun t ↦ c t • w₀) (c' • w₀) x :=
  HasFDerivAtFilter.of_isLittleOTVS (Asymptotics.isLittleOTVS_iff_isLittleO.mpr
    (((Asymptotics.isLittleOTVS_iff_isLittleO.mp hc.isLittleOTVS).smul_isBigO
      (Asymptotics.isBigO_const_one (F := ℝ) w₀ (𝓝 x ×ˢ pure x))).congr
      (fun _ ↦ by simp [sub_smul, smul_smul]) (fun _ ↦ by simp)))

/-- Global continuity of any temporal Lagrange expansion `slabExpansion τ v`. -/
theorem continuous_slabExpansion {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) :
    Continuous (slabExpansion τ v) := by
  have hfn : slabExpansion τ v =
      fun t ↦ ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).eval t • v j :=
    funext (slabExpansion_def τ v)
  rw [hfn]
  exact continuous_finsetSum _ fun j _ ↦
    (Lagrange.basis Finset.univ τ j).continuous.smul continuous_const

/-- Global continuity of `slabTimeDeriv τ v`. -/
theorem continuous_slabTimeDeriv {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W) :
    Continuous (slabTimeDeriv τ v) := by
  have hfn : slabTimeDeriv τ v =
      fun t ↦ ∑ j : Fin (q_t + 1), (Lagrange.basis Finset.univ τ j).derivative.eval t • v j :=
    funext (slabTimeDeriv_def τ v)
  rw [hfn]
  exact continuous_finsetSum _ fun j _ ↦
    (Lagrange.basis Finset.univ τ j).derivative.continuous.smul continuous_const

/-- Classical differentiability of `slabExpansion τ v` with derivative `slabTimeDeriv τ v`. -/
theorem hasDerivAt_slabExpansion {q_t : ℕ} (τ : Fin (q_t + 1) → ℝ) (v : Fin (q_t + 1) → W)
    (t : ℝ) : HasDerivAt (slabExpansion τ v) (slabTimeDeriv τ v t) t := by
  refine HasFDerivAtFilter.of_isLittleOTVS ?_
  rw [Asymptotics.isLittleOTVS_iff_isLittleO]
  have hterm : ∀ j : Fin (q_t + 1), (fun p : ℝ × ℝ ↦ (Lagrange.basis Finset.univ τ j).eval p.1 •
      v j - (Lagrange.basis Finset.univ τ j).eval p.2 • v j - (p.1 - p.2) •
      (Lagrange.basis Finset.univ τ j).derivative.eval t • v j) =o[𝓝 t ×ˢ pure t]
      fun p : ℝ × ℝ ↦ p.1 - p.2 := fun j ↦ (Asymptotics.isLittleOTVS_iff_isLittleO.mp
    (hasDerivAt_real_smul_const ((Lagrange.basis Finset.univ τ j).hasDerivAt t)
      (v j)).isLittleOTVS).congr_left fun _ ↦ by simp [ContinuousLinearMap.toSpanSingleton_apply]
  refine ((Asymptotics.IsLittleO.sum (s := Finset.univ) fun j _ ↦ hterm j)).congr_left fun _ ↦ ?_
  simp only [slabExpansion_apply, slabTimeDeriv_apply, Finset.sum_apply, Finset.smul_sum,
    ContinuousLinearMap.toSpanSingleton_apply, Finset.sum_sub_distrib]

/-- Space-time finite element slab space `W_n^{q_t, q_s}` on a temporal slab. -/
def slabSpace (V_s : Submodule ℝ W) (q_t : ℕ) (τ : Fin (q_t + 1) → ℝ) : Submodule ℝ (ℝ → W) where
  carrier := {w : ℝ → W | ∃ v : Fin (q_t + 1) → W, (∀ j, v j ∈ V_s) ∧ w = slabExpansion τ v}
  zero_mem' := ⟨0, fun _ ↦ V_s.zero_mem, by ext t; simp⟩
  add_mem' := fun ⟨v₁, hv₁, h₁⟩ ⟨v₂, hv₂, h₂⟩ ↦
    ⟨v₁ + v₂, fun j ↦ V_s.add_mem (hv₁ j) (hv₂ j), h₁ ▸ h₂ ▸ (slabExpansion_add τ v₁ v₂).symm⟩
  smul_mem' c _ := fun ⟨v, hv, h⟩ ↦
    ⟨c • v, fun j ↦ V_s.smul_mem c (hv j), h ▸ (slabExpansion_smul τ c v).symm⟩

theorem slabSpace_def (V_s : Submodule ℝ W) (q_t : ℕ) (τ : Fin (q_t + 1) → ℝ) :
    (slabSpace V_s q_t τ : Set (ℝ → W)) = {w : ℝ → W | ∃ v : Fin (q_t + 1) → W,
      (∀ j, v j ∈ V_s) ∧ w = slabExpansion τ v} := by rfl

@[simp, grind =]
theorem mem_slabSpace_iff {V_s : Submodule ℝ W} {q_t : ℕ}
    {τ : Fin (q_t + 1) → ℝ} {w : ℝ → W} : w ∈ slabSpace V_s q_t τ ↔
      ∃ v : Fin (q_t + 1) → W, (∀ j, v j ∈ V_s) ∧ w = slabExpansion τ v := by rfl

variable {V_s : Submodule ℝ W} {q_t : ℕ} {τ : Fin (q_t + 1) → ℝ}

/-- Pointwise spatial-subspace membership `w t ∈ V_s` for `w ∈ slabSpace V_s q_t τ`. -/
theorem eval_mem_of_mem_slabSpace {w : ℝ → W} (hw : w ∈ slabSpace V_s q_t τ) (t : ℝ) :
    w t ∈ V_s := by
  obtain ⟨v, hv, rfl⟩ := mem_slabSpace_iff.mp hw
  rw [slabExpansion_apply]
  exact V_s.sum_mem fun j _ ↦ V_s.smul_mem _ (hv j)

/-- Continuity of every function in `slabSpace V_s q_t τ`. -/
theorem continuous_of_mem_slabSpace {w : ℝ → W} (hw : w ∈ slabSpace V_s q_t τ) :
    Continuous w := by
  obtain ⟨v, _, rfl⟩ := mem_slabSpace_iff.mp hw
  exact continuous_slabExpansion τ v

/-- Every slab function lies in `L²(a, b; W)` on any finite interval `(a, b)`. -/
theorem memLp_of_mem_slabSpace {w : ℝ → W} (hw : w ∈ slabSpace V_s q_t τ) (a b : ℝ) :
    MemLp w 2 (volume.restrict (Set.Ioo a b)) :=
  memLp_Ioo_of_continuousOn (continuous_of_mem_slabSpace hw).continuousOn

/-- Reconstruction of a slab function from its nodal evaluations `w (τ j)`. -/
theorem eq_slabExpansion_eval_of_mem_slabSpace (hτ : Function.Injective τ) {w : ℝ → W}
    (hw : w ∈ slabSpace V_s q_t τ) : w = slabExpansion τ (fun j ↦ w (τ j)) := by
  obtain ⟨v, -, rfl⟩ := mem_slabSpace_iff.mp hw
  congr 1
  ext j
  exact (slabExpansion_node hτ v j).symm

/-- Polynomial-valued scalar product `p(t) • v` with `natDegree p ≤ q_t` and `v ∈ V_s` lies in
`slabSpace V_s q_t τ`. -/
theorem poly_smul_mem_slabSpace (hτ : Function.Injective τ) {p : ℝ[X]} (hp : p.natDegree ≤ q_t)
    {v : W} (hv : v ∈ V_s) : (fun t : ℝ ↦ p.eval t • v) ∈ slabSpace V_s q_t τ := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (q_t + 1))).card := by
    rw [Finset.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  refine mem_slabSpace_iff.mpr ⟨fun j ↦ p.eval (τ j) • v, fun _ ↦ V_s.smul_mem _ hv, ?_⟩
  ext t
  conv_lhs => rw [Lagrange.eq_interpolate hτ.injOn hdeg]
  simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Finset.sum_smul, smul_smul, mul_comm, slabExpansion_apply]

/-- Monomial basis characterization of `slabSpace V_s q_t τ`. -/
theorem mem_slabSpace_iff_exists_monomial (hτ : Function.Injective τ) {w : ℝ → W} :
    w ∈ slabSpace V_s q_t τ ↔ ∃ c : Fin (q_t + 1) → W, (∀ k, c k ∈ V_s) ∧
      w = fun t : ℝ ↦ ∑ k : Fin (q_t + 1), t ^ (k : ℕ) • c k := by
  rw [mem_slabSpace_iff]
  refine ⟨fun ⟨v, hv, hw⟩ ↦ ⟨fun k ↦ ∑ j, (Lagrange.basis Finset.univ τ j).coeff (k : ℕ) • v j,
      fun k ↦ V_s.sum_mem fun j _ ↦ V_s.smul_mem _ (hv j), ?_⟩, fun ⟨c, hc, hw⟩ ↦ ?_⟩
  · subst hw
    ext t
    rw [slabExpansion_apply]
    simp_rw [Finset.smul_sum, smul_comm (t ^ (_ : ℕ))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdeg : (Lagrange.basis Finset.univ τ j).natDegree < q_t + 1 := by
      rw [Lagrange.natDegree_basis hτ.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Polynomial.eval_eq_sum_range' hdeg, ← Fin.sum_univ_eq_sum_range, Finset.sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul]
  · subst hw
    have hsum : (fun t : ℝ ↦ ∑ k : Fin (q_t + 1), t ^ (k : ℕ) • c k) =
        ∑ k : Fin (q_t + 1), fun t : ℝ ↦ t ^ (k : ℕ) • c k := by ext t; simp
    rw [hsum]
    exact (mem_slabSpace_iff.mp (Submodule.sum_mem (slabSpace V_s q_t τ) fun k _ ↦ by
      simpa only [Polynomial.eval_X_pow] using poly_smul_mem_slabSpace hτ
        (p := Polynomial.X ^ (k : ℕ))
        ((Polynomial.natDegree_X_pow_le (k : ℕ)).trans (Nat.lt_succ_iff.mp k.isLt)) (hc k)))

/-- Finite polynomial-sum characterization of `slabSpace V_s q_t τ`. -/
theorem mem_slabSpace_iff_exists_poly_sum (hτ : Function.Injective τ) {w : ℝ → W} :
    w ∈ slabSpace V_s q_t τ ↔ ∃ (m : ℕ) (p : Fin m → ℝ[X]) (v : Fin m → W),
      (∀ i, (p i).natDegree ≤ q_t ∧ v i ∈ V_s) ∧ w = fun t ↦ ∑ i : Fin m, (p i).eval t • v i := by
  refine ⟨fun hw ↦ ?_, fun ⟨m, p, v, hpv, hw⟩ ↦ ?_⟩
  · obtain ⟨v, hv, hw⟩ := mem_slabSpace_iff.mp hw
    refine ⟨q_t + 1, fun j ↦ Lagrange.basis Finset.univ τ j, v, fun j ↦ ?_, hw⟩
    rw [Lagrange.natDegree_basis hτ.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact ⟨by simp, hv j⟩
  · subst hw
    have hsum : (fun t : ℝ ↦ ∑ i : Fin m, (p i).eval t • v i) =
        ∑ i : Fin m, fun t : ℝ ↦ (p i).eval t • v i := by ext t; simp
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ poly_smul_mem_slabSpace hτ (hpv i).1 (hpv i).2

/-- Node-set independence of `slabSpace` across injective node families. -/
theorem slabSpace_eq_of_injective (V_s : Submodule ℝ W) (q_t : ℕ) {τ₁ τ₂ : Fin (q_t + 1) → ℝ}
    (hτ₁ : Function.Injective τ₁) (hτ₂ : Function.Injective τ₂) :
    slabSpace V_s q_t τ₁ = slabSpace V_s q_t τ₂ := by
  ext w
  rw [mem_slabSpace_iff_exists_monomial hτ₁, mem_slabSpace_iff_exists_monomial hτ₂]

/-- Identity principle on `[a, b]` for functions in `slabSpace V_s q_t τ`. -/
theorem eq_of_eqOn_Icc_mem_slabSpace (hτ : Function.Injective τ) {a b : ℝ} (hab : a < b)
    {w₁ w₂ : ℝ → W} (hw₁ : w₁ ∈ slabSpace V_s q_t τ) (hw₂ : w₂ ∈ slabSpace V_s q_t τ)
    (heq : Set.EqOn w₁ w₂ (Set.Icc a b)) : w₁ = w₂ := by
  have hσ : Function.Injective (fun j : Fin (q_t + 1) ↦
      uniformSlabNodes a b (q_t + 1) j.castSucc) :=
    (uniformSlabNodes_injective hab (q_t + 1)).comp (Fin.castSucc_injective (q_t + 1))
  rw [slabSpace_eq_of_injective V_s q_t hτ hσ] at hw₁ hw₂
  rw [eq_slabExpansion_eval_of_mem_slabSpace hσ hw₁, eq_slabExpansion_eval_of_mem_slabSpace hσ hw₂]
  congr 1
  ext j
  exact heq (uniformSlabNodes_mem_Icc hab.le (q_t + 1) j.castSucc)

/-- Degree monotonicity `slabSpace V_s q₁ τ₁ ≤ slabSpace V_s q₂ τ₂` for `q₁ ≤ q₂`. -/
theorem slabSpace_mono_degree (V_s : Submodule ℝ W) {q₁ q₂ : ℕ} (hq : q₁ ≤ q₂)
    {τ₁ : Fin (q₁ + 1) → ℝ} {τ₂ : Fin (q₂ + 1) → ℝ} (hτ₁ : Function.Injective τ₁)
    (hτ₂ : Function.Injective τ₂) : slabSpace V_s q₁ τ₁ ≤ slabSpace V_s q₂ τ₂ := fun _ hw ↦ by
  rw [mem_slabSpace_iff_exists_poly_sum hτ₁] at hw
  rw [mem_slabSpace_iff_exists_poly_sum hτ₂]
  obtain ⟨m, p, v, hpv, rfl⟩ := hw
  exact ⟨m, p, v, fun i ↦ ⟨(hpv i).1.trans hq, (hpv i).2⟩, rfl⟩

/-- `slabTimeDeriv` reduces the temporal polynomial degree from `q_t` to `q_t - 1`. -/
theorem slabTimeDeriv_mem_slabSpace (hq : 1 ≤ q_t) {τ' : Fin ((q_t - 1) + 1) → ℝ}
    (hτ : Function.Injective τ) (hτ' : Function.Injective τ') {v : Fin (q_t + 1) → W}
    (hv : ∀ j, v j ∈ V_s) : slabTimeDeriv τ v ∈ slabSpace V_s (q_t - 1) τ' := by
  rw [show slabTimeDeriv τ v = ∑ j : Fin (q_t + 1), fun t : ℝ ↦ (Lagrange.basis Finset.univ τ j
    ).derivative.eval t • v j from by ext t; simp [slabTimeDeriv_def]]
  refine Submodule.sum_mem _ fun j _ ↦ poly_smul_mem_slabSpace hτ' ?_ (hv j)
  have hdeg : (Lagrange.basis Finset.univ τ j).natDegree = q_t := by
    rw [Lagrange.natDegree_basis hτ.injOn (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    simp
  exact (Polynomial.natDegree_derivative_le (p := Lagrange.basis Finset.univ τ j)).trans (by omega)

/-- Existence of a degree-`(q_t - 1)` slab derivative for any `w ∈ slabSpace V_s q_t τ`. -/
theorem exists_hasDerivAt_mem_slabSpace (hq : 1 ≤ q_t) {τ' : Fin ((q_t - 1) + 1) → ℝ}
    (hτ : Function.Injective τ) (hτ' : Function.Injective τ') {w : ℝ → W}
    (hw : w ∈ slabSpace V_s q_t τ) :
    ∃ w' ∈ slabSpace V_s (q_t - 1) τ', ∀ t : ℝ, HasDerivAt w (w' t) t := by
  obtain ⟨v, hv, rfl⟩ := mem_slabSpace_iff.mp hw
  exact ⟨slabTimeDeriv τ v, slabTimeDeriv_mem_slabSpace hq hτ hτ' hv,
    fun t ↦ hasDerivAt_slabExpansion τ v t⟩

end SlabSpace

section SlabDerivNormed

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The classical derivative `deriv w` of `w ∈ slabSpace V_s q_t τ` lies in degree `q_t - 1`. -/
theorem deriv_mem_slabSpace {V_s : Submodule ℝ W} {q_t : ℕ} (hq : 1 ≤ q_t)
    {τ : Fin (q_t + 1) → ℝ} {τ' : Fin ((q_t - 1) + 1) → ℝ} (hτ : Function.Injective τ)
    (hτ' : Function.Injective τ') {w : ℝ → W} (hw : w ∈ slabSpace V_s q_t τ) :
    deriv w ∈ slabSpace V_s (q_t - 1) τ' := by
  obtain ⟨w', hw', hderiv⟩ := exists_hasDerivAt_mem_slabSpace hq hτ hτ' hw
  rwa [show deriv w = w' from funext fun t ↦ (hderiv t).deriv]

end SlabDerivNormed

/-! ### 2. Global Space-Time Trial Spaces and Continuous Galerkin `cG(q_t, q_s)` -/

section GlobalSpaceTime

variable {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

/-- Global continuous-in-time space-time finite element trial space on `[t_mesh 0, t_mesh N_t]`. -/
def spaceTimeTrialSpace (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    (t_mesh : Fin (N_t + 1) → ℝ) (τ : Fin N_t → Fin (q_t + 1) → ℝ) : Submodule ℝ (ℝ → W) where
  carrier := {U : ℝ → W | ContinuousOn U (Set.Icc (t_mesh 0) (t_mesh (Fin.last N_t))) ∧
    ∀ n : Fin N_t, ∃ w ∈ slabSpace V_s q_t (τ n),
      Set.EqOn U w (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ))}
  zero_mem' := ⟨continuousOn_const, fun _ ↦ ⟨0, Submodule.zero_mem _, fun _ _ ↦ rfl⟩⟩
  add_mem' := fun ⟨hc₁, hs₁⟩ ⟨hc₂, hs₂⟩ ↦ ⟨hc₁.add hc₂, fun n ↦
    let ⟨w₁, hw₁, he₁⟩ := hs₁ n
    let ⟨w₂, hw₂, he₂⟩ := hs₂ n
    ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, fun t ht ↦ by simp [he₁ ht, he₂ ht]⟩⟩
  smul_mem' c _ := fun ⟨hc, hs⟩ ↦ ⟨continuousOn_const.smul hc, fun n ↦
    let ⟨w, hw, he⟩ := hs n
    ⟨c • w, Submodule.smul_mem _ c hw, fun t ht ↦ by simp [he ht]⟩⟩

theorem spaceTimeTrialSpace_def (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    (t_mesh : Fin (N_t + 1) → ℝ) (τ : Fin N_t → Fin (q_t + 1) → ℝ) :
    (spaceTimeTrialSpace V_s q_t t_mesh τ : Set (ℝ → W)) = {U : ℝ → W | ContinuousOn U
      (Set.Icc (t_mesh 0) (t_mesh (Fin.last N_t))) ∧ ∀ n : Fin N_t, ∃ w ∈ slabSpace V_s q_t
      (τ n), Set.EqOn U w (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ))} := by rfl

@[simp, grind =]
theorem mem_spaceTimeTrialSpace_iff {V_s : Submodule ℝ W} {q_t N_t : ℕ}
    {t_mesh : Fin (N_t + 1) → ℝ} {τ : Fin N_t → Fin (q_t + 1) → ℝ} {U : ℝ → W} :
    U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ ↔ ContinuousOn U (Set.Icc (t_mesh 0)
      (t_mesh (Fin.last N_t))) ∧ ∀ n : Fin N_t, ∃ w ∈ slabSpace V_s q_t (τ n),
      Set.EqOn U w (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) := by rfl

variable {V_s : Submodule ℝ W} {q_t N_t : ℕ} {t_mesh : Fin (N_t + 1) → ℝ}
  {τ : Fin N_t → Fin (q_t + 1) → ℝ} {T : ℝ}

/-- Continuity of every space-time trial function on `[0, T]`. -/
theorem continuousOn_of_mem_spaceTimeTrialSpace (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T)
    {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) : ContinuousOn U (Set.Icc 0 T) := by
  have h1 := (mem_spaceTimeTrialSpace_iff.mp hU).1
  simpa only [ht.isIntervalSubdivision.apply_zero, ht.isIntervalSubdivision.apply_last] using h1

/-- Every space-time trial function belongs to `L²(0, T; W)`. -/
theorem memLp_of_mem_spaceTimeTrialSpace (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T)
    {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) :
    MemLp U 2 (volume.restrict (Set.Ioo 0 T)) :=
  memLp_Ioo_of_continuousOn (continuousOn_of_mem_spaceTimeTrialSpace ht hU)

/-- Pointwise spatial-subspace membership `U t ∈ V_s` on `[0, T]` when `0 < T`. -/
theorem eval_mem_of_mem_spaceTimeTrialSpace (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T)
    (hT : 0 < T) {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ)
    {t : ℝ} (htm : t ∈ Set.Icc 0 T) : U t ∈ V_s := by
  rw [← ht.isIntervalSubdivision.iUnion_Icc_castSucc_succ (ht.isIntervalSubdivision.pos_of_lt hT),
    Set.mem_iUnion] at htm
  obtain ⟨n, hn⟩ := htm
  obtain ⟨w, hw, heq⟩ := (mem_spaceTimeTrialSpace_iff.mp hU).2 n
  rw [heq hn]
  exact eval_mem_of_mem_slabSpace hw t

/-- Node-set independence of `spaceTimeTrialSpace` across injective slab node families. -/
theorem spaceTimeTrialSpace_eq_of_injective (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    (t_mesh : Fin (N_t + 1) → ℝ) {τ₁ τ₂ : Fin N_t → Fin (q_t + 1) → ℝ}
    (hτ₁ : ∀ n, Function.Injective (τ₁ n)) (hτ₂ : ∀ n, Function.Injective (τ₂ n)) :
    spaceTimeTrialSpace V_s q_t t_mesh τ₁ = spaceTimeTrialSpace V_s q_t t_mesh τ₂ := by
  ext U
  simp only [mem_spaceTimeTrialSpace_iff]
  exact and_congr_right fun _ ↦ forall_congr' fun n ↦ by
    simp only [slabSpace_eq_of_injective V_s q_t (hτ₁ n) (hτ₂ n)]

end GlobalSpaceTime

section CGForward

variable {E : Type*} [MeasurableSpace E] [TopologicalSpace E] (μ : Measure E) (Ω : Opens E)
  {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G]
  [InnerProductSpace ℝ G] {W : Type*} [SeminormedAddCommGroup W] [NormedSpace ℝ W]

private theorem hasDerivAtFilter_comp_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ι : W →L[ℝ] H) {f : ℝ → W} {f' : W} {L : Filter (ℝ × ℝ)} (hf : HasDerivAtFilter f f' L) :
    HasDerivAtFilter (fun t ↦ ι (f t)) (ι f') L :=
  HasFDerivAtFilter.of_isLittleOTVS (Asymptotics.isLittleOTVS_iff_isLittleO.mpr
    (((ι.isBigO_comp (fun p : ℝ × ℝ ↦ f p.1 - f p.2 - (p.1 - p.2) • f') L).trans_isLittleO
      (Asymptotics.isLittleOTVS_iff_isLittleO.mp hf.isLittleOTVS)).congr_left
      fun _ ↦ by simp [ι.map_sub, ι.map_smul]))

/-- Continuous Galerkin space-time formulation `cG(q_t, q_s)` on every temporal slab. -/
def HasCGForward (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ} (t_mesh : Fin (N_t + 1) → ℝ)
    (τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ) (U : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) : Prop :=
  ∀ (n : Fin N_t) (v : ℝ → W), v ∈ slabSpace V_s (q_t - 1) (τ_test n) →
    ∫ t in t_mesh n.castSucc..t_mesh n.succ, (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s))
      (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) (ι (v t)) + spatialInner μ Ω (L₁ (U t))
      (L₂ (v t))) = ∫ t in t_mesh n.castSucc..t_mesh n.succ, spatialInner μ Ω (f (U t) t) (ι (v t))

theorem hasCGForward_def (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    (t_mesh : Fin (N_t + 1) → ℝ) (τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ) (U : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test U f =
      (∀ (n : Fin N_t) (v : ℝ → W), v ∈ slabSpace V_s (q_t - 1) (τ_test n) →
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s))
          (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) (ι (v t)) + spatialInner μ Ω
          (L₁ (U t)) (L₂ (v t))) = ∫ t in t_mesh n.castSucc..t_mesh n.succ,
          spatialInner μ Ω (f (U t) t) (ι (v t))) := by rfl

@[simp, grind =]
theorem hasCGForward_iff (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω))
    (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)) (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    (t_mesh : Fin (N_t + 1) → ℝ) (τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ) (U : ℝ → W)
    (f : W → ℝ → Lp F 2 (μ.restrict Ω)) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test U f ↔
      ∀ (n : Fin N_t) (v : ℝ → W), v ∈ slabSpace V_s (q_t - 1) (τ_test n) →
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s))
          (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) (ι (v t)) + spatialInner μ Ω
          (L₁ (U t)) (L₂ (v t))) = ∫ t in t_mesh n.castSucc..t_mesh n.succ,
          spatialInner μ Ω (f (U t) t) (ι (v t)) := by rfl

private theorem continuousOn_derivWithin_slab_of_mem_spaceTimeTrialSpace
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) {V_s : Submodule ℝ W} {q_t N_t : ℕ}
    {t_mesh : Fin (N_t + 1) → ℝ} (ht : StrictMono t_mesh) {τ_trial : Fin N_t → Fin (q_t + 1) → ℝ}
    {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ_trial) (n : Fin N_t) :
    ContinuousOn (fun t ↦ derivWithin (fun s ↦ ι (U s))
      (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t)
      (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) := by
  obtain ⟨_, hw, heq⟩ := (mem_spaceTimeTrialSpace_iff.mp hU).2 n
  obtain ⟨c, -, rfl⟩ := mem_slabSpace_iff.mp hw
  refine (ι.continuous.comp (continuous_slabTimeDeriv (τ_trial n) c)).continuousOn.congr
    fun t htm ↦ ?_
  have hw : HasDerivWithinAt (fun s ↦ ι (slabExpansion (τ_trial n) c s))
      (ι (slabTimeDeriv (τ_trial n) c t)) (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t :=
    (hasDerivAtFilter_comp_clm ι (hasDerivAt_slabExpansion (τ_trial n) c t)).mono
      (Filter.prod_mono_left _ nhdsWithin_le_nhds)
  exact (hw.congr (fun _ hs ↦ congrArg ι (heq hs)) (congrArg ι (heq htm))).derivWithin
    (uniqueDiffOn_Icc (ht n.castSucc_lt_succ) t htm)

/-- Time-derivative and bilinear-form integrability on every slab for trial functions. -/
theorem intervalIntegrable_lhs_of_mem_spaceTimeTrialSpace
    (ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)) (L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω))
    {V_s : Submodule ℝ W} {q_t N_t : ℕ} {t_mesh : Fin (N_t + 1) → ℝ} (ht : StrictMono t_mesh)
    {τ_trial : Fin N_t → Fin (q_t + 1) → ℝ} {τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ}
    {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ_trial) (n : Fin N_t)
    {v : ℝ → W} (hv : v ∈ slabSpace V_s (q_t - 1) (τ_test n)) : IntervalIntegrable (fun t ↦
      spatialInner μ Ω (derivWithin (fun s ↦ ι (U s)) (Set.Icc (t_mesh n.castSucc)
        (t_mesh n.succ)) t) (ι (v t)) + spatialInner μ Ω (L₁ (U t)) (L₂ (v t)))
      volume (t_mesh n.castSucc) (t_mesh n.succ) := by
  simp only [spatialInner_def]
  exact (((continuousOn_derivWithin_slab_of_mem_spaceTimeTrialSpace μ Ω ι ht hU n).inner
    (ι.continuous.comp_continuousOn (continuous_of_mem_slabSpace hv).continuousOn)).add
    ((L₁.continuous.comp_continuousOn ((mem_spaceTimeTrialSpace_iff.mp hU).1.mono
      (Set.Icc_subset_Icc (ht.monotone (Fin.zero_le n.castSucc))
      (ht.monotone (Fin.le_last n.succ))))).inner
    (L₂.continuous.comp_continuousOn (continuous_of_mem_slabSpace hv).continuousOn)))
    |>.intervalIntegrable_of_Icc (ht n.castSucc_lt_succ).le

private theorem intervalIntegrable_spatialInner_scalar_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {g : ℝ → H} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) {p : ℝ → ℝ} (hp : Continuous p) (y : H) :
    IntervalIntegrable (fun t ↦ p t * ⟪g t, y⟫_ℝ) volume a b :=
  IntervalIntegrable.continuousOn_mul ⟨by simpa only [IntegrableOn, innerSL_apply_apply,
      real_inner_comm] using (innerSL ℝ y).integrable_comp hg.1, by simpa only [IntegrableOn,
      innerSL_apply_apply, real_inner_comm] using (innerSL ℝ y).integrable_comp hg.2⟩
    hp.continuousOn

private theorem hasCGForward_slab_sum_eq {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)} {a b : ℝ} {U : ℝ → W}
    {f : W → ℝ → Lp F 2 (μ.restrict Ω)}
    (hUt : IntervalIntegrable (fun t ↦ derivWithin (fun s ↦ ι (U s)) (Set.Icc a b) t) volume a b)
    (hLU : IntervalIntegrable (fun t ↦ L₁ (U t)) volume a b)
    (hf : IntervalIntegrable (fun t ↦ f (U t) t) volume a b) {m : ℕ} (p : Fin m → ℝ → ℝ)
    (hp : ∀ k, Continuous (p k)) (c : Fin m → W)
    (hstep : ∀ k, ∫ t in a..b, p k t * (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s))
          (Set.Icc a b) t) (ι (c k)) + spatialInner μ Ω (L₁ (U t)) (L₂ (c k))) =
      ∫ t in a..b, p k t * spatialInner μ Ω (f (U t) t) (ι (c k))) :
    ∫ t in a..b, (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s)) (Set.Icc a b) t)
          (ι (∑ k : Fin m, p k t • c k)) + spatialInner μ Ω (L₁ (U t))
          (L₂ (∑ k : Fin m, p k t • c k))) =
    ∫ t in a..b, spatialInner μ Ω (f (U t) t) (ι (∑ k : Fin m, p k t • c k)) := by
  rw [show (fun t ↦ spatialInner μ Ω (derivWithin (fun s ↦ ι (U s)) (Set.Icc a b) t)
        (ι (∑ k, p k t • c k)) + spatialInner μ Ω (L₁ (U t)) (L₂ (∑ k, p k t • c k))) =
      fun t ↦ ∑ k, p k t * (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s)) (Set.Icc a b) t)
        (ι (c k)) + spatialInner μ Ω (L₁ (U t)) (L₂ (c k))) from by ext t; simp only [map_sum,
        map_smul, spatialInner_def, inner_sum, real_inner_smul_right, ← Finset.sum_add_distrib,
        mul_add],
    show (fun t ↦ spatialInner μ Ω (f (U t) t) (ι (∑ k, p k t • c k))) = fun t ↦ ∑ k, p k t *
      spatialInner μ Ω (f (U t) t) (ι (c k)) from by ext t; simp only [map_sum, map_smul,
        spatialInner_def, inner_sum, real_inner_smul_right],
    intervalIntegral.integral_finsetSum fun k _ ↦ by
      simpa only [spatialInner_def, mul_add] using
        (intervalIntegrable_spatialInner_scalar_mul hUt (hp k) (ι (c k))).add
          (intervalIntegrable_spatialInner_scalar_mul hLU (hp k) (L₂ (c k))),
    intervalIntegral.integral_finsetSum fun k _ ↦ by
      simpa only [spatialInner_def] using
        intervalIntegrable_spatialInner_scalar_mul hf (hp k) (ι (c k))]
  exact Finset.sum_congr rfl fun k _ ↦ hstep k

section CGChar

variable {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)} {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)}
  {V_s : Submodule ℝ W} {q_t N_t : ℕ} {t_mesh : Fin (N_t + 1) → ℝ}
  {τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ} {U : ℝ → W} {f : W → ℝ → Lp F 2 (μ.restrict Ω)}

private theorem hasCGForward_iff_basis_gen (p : Fin N_t → Fin ((q_t - 1) + 1) → ℝ → ℝ)
    (hp : ∀ n k, Continuous (p n k)) (hmem : ∀ n k φ, φ ∈ V_s → (fun t ↦ p n k t • φ) ∈
      slabSpace V_s (q_t - 1) (τ_test n)) (hdecomp : ∀ n v, v ∈ slabSpace V_s (q_t - 1)
      (τ_test n) → ∃ c : Fin ((q_t - 1) + 1) → W, (∀ k, c k ∈ V_s) ∧ v = fun t ↦ ∑ k, p n k t •
      c k) (hUt : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ derivWithin (fun s ↦ ι (U s))
      (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) volume (t_mesh n.castSucc) (t_mesh n.succ))
    (hLU : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ L₁ (U t)) volume
      (t_mesh n.castSucc) (t_mesh n.succ))
    (hf : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ f (U t) t) volume
      (t_mesh n.castSucc) (t_mesh n.succ)) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test U f ↔
      ∀ (n : Fin N_t) (k : Fin ((q_t - 1) + 1)) (φ : W), φ ∈ V_s →
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, p n k t * (spatialInner μ Ω
          (derivWithin (fun s ↦ ι (U s)) (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) (ι φ) +
          spatialInner μ Ω (L₁ (U t)) (L₂ φ)) =
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, p n k t * spatialInner μ Ω (f (U t) t) (ι φ) := by
  rw [hasCGForward_iff]
  exact ⟨fun h n k φ hφ ↦ by
    simpa only [map_smul, spatialInner_smul_right, mul_add] using h n _ (hmem n k φ hφ),
   fun h n v hv ↦ let ⟨c, hc, hve⟩ := hdecomp n v hv; hve ▸ hasCGForward_slab_sum_eq μ Ω (hUt n)
    (hLU n) (hf n) (p n) (hp n) c (fun k ↦ h n k (c k) (hc k))⟩

/-- Characterization of `HasCGForward` via Lagrange temporal basis functions and `φ ∈ V_s`. -/
theorem hasCGForward_iff_lagrange_basis (hUt : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦
      derivWithin (fun s ↦ ι (U s)) (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) volume
      (t_mesh n.castSucc) (t_mesh n.succ))
    (hLU : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ L₁ (U t)) volume
      (t_mesh n.castSucc) (t_mesh n.succ))
    (hf : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ f (U t) t) volume
      (t_mesh n.castSucc) (t_mesh n.succ)) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test U f ↔
      ∀ (n : Fin N_t) (j : Fin ((q_t - 1) + 1)) (φ : W), φ ∈ V_s →
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, (Lagrange.basis Finset.univ (τ_test n) j).eval t *
          (spatialInner μ Ω (derivWithin (fun s ↦ ι (U s)) (Set.Icc (t_mesh n.castSucc)
            (t_mesh n.succ)) t) (ι φ) + spatialInner μ Ω (L₁ (U t)) (L₂ φ)) =
        ∫ t in t_mesh n.castSucc..t_mesh n.succ,
          (Lagrange.basis Finset.univ (τ_test n) j).eval t * spatialInner μ Ω (f (U t) t) (ι φ) :=
  hasCGForward_iff_basis_gen μ Ω (fun n j t ↦ (Lagrange.basis Finset.univ (τ_test n) j).eval t)
    (fun n j ↦ (Lagrange.basis Finset.univ (τ_test n) j).continuous) (fun n j φ hφ ↦
      mem_slabSpace_iff.mpr ⟨fun k ↦ if k = j then φ else 0,
        fun k ↦ by dsimp only; split_ifs <;> simp [hφ], by
        ext t; rw [slabExpansion_apply, Finset.sum_eq_single j] <;> simp +contextual⟩)
    (fun _ _ hv ↦ mem_slabSpace_iff.mp hv) hUt hLU hf

/-- Characterization of `HasCGForward` via temporal monomials `t ^ k` and `φ ∈ V_s`. -/
theorem hasCGForward_iff_monomial (hτ : ∀ n, Function.Injective (τ_test n))
    (hUt : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ derivWithin (fun s ↦ ι (U s)) (Set.Icc
      (t_mesh n.castSucc) (t_mesh n.succ)) t) volume (t_mesh n.castSucc) (t_mesh n.succ))
    (hLU : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ L₁ (U t)) volume
      (t_mesh n.castSucc) (t_mesh n.succ))
    (hf : ∀ n : Fin N_t, IntervalIntegrable (fun t ↦ f (U t) t) volume
      (t_mesh n.castSucc) (t_mesh n.succ)) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test U f ↔
      ∀ (n : Fin N_t) (k : Fin ((q_t - 1) + 1)) (φ : W), φ ∈ V_s →
        ∫ t in t_mesh n.castSucc..t_mesh n.succ, t ^ (k : ℕ) * (spatialInner μ Ω
          (derivWithin (fun s ↦ ι (U s)) (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t) (ι φ) +
          spatialInner μ Ω (L₁ (U t)) (L₂ φ)) =
        ∫ t in t_mesh n.castSucc..t_mesh n.succ,
          t ^ (k : ℕ) * spatialInner μ Ω (f (U t) t) (ι φ) :=
  hasCGForward_iff_basis_gen μ Ω (fun _ k t ↦ t ^ (k : ℕ)) (fun _ _ ↦ continuous_pow _)
    (fun n k φ hφ ↦ by
      simpa only [Polynomial.eval_X_pow] using poly_smul_mem_slabSpace (hτ n)
        (p := Polynomial.X ^ (k : ℕ))
        ((Polynomial.natDegree_X_pow_le (k : ℕ)).trans (Nat.lt_succ_iff.mp k.isLt)) hφ)
    (fun n _ hv ↦ (mem_slabSpace_iff_exists_monomial (hτ n)).mp hv) hUt hLU hf

end CGChar

/-- **Consistency of `cG(q_t, q_s)`**: any weak solution satisfies `HasCGForward`. -/
theorem hasCGForward_of_hasWeakTimeEvoForm {ι : W →L[ℝ] Lp F 2 (μ.restrict Ω)}
    {L₁ L₂ : W →L[ℝ] Lp G 2 (μ.restrict Ω)} (V_s : Submodule ℝ W) (q_t : ℕ) {N_t : ℕ}
    {t_mesh : Fin (N_t + 1) → ℝ} {T : ℝ} (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T)
    (τ_test : Fin N_t → Fin ((q_t - 1) + 1) → ℝ) {u u_t : ℝ → W}
    {f : W → ℝ → Lp F 2 (μ.restrict Ω)} (hw : HasWeakTimeEvoForm μ Ω ι L₁ L₂ T u u_t f) :
    HasCGForward μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test u f :=
  (hasCGForward_iff μ Ω ι L₁ L₂ V_s q_t t_mesh τ_test u f).mpr fun n v _ ↦ by
    have hlt := ht.apply_castSucc_lt_succ n
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hlt.le]
    filter_upwards [show ({t_mesh n.succ} : Set ℝ)ᶜ ∈ ae volume from by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton _] with t hne htIoc
    have htIoo : t ∈ Set.Ioo (t_mesh n.castSucc) (t_mesh n.succ) :=
      ⟨htIoc.1, lt_of_le_of_ne htIoc.2 hne⟩
    have hT : t_mesh n.succ ≤ T := ht.isIntervalSubdivision.apply_last ▸
      (ht.isIntervalSubdivision.mem_Icc n.succ).2
    have htIocT : t ∈ Set.Ioc 0 T := ⟨lt_of_le_of_lt (ht.isIntervalSubdivision.apply_zero ▸
      (ht.isIntervalSubdivision.mem_Icc n.castSucc).1) htIoo.1, htIoo.2.le.trans hT⟩
    have hdw : HasDerivWithinAt (fun s ↦ ι (u s)) (ι (u_t t))
        (Set.Icc (t_mesh n.castSucc) (t_mesh n.succ)) t := (hasDerivAtFilter_comp_clm ι
      ((hasFDerivWithinAt_of_mem_nhds (Filter.mem_of_superset (isOpen_Ioo.mem_nhds
        ⟨htIocT.1, lt_of_lt_of_le htIoo.2 hT⟩) Ioo_subset_Ioc_self)).mp
        (hw.hasDerivWithinAt htIocT))).mono
      (Filter.prod_mono_left _ nhdsWithin_le_nhds)
    rw [hdw.derivWithin (uniqueDiffOn_Icc hlt t (Ioo_subset_Icc_self htIoo))]
    exact hw.inner_eq htIocT (v t)

end CGForward

/-! ### 3. Right-Derivatives on `spaceTimeTrialSpace` -/

section SpaceTimeRightDeriv

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {V_s : Submodule ℝ W} {q_t N_t : ℕ}
  {t_mesh : Fin (N_t + 1) → ℝ} {τ : Fin N_t → Fin (q_t + 1) → ℝ} {T : ℝ}

private lemma hasDerivWithinAt_Ioi_slab_of_mem_spaceTimeTrialSpace
    {U : ℝ → W} (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) (n : Fin N_t) :
    ∃ c : Fin (q_t + 1) → W, ∀ t ∈ Set.Ico (t_mesh n.castSucc) (t_mesh n.succ),
      HasDerivWithinAt U (slabTimeDeriv (τ n) c t) (Set.Ioi t) t ∧
        derivWithin U (Set.Ioi t) t = slabTimeDeriv (τ n) c t := by
  obtain ⟨_, hw, heq⟩ := (mem_spaceTimeTrialSpace_iff.mp hU).2 n
  obtain ⟨c, -, rfl⟩ := mem_slabSpace_iff.mp hw
  refine ⟨c, fun t htm ↦ ?_⟩
  have hdw := (hasDerivAt_slabExpansion (τ n) c t).hasDerivWithinAt.congr_of_eventuallyEq
    (Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ioi t) (isOpen_Iio.mem_nhds htm.2))
      fun _ ⟨hts, hs⟩ ↦ heq ⟨htm.1.trans (Set.mem_Ioi.mp hts).le, (Set.mem_Iio.mp hs).le⟩)
    (heq (Set.Ico_subset_Icc_self htm))
  exact ⟨hdw, hdw.derivWithin (uniqueDiffWithinAt_Ioi t)⟩

/-- Every space-time trial function is right-differentiable at every `t ∈ [0, T)`. -/
theorem hasDerivWithinAt_Ioi_of_mem_spaceTimeTrialSpace
    (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T) {U : ℝ → W}
    (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) {t : ℝ} (htm : t ∈ Set.Ico 0 T) :
    HasDerivWithinAt U (derivWithin U (Set.Ioi t) t) (Set.Ioi t) t := by
  rw [← ht.isIntervalSubdivision.iUnion_Ico_castSucc_succ, Set.mem_iUnion] at htm
  obtain ⟨n, hn⟩ := htm
  obtain ⟨c, hc⟩ := hasDerivWithinAt_Ioi_slab_of_mem_spaceTimeTrialSpace hU n
  rw [(hc t hn).2]
  exact (hc t hn).1

/-- For `L : W →L[ℝ] H`, `t ↦ L (derivWithin U (Set.Ioi t) t)` is interval integrable on
`0..tHat` for any `tHat ∈ [0, T]`. -/
theorem intervalIntegrable_comp_derivWithin_Ioi_of_mem_spaceTimeTrialSpace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T) {U : ℝ → W}
    (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) (L : W →L[ℝ] H) {tHat : ℝ}
    (htHat : tHat ∈ Set.Icc 0 T) :
    IntervalIntegrable (fun t ↦ L (derivWithin U (Set.Ioi t) t)) volume 0 tHat := by
  refine (intervalIntegrable_iff_integrableOn_Ioo_of_le htHat.1).mpr
    (IntegrableOn.mono_set (t := Set.Ico 0 T) ?_ fun t htm ↦ ⟨htm.1.le, htm.2.trans_le htHat.2⟩)
  rw [← ht.isIntervalSubdivision.iUnion_Ico_castSucc_succ]
  refine integrableOn_finite_iUnion.mpr fun n ↦ ?_
  obtain ⟨c, hc⟩ := hasDerivWithinAt_Ioi_slab_of_mem_spaceTimeTrialSpace hU n
  exact (((L.continuous.comp (continuous_slabTimeDeriv (τ n) c)).continuousOn.integrableOn_Icc)
    |>.mono_set Set.Ico_subset_Icc_self).congr_fun
    (fun t htI ↦ congrArg L (hc t htI).2.symm) measurableSet_Ico

/-- For `L : W →L[ℝ] H`, `t ↦ L (U t)` is interval integrable on `0..tHat` for `tHat ∈ [0, T]`. -/
theorem intervalIntegrable_comp_of_mem_spaceTimeTrialSpace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (ht : Order.IsStrictIntervalSubdivision t_mesh 0 T) {U : ℝ → W}
    (hU : U ∈ spaceTimeTrialSpace V_s q_t t_mesh τ) (L : W →L[ℝ] H) {tHat : ℝ}
    (htHat : tHat ∈ Set.Icc 0 T) : IntervalIntegrable (fun t ↦ L (U t)) volume 0 tHat :=
  (L.continuous.comp_continuousOn ((continuousOn_of_mem_spaceTimeTrialSpace ht hU).mono
    (Set.Icc_subset_Icc_right htHat.2))).intervalIntegrable_of_Icc htHat.1

end SpaceTimeRightDeriv

/-! ### 4. Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma lagrange_basis_zero_eq_C :
    ∃ C : ℝ, Lagrange.basis Finset.univ (uniformSlabNodes 0 1 0) 0 = Polynomial.C C :=
  ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by rw [Lagrange.natDegree_basis
    (uniformSlabNodes_injective zero_lt_one 0).injOn (Finset.mem_univ 0),
    Finset.card_univ, Fintype.card_fin])⟩

/-- Non-vacuity and strict degree-monotonicity witness for `slabSpace` on `W₀^{1,2}(0, 1)`. -/
theorem exists_slabSpace_strict_mono_witness :
    ∃ V_s : Submodule ℝ (TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2),
      slabSpace V_s 0 (uniformSlabNodes 0 1 0) < slabSpace V_s 1 (uniformSlabNodes 0 1 1) := by
  obtain ⟨w₀, hw₀⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) ⟨1 / 2, by norm_num⟩
  let V_s := Submodule.span ℝ {w₀}
  refine ⟨V_s, lt_of_le_of_ne (slabSpace_mono_degree V_s zero_le_one
    (uniformSlabNodes_injective zero_lt_one 0) (uniformSlabNodes_injective zero_lt_one 1))
    fun heq ↦ ?_⟩
  have hw : (fun t : ℝ ↦ t • w₀) ∈ slabSpace V_s 1 (uniformSlabNodes 0 1 1) := by
    simpa only [Polynomial.eval_X] using poly_smul_mem_slabSpace
      (uniformSlabNodes_injective zero_lt_one 1) (p := Polynomial.X) (by simp)
      (Submodule.subset_span (Set.mem_singleton _))
  rw [← heq, mem_slabSpace_iff] at hw
  obtain ⟨v, -, hv⟩ := hw
  obtain ⟨C, hC⟩ := lagrange_basis_zero_eq_C
  have hpt : ∀ t : ℝ, t • w₀ = C • v 0 := fun t ↦ by
    simpa only [slabExpansion_apply, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, hC,
      Polynomial.eval_C] using congr_fun hv t
  have h0 := hpt 0
  have h1 := hpt 1
  rw [zero_smul] at h0
  rw [one_smul] at h1
  exact hw₀ (by rw [h1.trans h0.symm, ZeroMemClass.coe_zero, ← TauCeti.W1p.valueL_apply, map_zero])

private lemma cG_consistency_and_nonSolution_of_ne_zero {Ω : Opens ℝ} {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : W →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) (w₀ : W) (hιw₀ : ι w₀ ≠ 0) :
    ∃ (ι' L₁ L₂ : W →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set ℝ))) (V_s : Submodule ℝ W)
      (t_mesh : Fin 2 → ℝ) (τ_test : Fin 1 → Fin 1 → ℝ) (u : ℝ → W)
      (f : W → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ))),
      Order.IsStrictIntervalSubdivision t_mesh 0 1 ∧
      HasCGForward volume Ω ι' L₁ L₂ V_s 1 t_mesh τ_test u f ∧
      ¬ HasCGForward volume Ω ι' L₁ L₂ V_s 1 t_mesh τ_test 0 f := by
  let V_s := Submodule.span ℝ {w₀}
  let t_mesh : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 1
  let τ_test : Fin 1 → Fin 1 → ℝ := fun _ ↦ uniformSlabNodes 0 1 0
  let f : W → ℝ → Lp ℝ 2 (volume.restrict (Ω : Set ℝ)) := fun _ t ↦ (1 + t) • ι w₀
  have ht : Order.IsStrictIntervalSubdivision t_mesh 0 1 :=
    Order.isStrictIntervalSubdivision_two_iff.mpr zero_lt_one
  have hweak : HasWeakTimeEvoForm volume Ω ι ι ι 1 (fun t ↦ t • w₀) (fun _ ↦ w₀) f :=
    (hasWeakTimeEvoForm_iff volume Ω ι ι ι 1 _ _ _).mpr
      ⟨memLp_Ioo_of_continuousOn (continuous_id.smul continuous_const).continuousOn,
      fun t _ ↦ (((hasDerivAt_id t).smul_const w₀).congr_deriv (one_smul ℝ w₀)).hasDerivWithinAt,
      fun t _ v ↦ by
        dsimp only [f]
        rw [map_smul, ← spatialInner_add_left, add_smul, one_smul]⟩
  refine ⟨ι, ι, ι, V_s, t_mesh, τ_test, fun t ↦ t • w₀, f, ht,
    hasCGForward_of_hasWeakTimeEvoForm volume Ω V_s 1 ht τ_test hweak, fun hzero ↦ ?_⟩
  have hv : (fun _ : ℝ ↦ w₀) ∈ slabSpace V_s 0 (τ_test 0) := by
    simpa only [Polynomial.eval_one, one_smul] using poly_smul_mem_slabSpace
      (uniformSlabNodes_injective zero_lt_one 0) (p := 1) (by simp)
      (Submodule.subset_span (Set.mem_singleton _))
  have heq := (hasCGForward_iff volume Ω ι ι ι V_s 1 t_mesh τ_test 0 f).mp hzero 0 (fun _ ↦ w₀) hv
  have ht0 : t_mesh (Fin.castSucc (0 : Fin 1)) = 0 := rfl
  have ht1 : t_mesh (Fin.succ (0 : Fin 1)) = 1 := by simp [t_mesh]
  have h0fn : (fun s : ℝ ↦ ι ((0 : ℝ → W) s)) = Function.const ℝ 0 := funext fun _ ↦ map_zero ι
  rw [ht0, ht1, h0fn, derivWithin_const] at heq
  simp only [Pi.zero_apply, map_zero, spatialInner_zero_left, add_zero,
    intervalIntegral.integral_zero] at heq
  have ha_pos : 0 < spatialInner volume Ω (ι w₀) (ι w₀) := by
    have hne : spatialInner volume Ω (ι w₀) (ι w₀) ≠ 0 :=
      (spatialInner_self_eq_zero volume Ω).not.mpr hιw₀
    rw [spatialInner_def] at hne ⊢
    exact lt_of_le_of_ne real_inner_self_nonneg (Ne.symm hne)
  have hrhs_pos : 0 < ∫ t in (0 : ℝ)..1, spatialInner volume Ω (f 0 t) (ι w₀) := by
    rw [show (fun t : ℝ ↦ spatialInner volume Ω (f 0 t) (ι w₀)) =
        fun t : ℝ ↦ (1 + t) * spatialInner volume Ω (ι w₀) (ι w₀) from
        funext fun t ↦ by dsimp only [f]; exact spatialInner_smul_left _ _ _ _ _]
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (((continuous_const.add continuous_id).mul continuous_const).continuousOn
        |>.intervalIntegrable_of_Icc zero_le_one)
      (fun t htI ↦ mul_pos (by linarith [htI.1]) ha_pos) zero_lt_one
  exact absurd heq hrhs_pos.ne

/-- Consistency and non-solution witness for `cG(1, q_s)` on `W₀^{1,2}(0, 1)`. -/
theorem exists_cG_consistency_and_nonSolution_witness :
    ∃ (ι L₁ L₂ : TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 →L[ℝ]
        Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)))
      (V_s : Submodule ℝ (TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2))
      (t_mesh : Fin 2 → ℝ) (τ_test : Fin 1 → Fin 1 → ℝ)
      (u : ℝ → TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
      (f : TauCeti.W1p0 volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2 → ℝ →
        Lp ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))),
      Order.IsStrictIntervalSubdivision t_mesh 0 1 ∧
      HasCGForward volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ι L₁ L₂ V_s 1 t_mesh τ_test u f ∧
      ¬ HasCGForward volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ ι L₁ L₂ V_s 1 t_mesh τ_test 0 f := by
  obtain ⟨w₀, hw₀⟩ := TauCeti.W1p0.exists_value_ne_zero (mu := volume)
    (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2) ⟨1 / 2, by norm_num⟩
  exact cG_consistency_and_nonSolution_of_ne_zero
    (TauCeti.W1p0.valueL (mu := volume) (Omega := ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩) (p := 2)) w₀
    (by rw [ne_eq, TauCeti.W1p0.valueL_apply]; exact hw₀)

end Witnesses

end Papers.arxiv_2111_09834

end
