/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Steinke, "Inequalities for
   $\mathrm{BV}^{\mathbb{A}} $-Functions", arXiv:2112.06019 (v1),
   https://arxiv.org/abs/2112.06019. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Analysis.OperatorBV.Nullspace
public import PaperLib.Analysis.OperatorBV.Projection
public import Papers.arxiv_2112_06019.ScalingMeasure

import Papers.arxiv_2112_06019.Defs
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Nullspace Polynomial Rescaling and Variational Projection (`arXiv:2112.06019v1`)

This module supplies the polynomial-nullspace and orthogonal-projection lemmas used in
`BallScaling.lean` for the Section 3.3 scaling remark following Theorem 8 (lines 822--824) of
Pascal Steinke's *Inequalities for $\mathrm{BV}^{\mathbb{A}}$-Functions* (`arXiv:2112.06019v1`):

1. Affine rescaling equivalence `rescaleNullPoly x₀ hr : aNullPolySpace A ≃ₗ[ℝ] aNullPolySpace A`
   sending $P$ to $y \mapsto P(x_0 + r y)$.
2. Recovery of $L^2(\nu)$-orthonormality of `nullspaceOrthoPoly` from the public API of
   `PaperLib.Analysis.OperatorBV.Projection`, yielding the $L^1$-integral variational
   characterization `nullspaceProjectionL_eq_iff` of `nullspaceProjectionL`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti OperatorBV
open scoped Distributions ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2112_06019

section NullspaceAndProjectionScaling

private lemma smul_coord_mem_polyMapSubmodule {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i : Fin (Module.finrank ℝ E)) {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) :
    (fun x ↦ ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ • P x) ∈ polyMapSubmodule E V (l + 1) := by
  rw [polyMapSubmodule_def] at hP ⊢
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, v, hα, rfl⟩
    let α' : Fin (Module.finrank ℝ E) → ℕ := α + Pi.single i 1
    have hα' : ∑ j, α' j ≤ l + 1 := by
      have hs : ∑ j, α' j =
          (∑ j, α j) + ∑ j, (Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j :=
        Finset.sum_add_distrib
      have h1 : ∑ j, (Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j = 1 := by
        simp [Pi.single_apply]
      rw [hs, h1]; omega
    refine Submodule.subset_span ⟨α', v, hα', funext fun x ↦ ?_⟩
    have hprod : ∏ j, ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α' j =
        ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ * ∏ j, ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α j := by
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α' j) (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α j) (Finset.mem_univ i)]
      have heq : ∏ j ∈ Finset.univ.erase i, ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α' j =
          ∏ j ∈ Finset.univ.erase i, ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ ^ α j :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j ≠ i := Finset.ne_of_mem_erase hj
          simp [α', hji]
      rw [heq, show α' i = α i + 1 by simp [α'], pow_succ']
      ring
    rw [hprod, mul_smul]
  | zero =>
    rw [show (fun x ↦ ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ • (0 : E → V) x) = 0 from
      funext fun x ↦ by simp]
    exact Submodule.zero_mem _
  | add f g _ _ ihf ihg =>
    convert Submodule.add_mem _ ihf ihg using 1
    ext x
    simp [smul_add]
  | smul c f _ ih =>
    convert Submodule.smul_mem _ c ih using 1
    ext x
    exact smul_comm _ c _

private lemma affineMonomial_mem_polyMapSubmodule {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (c : Fin (Module.finrank ℝ E) → ℝ) (r : ℝ) :
    ∀ (l : ℕ) (α : Fin (Module.finrank ℝ E) → ℕ) (v : V),
      (∑ i, α i ≤ l) →
      (fun x ↦ (∏ i, (c i + r * ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ) ^ α i) • v) ∈
        polyMapSubmodule E V l
  | 0, α, v, hα => by
    have hα0 : α = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero
      (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)) hα)
    subst hα0
    simpa using const_mem_polyMapSubmodule v 0
  | l + 1, α, v, hα => by
    by_cases hle : ∑ i, α i ≤ l
    · exact polyMapSubmodule_mono (Nat.le_succ l)
        (affineMonomial_mem_polyMapSubmodule c r l α v hle)
    · have heq : ∑ i, α i = l + 1 := by omega
      obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
        by_contra! h0
        rw [Finset.sum_eq_zero fun j _ ↦ h0 j] at heq
        omega
      let α' : Fin (Module.finrank ℝ E) → ℕ := Function.update α i (α i - 1)
      have hα_eq : α = α' + Pi.single i 1 := funext fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
        · simp [α', hj]
      have hα'_le : ∑ j, α' j ≤ l := by
        have hs : ∑ j, α j = (∑ j, α' j) +
            ∑ j, (Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j := by
          conv_lhs => rw [hα_eq]
          exact Finset.sum_add_distrib
        have h1 : ∑ j, (Pi.single i 1 : Fin (Module.finrank ℝ E) → ℕ) j = 1 := by
          simp [Pi.single_apply]
        omega
      have hIH := affineMonomial_mem_polyMapSubmodule c r l α' v hα'_le
      let Q : E → V := fun x ↦ (∏ j, (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α' j) • v
      have hprod (x : E) :
          (∏ j, (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α j) • v =
            c i • Q x + r • (⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ • Q x) := by
        have hp : ∏ j, (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α j =
            (c i + r * ⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ) *
              ∏ j, (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α' j := by
          rw [← Finset.mul_prod_erase Finset.univ
            (fun j ↦ (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α j) (Finset.mem_univ i),
            ← Finset.mul_prod_erase Finset.univ
            (fun j ↦ (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α' j) (Finset.mem_univ i)]
          have heq_erase :
              ∏ j ∈ Finset.univ.erase i,
                (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α j =
              ∏ j ∈ Finset.univ.erase i,
                (c j + r * ⟪stdOrthonormalBasis ℝ E j, x⟫_ℝ) ^ α' j :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hji : j ≠ i := Finset.ne_of_mem_erase hj
              simp [α', hji]
          rw [heq_erase,
            show α i = α' i + 1 by simp [α', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)],
            pow_succ']
          ring
        rw [hp, mul_smul, add_smul, mul_smul]
      have hmem1 : (fun x ↦ c i • Q x) ∈ polyMapSubmodule E V (l + 1) :=
        Submodule.smul_mem _ (c i) (polyMapSubmodule_mono (Nat.le_succ l) hIH)
      have hmem2 : (fun x ↦ r • (⟪stdOrthonormalBasis ℝ E i, x⟫_ℝ • Q x)) ∈
          polyMapSubmodule E V (l + 1) :=
        Submodule.smul_mem _ r (smul_coord_mem_polyMapSubmodule i hIH)
      convert Submodule.add_mem _ hmem1 hmem2 using 1
      ext x
      exact hprod x

theorem comp_scaleShift_mem_polyMapSubmodule {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x₀ : E) {r : ℝ} (hr : 0 < r) {l : ℕ} {P : E → V}
    (hP : P ∈ polyMapSubmodule E V l) :
    (fun y ↦ P (scaleShift x₀ hr y)) ∈ polyMapSubmodule E V l := by
  rw [polyMapSubmodule_def] at hP
  induction hP using Submodule.span_induction with
  | mem g hg =>
    rcases hg with ⟨α, v, hα, rfl⟩
    let c : Fin (Module.finrank ℝ E) → ℝ := fun i ↦ ⟪stdOrthonormalBasis ℝ E i, x₀⟫_ℝ
    have heq : (fun y ↦ (∏ i, ⟪stdOrthonormalBasis ℝ E i, scaleShift x₀ hr y⟫_ℝ ^ α i) • v) =
        fun y ↦ (∏ i, (c i + r * ⟪stdOrthonormalBasis ℝ E i, y⟫_ℝ) ^ α i) • v := by
      ext y
      congr 1
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [scaleShift_apply, inner_add_right, real_inner_smul_right]
    rw [heq]
    exact affineMonomial_mem_polyMapSubmodule c r l α v hα
  | zero => exact Submodule.zero_mem _
  | add f g _ _ ihf ihg => exact Submodule.add_mem _ ihf ihg
  | smul a f _ ih => exact Submodule.smul_mem _ a ih

/-- Affine rescaling equivalence `y ↦ P (x₀ + r • y)` on `aNullPolySpace A`. -/
def rescaleNullPoly {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (x₀ : E) {r : ℝ} (hr : 0 < r) :
    aNullPolySpace A ≃ₗ[ℝ] aNullPolySpace A where
  toFun P :=
    ⟨fun y ↦ (P : E → V) (scaleShift x₀ hr y), by
      refine (mem_aNullPolySpace_iff A _).mpr ⟨?_, fun y ↦ ?_⟩
      · obtain ⟨l, hl⟩ := ((mem_aNullPolySpace_iff A _).mp P.2).1
        exact ⟨l, comp_scaleShift_mem_polyMapSubmodule x₀ hr hl⟩
      · have hcd : ContDiff ℝ 1 (P : E → V) :=
          (contDiff_of_mem_aNullPolySpace P.2).of_le (by simp)
        rw [firstOrderApply_comp_scaleShift A x₀ hr hcd y,
          ((mem_aNullPolySpace_iff A _).mp P.2).2 (scaleShift x₀ hr y), smul_zero]⟩
  invFun Q :=
    ⟨fun x ↦ (Q : E → V) ((scaleShift x₀ hr).symm x), by
      have hsymm_eq (x : E) :
          (scaleShift x₀ hr).symm x = scaleShift (-r⁻¹ • x₀) (inv_pos.mpr hr) x := by
        simp [scaleShift_apply, scaleShift_symm_apply, sub_eq_add_neg, add_comm]
      refine (mem_aNullPolySpace_iff A _).mpr ⟨?_, fun x ↦ ?_⟩
      · obtain ⟨l, hl⟩ := ((mem_aNullPolySpace_iff A _).mp Q.2).1
        simp_rw [hsymm_eq]
        exact ⟨l, comp_scaleShift_mem_polyMapSubmodule (-r⁻¹ • x₀) (inv_pos.mpr hr) hl⟩
      · have hcd : ContDiff ℝ 1 (Q : E → V) :=
          (contDiff_of_mem_aNullPolySpace Q.2).of_le (by simp)
        have heq := firstOrderApply_comp_scaleShift_symm A x₀ hr hcd ((scaleShift x₀ hr).symm x)
        change firstOrderApply A (fun z ↦ (Q : E → V) ((scaleShift x₀ hr).symm z))
          ((scaleShift x₀ hr) ((scaleShift x₀ hr).symm x)) =
          r⁻¹ • firstOrderApply A (Q : E → V) ((scaleShift x₀ hr).symm x) at heq
        rw [(scaleShift x₀ hr).apply_symm_apply] at heq
        rw [heq, ((mem_aNullPolySpace_iff A _).mp Q.2).2 _, smul_zero]⟩
  left_inv P := by ext y; simp [(scaleShift x₀ hr).apply_symm_apply]
  right_inv Q := by ext x; simp [(scaleShift x₀ hr).symm_apply_apply]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rescaleNullPoly_apply {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {A : E →L[ℝ] (V →L[ℝ] W)} (x₀ : E) {r : ℝ} (hr : 0 < r)
    (P : aNullPolySpace A) (y : E) :
    (rescaleNullPoly x₀ hr P : E → V) y = (P : E → V) (scaleShift x₀ hr y) := by
  dsimp only [rescaleNullPoly]
  rfl

private lemma integral_finset_sum_and_integrable {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    refine ⟨?_, ?_⟩
    · simp_rw [Finset.sum_insert ha]
      exact ha_int.add hs_int
    · simp_rw [Finset.sum_insert ha]
      rw [integral_add ha_int hs_int, hs_eq]

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ :=
  (integral_finset_sum_and_integrable s f hf).2

private def aNullPolySpaceEquivRange {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2)) :
    aNullPolySpace A ≃ₗ[ℝ] nullspaceL2Range hA ν hsupp :=
  have : FiniteDimensional ℝ (nullspaceL2Range hA ν hsupp) := inferInstance
  have : CompleteSpace (nullspaceL2Range hA ν hsupp) := FiniteDimensional.completeSpace ℝ _
  { toFun := fun Q ↦
      ⟨aNullPolySpace.toLpL A ν hsupp 2 Q, by
        have heq := toLpL_nullspaceProjectionL_two_eq_orthogonalProjection hA ν hsupp hinj
          (aNullPolySpace.toLpL A ν hsupp 2 Q)
        rw [nullspaceProjectionL_self hA ν hsupp hinj 2 Q] at heq
        rw [heq]
        exact SetLike.coe_mem _⟩
    invFun := fun v ↦ nullspaceProjectionL hA ν hsupp hinj 2 (v : Lp V 2 ν)
    left_inv := fun Q ↦ nullspaceProjectionL_self hA ν hsupp hinj 2 Q
    right_inv := fun v ↦ by
      apply Subtype.ext
      dsimp only
      have heq := toLpL_nullspaceProjectionL_two_eq_orthogonalProjection hA ν hsupp hinj
        (v : Lp V 2 ν)
      rw [heq, Submodule.coe_orthogonalProjectionOnto_apply,
        Submodule.starProjection_eq_self_iff.mpr v.2]
    map_add' := fun Q₁ Q₂ ↦ by apply Subtype.ext; simp [map_add]
    map_smul' := fun c Q ↦ by apply Subtype.ext; simp [map_smul] }

private theorem nullspaceOrthoPoly_orthonormal {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (i j : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) :
    ∫ x, ⟪(nullspaceOrthoPoly hA ν hsupp hinj i : E → V) x,
      (nullspaceOrthoPoly hA ν hsupp hinj j : E → V) x⟫_ℝ ∂ν = if i = j then 1 else 0 := by
  let _ : FiniteDimensional ℝ (aNullPolySpace A) := hA.finiteDimensional_aNullPolySpace
  let f := nullspaceOrthoPoly hA ν hsupp hinj
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    intro Q _
    have hself := nullspaceProjectionL_self hA ν hsupp hinj 1 Q
    rw [nullspaceProjectionL_apply] at hself
    rw [← hself]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hcard : Fintype.card (Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) =
      Module.finrank ℝ (aNullPolySpace A) := by
    rw [Fintype.card_fin]
    exact (aNullPolySpaceEquivRange hA ν hsupp hinj).finrank_eq.symm
  have hind : LinearIndependent ℝ f :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan hcard
  have hself_i : f i = ∑ k, (∫ x, ⟪(f i : E → V) x, (f k : E → V) x⟫_ℝ ∂ν) • f k := by
    have h1 := (nullspaceProjectionL_self hA ν hsupp hinj 1 (f i)).symm
    rw [nullspaceProjectionL_apply] at h1
    nth_rw 1 [h1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [aNullPolySpace.coeFn_toLpL hsupp 1 (f i)] with x hx
    rw [hx]
  have hkron_i : f i = ∑ k, (if i = k then (1 : ℝ) else 0) • f k := by
    simp [Finset.sum_ite_eq, Finset.mem_univ]
  exact (Fintype.linearIndependent_iffₛ.mp hind)
    (fun k ↦ ∫ x, ⟪(f i : E → V) x, (f k : E → V) x⟫_ℝ ∂ν)
    (fun k ↦ if i = k then (1 : ℝ) else 0) (hself_i.symm.trans hkron_i) j

/-- Variational orthogonality characterization of `nullspaceProjectionL` at `p = 1`. -/
theorem nullspaceProjectionL_eq_iff {E V W : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace E] [BorelSpace E]
    {A : E →L[ℝ] (V →L[ℝ] W)} (hA : IsCEllipticSymbol A)
    (ν : Measure E) [IsFiniteMeasure ν] (hsupp : ∃ R : ℝ, ∀ᵐ x ∂ν, x ∈ Metric.closedBall 0 R)
    (hinj : Function.Injective (aNullPolySpace.toLpL A ν hsupp 2))
    (w : Lp V 1 ν) (P : aNullPolySpace A) :
    nullspaceProjectionL hA ν hsupp hinj 1 w = P ↔
      ∀ Q : aNullPolySpace A,
        ∫ x, ⟪(P : E → V) x, (Q : E → V) x⟫_ℝ ∂ν =
          ∫ x, ⟪(w : E → V) x, (Q : E → V) x⟫_ℝ ∂ν := by
  let f := nullspaceOrthoPoly hA ν hsupp hinj
  have hint_w (Q : aNullPolySpace A) :
      Integrable (fun x ↦ ⟪(w : E → V) x, (Q : E → V) x⟫_ℝ) ν := by
    rcases hsupp with ⟨R, hR⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      (contDiff_of_mem_aNullPolySpace Q.2).continuous.continuousOn
    refine ((memLp_one_iff_integrable.mp (Lp.memLp w)).norm.const_mul (max M 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable₂ (Lp.aestronglyMeasurable w)
        (contDiff_of_mem_aNullPolySpace Q.2).continuous.aestronglyMeasurable) ?_
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))
  have hint_P (P' Q : aNullPolySpace A) :
      Integrable (fun x ↦ ⟪(P' : E → V) x, (Q : E → V) x⟫_ℝ) ν := by
    have hmem := aNullPolySpace.memLp_of_ae_mem_closedBall hsupp 1 P'
    rcases hsupp with ⟨R, hR⟩
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E) R).exists_bound_of_continuousOn
      (contDiff_of_mem_aNullPolySpace Q.2).continuous.continuousOn
    refine ((memLp_one_iff_integrable.mp hmem).norm.const_mul (max M 0)).mono'
      (continuous_inner.comp_aestronglyMeasurable₂
        (contDiff_of_mem_aNullPolySpace P'.2).continuous.aestronglyMeasurable
        (contDiff_of_mem_aNullPolySpace Q.2).continuous.aestronglyMeasurable) ?_
    filter_upwards [hR] with x hx
    rw [Real.norm_eq_abs, mul_comm]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left ((hM x hx).trans (le_max_left M 0)) (norm_nonneg _))
  constructor
  · intro hP Q
    subst hP
    have hQ_exp : Q = ∑ k, (∫ x, ⟪(Q : E → V) x, (f k : E → V) x⟫_ℝ ∂ν) • f k := by
      have h1 := (nullspaceProjectionL_self hA ν hsupp hinj 1 Q).symm
      rw [nullspaceProjectionL_apply] at h1
      nth_rw 1 [h1]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      refine integral_congr_ae ?_
      filter_upwards [aNullPolySpace.coeFn_toLpL hsupp 1 Q] with x hx
      rw [hx]
    have hfk (k : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) :
        ∫ x, ⟪(nullspaceProjectionL hA ν hsupp hinj 1 w : E → V) x, (f k : E → V) x⟫_ℝ ∂ν =
          ∫ x, ⟪(w : E → V) x, (f k : E → V) x⟫_ℝ ∂ν := by
      rw [nullspaceProjectionL_apply]
      have hcoe : ((∑ j, (∫ x, ⟪(w : E → V) x, (f j : E → V) x⟫_ℝ ∂ν) • f j :
          aNullPolySpace A) : E → V) =
          fun x ↦ ∑ j, (∫ y, ⟪(w : E → V) y, (f j : E → V) y⟫_ℝ ∂ν) • (f j : E → V) x := by
        ext x; simp
      rw [hcoe]
      simp_rw [sum_inner, real_inner_smul_left]
      rw [integral_finset_sum' _ _ fun j _ ↦ (hint_P (f j) (f k)).const_mul _]
      have horth (j : Fin (Module.finrank ℝ (nullspaceL2Range hA ν hsupp))) :
          ∫ x, ⟪(f j : E → V) x, (f k : E → V) x⟫_ℝ ∂ν = if j = k then 1 else 0 :=
        nullspaceOrthoPoly_orthonormal hA ν hsupp hinj j k
      simp_rw [integral_const_mul, horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hQ_lhs : ∫ x, ⟪(nullspaceProjectionL hA ν hsupp hinj 1 w : E → V) x,
        (Q : E → V) x⟫_ℝ ∂ν =
        ∑ k, (∫ y, ⟪(Q : E → V) y, (f k : E → V) y⟫_ℝ ∂ν) *
          ∫ x, ⟪(nullspaceProjectionL hA ν hsupp hinj 1 w : E → V) x,
            (f k : E → V) x⟫_ℝ ∂ν := by
      conv_lhs =>
        arg 2; ext x; arg 3; rw [hQ_exp]
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
      simp_rw [inner_sum, real_inner_smul_right]
      rw [integral_finset_sum' _ _ fun k _ ↦ (hint_P _ (f k)).const_mul _]
      simp_rw [integral_const_mul]
    have hQ_rhs : ∫ x, ⟪(w : E → V) x, (Q : E → V) x⟫_ℝ ∂ν =
        ∑ k, (∫ y, ⟪(Q : E → V) y, (f k : E → V) y⟫_ℝ ∂ν) *
          ∫ x, ⟪(w : E → V) x, (f k : E → V) x⟫_ℝ ∂ν := by
      conv_lhs =>
        arg 2; ext x; arg 3; rw [hQ_exp]
        simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply]
      simp_rw [inner_sum, real_inner_smul_right]
      rw [integral_finset_sum' _ _ fun k _ ↦ (hint_w (f k)).const_mul _]
      simp_rw [integral_const_mul]
    rw [hQ_lhs, hQ_rhs]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg _ (hfk k)
  · intro hall
    have hP_self := (nullspaceProjectionL_self hA ν hsupp hinj 1 P).symm
    rw [nullspaceProjectionL_apply] at hP_self ⊢
    rw [hP_self]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1
    have hae : ∫ x, ⟪(aNullPolySpace.toLpL A ν hsupp 1 P : E → V) x, (f k : E → V) x⟫_ℝ ∂ν =
        ∫ x, ⟪(P : E → V) x, (f k : E → V) x⟫_ℝ ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [aNullPolySpace.coeFn_toLpL hsupp 1 P] with x hx
      rw [hx]
    exact (hae.trans (hall (f k))).symm

end NullspaceAndProjectionScaling

end Papers.arxiv_2112_06019
