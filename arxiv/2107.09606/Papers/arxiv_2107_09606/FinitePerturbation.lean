module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Akrami, P. G. Casazza, M. A. Hasankhani
   Fard, A. Rahimi, "A note on phase (norm) retrievable Real Hilbert space (fusion) frames",
   arXiv:2107.09606, https://arxiv.org/abs/2107.09606. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.CompleteCodomain
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Papers.arxiv_2107_09606.VectorRetrieval

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Spark Density, Operator Perturbation, and Non-Density of Norm Retrieval

Formalization of Section 4 (lines 464–571) of `main.tex`
(`arXiv:2107.09606v2`) under standard Lean axioms, covering density of finite-dimensional phase
and norm retrieval frames for `2n - 1 ≤ m`, repaired subspace-perturbation estimates
(``) with counterexamples to the un-repaired source claims, and
repaired norm-retrieval perturbation instability (``)
with counterexample and the non-density corollary for `m ≤ 2n - 2`.

## Main declarations

- Spanning & frames: `span_eq_top_of_doesNormRetrieval`,
  `exists_isHilbertFrame_of_span_eq_top`, `exists_isHilbertFrame_of_doesNormRetrieval`.
- Density (`2n - 1 ≤ m`): `matOfVec`, `isFullSparkVec_iff_inGeneralLinearPosition`,
  `isOpen_inGeneralLinearPosition_matOfVec`, `dense_inGeneralLinearPosition_matOfVec`,
  `dense_isFullSparkVec`, `dense_doesPhaseRetrieval_and_isHilbertFrame`,
  `dense_doesPhaseRetrieval`, `dense_doesNormRetrieval_and_isHilbertFrame`,
  `dense_doesNormRetrieval`, `dense_doesNormRetrieval_finrank`.
- Theorem 4.2 (repaired & counterexamples): `perturbationOp`, `norm_one_sub_perturbationOp_lt`,
  `norm_perturbationOp_lt`, `perturbationEquiv`, `norm_perturbationEquiv_symm_lt`,
  `norm_one_sub_perturbationEquiv_symm_lt`, `perturbationProj`, `perturbationProj_idem`,
  `range_perturbationProj_le`, `range_perturbationProj_eq`,
  `norm_starProjection_sub_perturbationProj_lt`,
  `one_sub_adjoint_perturbationProj_mem_orthogonal`,
  `norm_adjoint_perturbationProj_apply_lt_of_mem_orthogonal`,
  `norm_starProjection_target_le_of_mem_orthogonal`,
  `norm_one_sub_starProjection_target_ge_of_mem_orthogonal`,
  `unit_orthogonal_near_of_mem_orthogonal`, `exists_eps_orthogonal_unit_near`,
  `counterexample_thm4_2_item3_not_surjective`, `counterexample_thm4_2_item5_and_item7_formula`,
  `counterexample_thm4_2_norm_proj_diff_gt_eps`.
- Theorem 4.3 & non-density (`m ≤ 2n - 2`): `counterexample_thm4_3_literal`,
  `exists_ball_not_doesNormRetrieval_of_linearIndependent`, `not_doesNormRetrieval_of_card_lt`,
  `not_dense_doesNormRetrieval_of_lt`, `nonDenseWitnessFrame`,
  `exists_isHilbertFrame_nonDenseWitnessFrame`, `nonDenseWitnessFrame_mem_not_closure`,
  `not_dense_doesNormRetrieval_of_le`, `not_dense_doesNormRetrieval_of_le_two_mul_sub_two`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`, lines 464–571):
- Density remarks for `2n - 1 ≤ m` (lines 471–475): `dense_doesPhaseRetrieval_and_isHilbertFrame`,
  `dense_doesNormRetrieval_and_isHilbertFrame`, `dense_doesNormRetrieval_finrank`.
- Theorem 4.2 (``, lines 478–544): `perturbationOp`, `perturbationEquiv`,
  `perturbationProj`, `range_perturbationProj_eq`, `norm_starProjection_sub_perturbationProj_lt`,
  `unit_orthogonal_near_of_mem_orthogonal`, `exists_eps_orthogonal_unit_near`,
  `counterexample_thm4_2_item3_not_surjective`, `counterexample_thm4_2_item5_and_item7_formula`,
  `counterexample_thm4_2_norm_proj_diff_gt_eps`.
- Theorem 4.3 (``, lines 476–477, 547–567):
  `counterexample_thm4_3_literal`, `exists_ball_not_doesNormRetrieval_of_linearIndependent`,
  `nonDenseWitnessFrame`, `not_dense_doesNormRetrieval_of_le_two_mul_sub_two`.

## Formalization Notes

1. **Theorem 4.2(3)**: `Q = S P S⁻¹` has range `Y` only if `T : X → Y` is surjective (if `T` is
   `X ↪ Y` with `X ⊊ Y`, then `S = I` and `range Q = X ≠ Y`).
2. **Theorem 4.2(4)–(7)**: Line 522 weakens `2ε/(1 - ε)` to `(1 + ε²)/(1 - ε)`; item (5) writes
   `x ∈ X` instead of `x ⊥ X`, and for `x ⊥ X` we have `Q x = 0` and `(I - Q) x = x ∉ Yᗮ`,
   while line 525 (`‖(P - Q) x‖ ≤ ε ‖x‖`) also fails. Using `P_Y := Y.starProjection` (with
   `Function.Surjective T`) yields `‖P_Y x‖ ≤ (ε/(1 - ε))‖x‖` and the `δ`-approximation in `Yᗮ`.
3. **Theorem 4.3**: False as stated for arbitrary frames failing norm retrieval with `m ≤ 2n - 2`
   (`![e₀, e₁, e₀, e₀ + e₂]` in `ℝ³` has arbitrarily close norm-retrievable perturbations), since
   `J₁ ⊂ I` need not control `I \ J₁`. Linear independence on `I` and `Iᶜ` repairs Theorem 4.3
   and yields non-density for `m ≤ 2n - 2`.
-/

public section

open Filter Set Topology ContinuousLinearMap MeasureTheory
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2107_09606

/-! ### Finite-dimensional spanning sets and Hilbert frames -/

section FiniteFrames

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Any family of vectors doing norm retrieval in a finite-dimensional real inner product space
spans the ambient space. -/
theorem span_eq_top_of_doesNormRetrieval {f : ι → H} (hf : DoesNormRetrieval f) :
    Submodule.span ℝ (Set.range f) = ⊤ := by
  by_contra hne
  have hcl : IsClosed (Submodule.span ℝ (Set.range f) : Set H) :=
    Submodule.isClosed_of_finiteDimensional _
  have : CompleteSpace (Submodule.span ℝ (Set.range f)) := hcl.completeSpace_coe
  have horth_ne : (Submodule.span ℝ (Set.range f))ᗮ ≠ ⊥ := by
    rwa [ne_eq, Submodule.orthogonal_eq_bot_iff]
  rw [ne_eq, Submodule.eq_bot_iff] at horth_ne
  push Not at horth_ne
  obtain ⟨x, hx, hx0⟩ := horth_ne
  have hxeq0 : ∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪(0 : H), f i⟫_ℝ| := fun i ↦ by
    have h0 : ⟪x, f i⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal' _ _).mp hx _ (Submodule.subset_span ⟨i, rfl⟩)
    simp [h0]
  have hnx : ‖x‖ = ‖(0 : H)‖ := (doesNormRetrieval_iff.mp hf) x 0 hxeq0
  rw [norm_zero, norm_eq_zero] at hnx
  exact hx0 hnx

/-- Every finite spanning family in a finite-dimensional real inner product space is a Hilbert
frame. -/
theorem exists_isHilbertFrame_of_span_eq_top [Finite ι] {f : ι → H}
    (hspan : Submodule.span ℝ (Set.range f) = ⊤) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ f A B := by
  classical
  cases nonempty_fintype ι
  by_cases hsub : Subsingleton H
  · refine ⟨1, 1, InnerProductSpace.isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩⟩
    obtain rfl := Subsingleton.elim x 0
    simp [Summable.of_finite]
  · have : Nontrivial H := not_subsingleton_iff_nontrivial.mp hsub
    let g : H → ℝ := fun x ↦ ∑ i : ι, ‖⟪f i, x⟫_ℝ‖ ^ 2
    have hg_cont : Continuous g := by fun_prop
    have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
    have hne : (Metric.sphere (0 : H) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
    obtain ⟨u, hu_mem, hu_min⟩ := hcomp.exists_isMinOn hne hg_cont.continuousOn
    obtain ⟨v, hv_mem, hv_max⟩ := hcomp.exists_isMaxOn hne hg_cont.continuousOn
    have hu_norm : ‖u‖ = 1 := by simpa using hu_mem
    have hu_ne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu_norm; exact zero_ne_one hu_norm
    have hA_pos : 0 < g u := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) fun h0 ↦ ?_
      have hi0 : ∀ i : ι, ⟪u, f i⟫_ℝ = 0 := fun i ↦ by
        have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp h0.symm i
          (Finset.mem_univ i)
        rw [real_inner_comm]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      have hu_orth : u ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
        rw [Submodule.mem_orthogonal']
        intro z hz
        induction hz using Submodule.span_induction with
        | mem w hw => rcases hw with ⟨i, rfl⟩; exact hi0 i
        | zero => simp
        | add a b _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
        | smul c a _ ha => rw [inner_smul_right, ha, mul_zero]
      rw [hspan, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hu_orth
      exact hu_ne hu_orth
    have hhom (c : ℝ) (x : H) : g (c • x) = c ^ 2 * g x := by
      simp only [g, inner_smul_right, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum]
    have hunit (x : H) (hx : x ≠ 0) :
        ∃ w ∈ Metric.sphere (0 : H) 1, g x = ‖x‖ ^ 2 * g w := by
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      refine ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hxpos.ne'], ?_⟩
      rw [← hhom, smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
    refine ⟨g u, g v,
      InnerProductSpace.isHilbertFrame_iff.mpr ⟨hA_pos, hv_max hu_mem, fun x ↦ ?_⟩⟩
    refine ⟨Summable.of_finite, ?_, ?_⟩
    · rw [tsum_fintype]
      change g u * ‖x‖ ^ 2 ≤ g x
      by_cases hx : x = 0
      · subst hx; simp [g]
      · obtain ⟨w, hw_mem, hgx⟩ := hunit x hx
        rw [hgx, mul_comm (g u)]
        exact mul_le_mul_of_nonneg_left (hu_min hw_mem) (sq_nonneg _)
    · rw [tsum_fintype]
      change g x ≤ g v * ‖x‖ ^ 2
      by_cases hx : x = 0
      · subst hx; simp [g]
      · obtain ⟨w, hw_mem, hgx⟩ := hunit x hx
        rw [hgx, mul_comm (g v)]
        exact mul_le_mul_of_nonneg_left (hv_max hw_mem) (sq_nonneg _)

/-- Every finite norm-retrieving family in a finite-dimensional real inner product space is a
Hilbert frame. -/
theorem exists_isHilbertFrame_of_doesNormRetrieval [Finite ι] {f : ι → H}
    (hf : DoesNormRetrieval f) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ f A B :=
  exists_isHilbertFrame_of_span_eq_top (span_eq_top_of_doesNormRetrieval hf)

end FiniteFrames

/-! ### Density of phase and norm retrieval frames for `2n - 1 ≤ m` (lines 471–475) -/

section DensityLargeM

/-- Column matrix `Matrix (Fin n) (Fin m) ℝ` associated to a family
`f : Fin m → EuclideanSpace ℝ (Fin n)`. -/
def matOfVec {n m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ f j i

/-- Definitional equation for `matOfVec`. -/
theorem matOfVec_def {n m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n)) :
    matOfVec f = Matrix.of fun i j ↦ f j i := by rfl

/-- Entry characterization for `matOfVec`. -/
@[simp, grind =]
theorem matOfVec_apply {n m : ℕ} (f : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin n) (j : Fin m) :
    matOfVec f i j = f j i := by rfl

/-- When `n ≤ m`, `IsFullSparkVec f` holds if and only if `matOfVec f` is in General Linear
Position. -/
theorem isFullSparkVec_iff_inGeneralLinearPosition {n m : ℕ} (hnm : n ≤ m)
    (f : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsFullSparkVec f ↔ (matOfVec f).InGeneralLinearPosition := by
  have hcol_li (s : Finset (Fin m)) :
      LinearIndependent ℝ (fun j : s ↦ f j.1) ↔
        LinearIndependent ℝ (fun j : s ↦ (matOfVec f).col j.1) := by
    have hfun : (fun j : s ↦ (matOfVec f).col j.1) =
        (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap ∘ (fun j : s ↦ f j.1) := by
      ext j i; rfl
    rw [hfun, (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.linearIndependent_iff
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).ker]
  rw [isFullSparkVec_iff, Matrix.inGeneralLinearPosition_iff_card_eq_min]
  have hmin : min (Fintype.card (Fin n)) (Fintype.card (Fin m)) = n := by
    simp [min_eq_left hnm]
  rw [hmin]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  refine ⟨fun ⟨_, hli⟩ s hs ↦ (hcol_li s).mp (hli s hs),
    fun hli ↦ ⟨hnm, fun s hs ↦ (hcol_li s).mpr (hli s hs)⟩⟩

private def vecMatHomeomorph (n m : ℕ) :
    (Fin m → EuclideanSpace ℝ (Fin n)) ≃ₜ Matrix (Fin n) (Fin m) ℝ where
  toFun := matOfVec
  invFun A j := WithLp.toLp 2 (A.col j)
  left_inv f := by ext j i; rfl
  right_inv A := by ext i j; rfl
  continuous_toFun := by
    change Continuous fun f : Fin m → EuclideanSpace ℝ (Fin n) ↦ fun i j ↦ f j i
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp (continuous_apply j)
  continuous_invFun := by
    have htoLp : Continuous (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap :=
      LinearMap.continuous_of_finiteDimensional _
    refine continuous_pi fun j ↦ htoLp.comp ?_
    exact continuous_pi fun i ↦ (continuous_apply j).comp (continuous_apply i)

private lemma isOpenPosMeasure_matrix_volume (n m : ℕ) :
    MeasureTheory.Measure.IsOpenPosMeasure (volume : Measure (Matrix (Fin n) (Fin m) ℝ)) := by
  have hcont : Continuous (Matrix.ofMeasurableEquiv (Fin n) (Fin m) ℝ) := by
    change Continuous fun A : Fin n → Fin m → ℝ ↦ Matrix.of A
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact (continuous_apply j).comp (continuous_apply i)
  have hmp := Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin m) ℝ
  rw [← hmp.map_eq]
  exact hcont.isOpenPosMeasure_map (Matrix.ofMeasurableEquiv (Fin n) (Fin m) ℝ).surjective

/-- The set of `m`-element families in `EuclideanSpace ℝ (Fin n)` whose column matrix is in
General Linear Position is open. -/
theorem isOpen_inGeneralLinearPosition_matOfVec (n m : ℕ) :
    IsOpen {f : Fin m → EuclideanSpace ℝ (Fin n) | (matOfVec f).InGeneralLinearPosition} :=
  Matrix.isOpen_setOf_inGeneralLinearPosition.preimage (vecMatHomeomorph n m).continuous

/-- The set of `m`-element families in `EuclideanSpace ℝ (Fin n)` whose column matrix is in
General Linear Position is dense. -/
theorem dense_inGeneralLinearPosition_matOfVec (n m : ℕ) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) | (matOfVec f).InGeneralLinearPosition} := by
  have _ := isOpenPosMeasure_matrix_volume n m
  have hae : ∀ᵐ A : Matrix (Fin n) (Fin m) ℝ ∂volume, A.InGeneralLinearPosition :=
    ae_iff.mpr Matrix.measure_not_inGeneralLinearPosition_eq_zero
  have hd_mat : Dense {A : Matrix (Fin n) (Fin m) ℝ | A.InGeneralLinearPosition} :=
    MeasureTheory.Measure.dense_of_ae hae
  exact hd_mat.preimage (vecMatHomeomorph n m).isOpenMap

/-- When `n ≤ m`, full-spark families are dense in `Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem dense_isFullSparkVec {n m : ℕ} (hnm : n ≤ m) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) | IsFullSparkVec f} := by
  have hd := dense_inGeneralLinearPosition_matOfVec n m
  exact hd.mono fun f hf ↦ (isFullSparkVec_iff_inGeneralLinearPosition hnm f).mpr hf

/-- When `1 ≤ n` and `2 * n - 1 ≤ m`, families doing phase retrieval that are also Hilbert
frames are dense in `Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem dense_doesPhaseRetrieval_and_isHilbertFrame {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2 * n - 1 ≤ m) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) |
      DoesPhaseRetrieval f ∧ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ f A B} := by
  have hnm : n ≤ m := by omega
  have hd := dense_isFullSparkVec hnm
  refine hd.mono fun f hf ↦ ?_
  have hpr : DoesPhaseRetrieval f := doesPhaseRetrieval_of_isFullSparkVec hf (by simpa using hm)
  exact ⟨hpr, exists_isHilbertFrame_of_doesNormRetrieval hpr.doesNormRetrieval⟩

/-- When `1 ≤ n` and `2 * n - 1 ≤ m`, phase-retrievable families are dense in
`Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem dense_doesPhaseRetrieval {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) | DoesPhaseRetrieval f} := by
  have hd := dense_doesPhaseRetrieval_and_isHilbertFrame hn hm
  exact hd.mono fun _ h ↦ And.left h

/-- When `1 ≤ n` and `2 * n - 1 ≤ m`, norm-retrievable Hilbert frames are dense in
`Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem dense_doesNormRetrieval_and_isHilbertFrame {n m : ℕ} (hn : 1 ≤ n)
    (hm : 2 * n - 1 ≤ m) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) |
      DoesNormRetrieval f ∧ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ f A B} := by
  have hd := dense_doesPhaseRetrieval_and_isHilbertFrame hn hm
  exact hd.mono fun _ h ↦ ⟨(And.left h).doesNormRetrieval, And.right h⟩

/-- When `1 ≤ n` and `2 * n - 1 ≤ m`, norm-retrievable families are dense in
`Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem dense_doesNormRetrieval {n m : ℕ} (hn : 1 ≤ n) (hm : 2 * n - 1 ≤ m) :
    Dense {f : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval f} := by
  have hd := dense_doesNormRetrieval_and_isHilbertFrame hn hm
  exact hd.mono fun _ h ↦ And.left h

/-- General finite-dimensional version: for any finite-dimensional real inner product space `H`
with `1 ≤ finrank ℝ H` and `2 * finrank ℝ H - 1 ≤ m`, norm-retrievable Hilbert frames are dense
in `Fin m → H`. -/
theorem dense_doesNormRetrieval_finrank
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} (hn : 1 ≤ Module.finrank ℝ H) (hm : 2 * Module.finrank ℝ H - 1 ≤ m) :
    Dense {f : Fin m → H |
      DoesNormRetrieval f ∧ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ f A B} := by
  let e : H ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ H)) :=
    (stdOrthonormalBasis ℝ H).repr
  let he : (Fin m → H) ≃ₜ (Fin m → EuclideanSpace ℝ (Fin (Module.finrank ℝ H))) :=
    Homeomorph.piCongrRight fun _ ↦ e.toHomeomorph
  have hdense := (dense_doesNormRetrieval_and_isHilbertFrame hn hm).preimage he.isOpenMap
  refine hdense.mono fun f hf ↦ ?_
  rcases hf with ⟨hnr, A, B, hfr⟩
  refine ⟨?_, A, B, ?_⟩
  · rw [doesNormRetrieval_iff] at hnr ⊢
    intro x y hxy
    have hxy' : ∀ i : Fin m, |⟪e x, e (f i)⟫_ℝ| = |⟪e y, e (f i)⟫_ℝ| := fun i ↦ by
      simpa [e.inner_map_map] using hxy i
    simpa [e.norm_map] using hnr (e x) (e y) hxy'
  · exact (InnerProductSpace.isHilbertFrame_map_linearIsometryEquiv_iff e).mp hfr

end DensityLargeM

/-! ### Subspace perturbation operators, repaired bounds, and counterexamples -/

section PerturbationTheorem42

section GeneralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Perturbation operator `S(P x + (I - P) x) = T P x + (I - P) x` associated to `T : X →L[ℝ] Y`
and orthogonal projection `P` onto `X`. -/
noncomputable def perturbationOp (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) : H →L[ℝ] H :=
  (Y.subtypeL.comp T).comp X.orthogonalProjectionOnto + (1 - X.starProjection)

/-- Definitional equation for `perturbationOp`. -/
theorem perturbationOp_def (X Y : Submodule ℝ H) [X.HasOrthogonalProjection] (T : X →L[ℝ] Y) :
    perturbationOp X Y T =
      (Y.subtypeL.comp T).comp X.orthogonalProjectionOnto + (1 - X.starProjection) := by rfl

/-- Pointwise evaluation of `perturbationOp`. -/
@[simp, grind =]
theorem perturbationOp_apply (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) (x : H) :
    perturbationOp X Y T x =
      (T (X.orthogonalProjectionOnto x) : H) + (x - X.starProjection x) := by rfl

/-- Operator norm bound `‖1 - S‖ < ε` whenever `‖Y.subtypeL.comp T - X.subtypeL‖ < ε`. -/
theorem norm_one_sub_perturbationOp_lt {X Y : Submodule ℝ H} [X.HasOrthogonalProjection]
    {T : X →L[ℝ] Y} {ε : ℝ} (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    ‖1 - perturbationOp X Y T‖ < ε := by
  have hle : ‖1 - perturbationOp X Y T‖ ≤ ‖Y.subtypeL.comp T - X.subtypeL‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    have hsub : (1 - perturbationOp X Y T) x =
        -(Y.subtypeL.comp T - X.subtypeL) (X.orthogonalProjectionOnto x) := by
      simp only [sub_apply, one_apply_eq_self, perturbationOp_apply,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
        Submodule.coe_orthogonalProjectionOnto_apply]
      abel
    rw [hsub, norm_neg]
    calc ‖(Y.subtypeL.comp T - X.subtypeL) (X.orthogonalProjectionOnto x)‖
        ≤ ‖Y.subtypeL.comp T - X.subtypeL‖ * ‖X.orthogonalProjectionOnto x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖Y.subtypeL.comp T - X.subtypeL‖ * ‖x‖ :=
          mul_le_mul_of_nonneg_left (X.norm_orthogonalProjectionOnto_apply_le x) (norm_nonneg _)
  exact hle.trans_lt hT

/-- Operator norm bound `‖S‖ < 1 + ε` whenever `‖Y.subtypeL.comp T - X.subtypeL‖ < ε`. -/
theorem norm_perturbationOp_lt {X Y : Submodule ℝ H} [X.HasOrthogonalProjection]
    {T : X →L[ℝ] Y} {ε : ℝ} (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    ‖perturbationOp X Y T‖ < 1 + ε := by
  have h1S := norm_one_sub_perturbationOp_lt hT
  have hone : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  have hsub : ‖perturbationOp X Y T‖ ≤ ‖(1 : H →L[ℝ] H)‖ + ‖1 - perturbationOp X Y T‖ := by
    calc ‖perturbationOp X Y T‖
        = ‖1 - (1 - perturbationOp X Y T)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖(1 : H →L[ℝ] H)‖ + ‖1 - perturbationOp X Y T‖ := norm_sub_le _ _
  linarith

section PerturbationOperators

variable [CompleteSpace H]

private noncomputable def perturbationUnit {X Y : Submodule ℝ H} [X.HasOrthogonalProjection]
    {T : X →L[ℝ] Y} {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) : (H →L[ℝ] H)ˣ :=
  Units.oneSub (1 - perturbationOp X Y T) ((norm_one_sub_perturbationOp_lt hT).trans hε1)

/-- The continuous linear automorphism `S : H ≃L[ℝ] H` constructed by Neumann inversion when
`‖Y.subtypeL.comp T - X.subtypeL‖ < ε < 1`. -/
noncomputable def perturbationEquiv (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    H ≃L[ℝ] H :=
  ContinuousLinearEquiv.unitsEquiv ℝ H (perturbationUnit hε1 hT)

/-- Coercion of `perturbationEquiv` to a continuous linear map equals `perturbationOp`. -/
@[simp, grind =]
theorem coe_perturbationEquiv (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    (perturbationEquiv X Y T hε1 hT : H →L[ℝ] H) = perturbationOp X Y T := by
  change ((perturbationUnit hε1 hT : (H →L[ℝ] H)ˣ) : H →L[ℝ] H) = perturbationOp X Y T
  simp [perturbationUnit]

/-- Inverse operator norm bound `‖S⁻¹‖ < (1 - ε)⁻¹`. -/
theorem norm_perturbationEquiv_symm_lt {X Y : Submodule ℝ H} [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    ‖((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H)‖ < (1 - ε)⁻¹ := by
  have h1S := norm_one_sub_perturbationOp_lt hT
  have hlt1 : ‖1 - perturbationOp X Y T‖ < 1 := h1S.trans hε1
  have htsum : ((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H) =
      ∑' n : ℕ, (1 - perturbationOp X Y T) ^ n := by rfl
  have hone : ‖(1 : H →L[ℝ] H)‖ ≤ 1 := by
    rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le
  have hle : ‖((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H)‖ ≤
      (1 - ‖1 - perturbationOp X Y T‖)⁻¹ := by
    rw [htsum]
    have hgeom := tsum_geometric_le_of_norm_lt_one (1 - perturbationOp X Y T) hlt1
    linarith
  exact hle.trans_lt (inv_strictAnti₀ (sub_pos.mpr hε1) (by linarith))

/-- Perturbation bound `‖1 - S⁻¹‖ < ε / (1 - ε)` on the inverse operator. -/
theorem norm_one_sub_perturbationEquiv_symm_lt {X Y : Submodule ℝ H}
    [X.HasOrthogonalProjection] (T : X →L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    ‖1 - ((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H)‖ < ε / (1 - ε) := by
  let eS := perturbationEquiv X Y T hε1 hT
  have hSinv_eq : 1 - (eS.symm : H →L[ℝ] H) =
      -((eS.symm : H →L[ℝ] H).comp (1 - perturbationOp X Y T)) := by
    ext x
    have hinv : eS.symm (perturbationOp X Y T x) = x := by
      have h1 : (eS.symm : H →L[ℝ] H) ((eS : H →L[ℝ] H) x) = x := eS.symm_apply_apply x
      simpa [eS, coe_perturbationEquiv] using h1
    simp only [sub_apply, one_apply_eq_self, neg_apply, ContinuousLinearMap.comp_apply, map_sub]
    change x - eS.symm x = -(eS.symm x - eS.symm (perturbationOp X Y T x))
    rw [hinv]; abel
  have h1S := norm_one_sub_perturbationOp_lt hT
  have hSinv := norm_perturbationEquiv_symm_lt T hε1 hT
  rw [hSinv_eq, norm_neg]
  calc ‖((eS.symm : H →L[ℝ] H).comp (1 - perturbationOp X Y T))‖
      ≤ ‖(eS.symm : H →L[ℝ] H)‖ * ‖1 - perturbationOp X Y T‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ < (1 - ε)⁻¹ * ε := by
        by_cases h0 : ‖1 - perturbationOp X Y T‖ = 0
        · rw [h0, mul_zero]; exact mul_pos (inv_pos.mpr (sub_pos.mpr hε1)) hε
        · exact mul_lt_mul'' hSinv h1S (norm_nonneg _)
            (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)).le
    _ = ε / (1 - ε) := inv_mul_eq_div _ _

/-- The conjugated idempotent operator `Q = S P S⁻¹`. -/
noncomputable def perturbationProj (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    H →L[ℝ] H :=
  (perturbationEquiv X Y T hε1 hT : H →L[ℝ] H).comp
    (X.starProjection.comp ((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H))

/-- Definitional equation for `perturbationProj`. -/
theorem perturbationProj_def (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    perturbationProj X Y T hε1 hT =
      (perturbationEquiv X Y T hε1 hT : H →L[ℝ] H).comp
        (X.starProjection.comp ((perturbationEquiv X Y T hε1 hT).symm : H →L[ℝ] H)) := by rfl

/-- Pointwise evaluation of `perturbationProj`. -/
@[simp, grind =]
theorem perturbationProj_apply (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε)
    (x : H) :
    perturbationProj X Y T hε1 hT x =
      perturbationEquiv X Y T hε1 hT
        (X.starProjection ((perturbationEquiv X Y T hε1 hT).symm x)) := by rfl

/-- `Q = S P S⁻¹` is always idempotent (`Q ∘L Q = Q`). -/
theorem perturbationProj_idem (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    (perturbationProj X Y T hε1 hT).comp (perturbationProj X Y T hε1 hT) =
      perturbationProj X Y T hε1 hT := by
  ext x
  simp only [ContinuousLinearMap.comp_apply, perturbationProj_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  congr 1
  exact congrArg (fun f : H →L[ℝ] H ↦ f _) X.isIdempotentElem_starProjection.eq

/-- The range of `Q = S P S⁻¹` is always contained in `Y`. -/
theorem range_perturbationProj_le (X Y : Submodule ℝ H) [X.HasOrthogonalProjection]
    (T : X →L[ℝ] Y) {ε : ℝ} (hε1 : ε < 1) (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    LinearMap.range (perturbationProj X Y T hε1 hT).toLinearMap ≤ Y := by
  rintro _ ⟨x, rfl⟩
  simp only [ContinuousLinearMap.coe_coe, perturbationProj_apply]
  change (perturbationEquiv X Y T hε1 hT : H →L[ℝ] H)
    (X.starProjection ((perturbationEquiv X Y T hε1 hT).symm x)) ∈ Y
  rw [coe_perturbationEquiv, perturbationOp_apply]
  have hmem := X.starProjection_apply_mem ((perturbationEquiv X Y T hε1 hT).symm x)
  rw [X.starProjection_eq_self_iff.mpr hmem, sub_self, add_zero]
  exact SetLike.coe_mem _

/-- Assuming `Function.Surjective T`, `Q = S P S⁻¹` has range equal to `Y` (`range Q = Y`). -/
theorem range_perturbationProj_eq {X Y : Submodule ℝ H} [X.HasOrthogonalProjection]
    {T : X →L[ℝ] Y} (hsurj : Function.Surjective T) {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    LinearMap.range (perturbationProj X Y T hε1 hT).toLinearMap = Y := by
  refine le_antisymm (range_perturbationProj_le X Y T hε1 hT) fun y hy ↦ ⟨y, ?_⟩
  obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
  have hSx : perturbationEquiv X Y T hε1 hT (x : H) = y := by
    change (perturbationEquiv X Y T hε1 hT : H →L[ℝ] H) (x : H) = y
    rw [coe_perturbationEquiv, perturbationOp_apply,
      X.orthogonalProjectionOnto_mem_subspace_eq_self, X.starProjection_mem_subspace_eq_self,
      sub_self, add_zero, hx]
  have hSinv : (perturbationEquiv X Y T hε1 hT).symm y = (x : H) :=
    (perturbationEquiv X Y T hε1 hT).symm_apply_eq.mpr hSx.symm
  simp only [ContinuousLinearMap.coe_coe, perturbationProj_apply, hSinv,
    X.starProjection_mem_subspace_eq_self, hSx]

/-- Projection difference bounds `‖P - Q‖ < 2 * ε / (1 - ε)` and
`‖P - Q‖ < (1 + ε ^ 2) / (1 - ε)`. -/
theorem norm_starProjection_sub_perturbationProj_lt {X Y : Submodule ℝ H}
    [X.HasOrthogonalProjection] (T : X →L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) :
    ‖X.starProjection - perturbationProj X Y T hε1 hT‖ < 2 * ε / (1 - ε) ∧
      ‖X.starProjection - perturbationProj X Y T hε1 hT‖ < (1 + ε ^ 2) / (1 - ε) := by
  let eS := perturbationEquiv X Y T hε1 hT
  let S : H →L[ℝ] H := perturbationOp X Y T
  let Sinv : H →L[ℝ] H := (eS.symm : H →L[ℝ] H)
  let P : H →L[ℝ] H := X.starProjection
  have hdecomp : P - perturbationProj X Y T hε1 hT =
      (1 - S).comp P + S.comp (P.comp (1 - Sinv)) := by
    ext x
    have hS_eq : (eS : H →L[ℝ] H) = perturbationOp X Y T := coe_perturbationEquiv X Y T hε1 hT
    simp only [P, S, Sinv, perturbationProj_apply, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, one_apply_eq_self, map_sub]
    change P x - (eS : H →L[ℝ] H) (P (Sinv x)) =
      (P x - S (P x)) + (S (P x) - S (P (Sinv x)))
    dsimp only [S]; rw [← hS_eq]; abel
  have h1S := norm_one_sub_perturbationOp_lt hT
  have hS := norm_perturbationOp_lt hT
  have h1Sinv := norm_one_sub_perturbationEquiv_symm_lt T hε hε1 hT
  have hP : ‖P‖ ≤ 1 := X.starProjection_norm_le
  have hterm1 : ‖(1 - S).comp P‖ < ε :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt <|
      (mul_le_of_le_one_right (norm_nonneg _) hP).trans_lt h1S
  have hterm2 : ‖S.comp (P.comp (1 - Sinv))‖ < (1 + ε) * (ε / (1 - ε)) := by
    have h1 : ‖S.comp (P.comp (1 - Sinv))‖ ≤ ‖S‖ * ‖1 - Sinv‖ :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
        mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_of_le_one_left (norm_nonneg _) hP)) (norm_nonneg _)
    have h2 : ‖S‖ * ‖1 - Sinv‖ < (1 + ε) * (ε / (1 - ε)) := by
      by_cases hS0 : ‖S‖ = 0
      · rw [hS0, zero_mul]; exact mul_pos (by linarith) (div_pos hε (sub_pos.mpr hε1))
      · exact mul_lt_mul'' hS h1Sinv (norm_nonneg _) (norm_nonneg _)
    exact h1.trans_lt h2
  have hsum : ‖X.starProjection - perturbationProj X Y T hε1 hT‖ < 2 * ε / (1 - ε) := by
    rw [hdecomp]
    calc ‖(1 - S).comp P + S.comp (P.comp (1 - Sinv))‖
        ≤ ‖(1 - S).comp P‖ + ‖S.comp (P.comp (1 - Sinv))‖ := norm_add_le _ _
      _ < ε + (1 + ε) * (ε / (1 - ε)) := add_lt_add hterm1 hterm2
      _ = 2 * ε / (1 - ε) := by
          have hne : 1 - ε ≠ 0 := (sub_pos.mpr hε1).ne'
          field_simp [hne]; ring
  refine ⟨hsum, hsum.trans (div_lt_div_of_pos_right ?_ (sub_pos.mpr hε1))⟩
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hε1.ne')]

/-- Optional `Q.adjoint` observation: when `T` is surjective, `(1 - Q.adjoint) x` always lies
in `Yᗮ`. -/
theorem one_sub_adjoint_perturbationProj_mem_orthogonal {X Y : Submodule ℝ H}
    [X.HasOrthogonalProjection] {T : X →L[ℝ] Y}
    (hsurj : Function.Surjective T) {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) (x : H) :
    (1 - (perturbationProj X Y T hε1 hT).adjoint) x ∈ Yᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hy_rng : y ∈ LinearMap.range (perturbationProj X Y T hε1 hT).toLinearMap := by
    rw [range_perturbationProj_eq hsurj hε1 hT]; exact hy
  obtain ⟨z, hz⟩ := hy_rng
  have hQy : perturbationProj X Y T hε1 hT y = y := by
    have hid : perturbationProj X Y T hε1 hT (perturbationProj X Y T hε1 hT z) =
        perturbationProj X Y T hε1 hT z :=
      congrArg (fun f : H →L[ℝ] H ↦ f z) (perturbationProj_idem X Y T hε1 hT)
    rwa [show perturbationProj X Y T hε1 hT z = y from hz] at hid
  rw [sub_apply, one_apply_eq_self, inner_sub_right,
    ContinuousLinearMap.adjoint_inner_right, hQy, sub_self]

/-- Optional `Q.adjoint` bound: for nonzero `x ∈ Xᗮ`, `‖Q.adjoint x‖ < (2ε / (1 - ε)) * ‖x‖`. -/
theorem norm_adjoint_perturbationProj_apply_lt_of_mem_orthogonal {X Y : Submodule ℝ H}
    [X.HasOrthogonalProjection] (T : X →L[ℝ] Y) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) {x : H} (hx : x ∈ Xᗮ) (hx0 : x ≠ 0) :
    ‖(perturbationProj X Y T hε1 hT).adjoint x‖ < (2 * ε / (1 - ε)) * ‖x‖ := by
  have hP0 : X.starProjection x = 0 := X.starProjection_apply_eq_zero_iff.mpr hx
  have hP_adj : X.starProjection.adjoint = X.starProjection :=
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
      X.starProjection_isSymmetric).adjoint_eq
  have hQ_eq : (perturbationProj X Y T hε1 hT).adjoint x =
      (perturbationProj X Y T hε1 hT - X.starProjection).adjoint x := by
    rw [map_sub, sub_apply, hP_adj, hP0, sub_zero]
  have hnorm_adj : ‖(perturbationProj X Y T hε1 hT - X.starProjection).adjoint‖ <
      2 * ε / (1 - ε) := by
    rw [LinearIsometryEquiv.norm_map, norm_sub_rev]
    exact (norm_starProjection_sub_perturbationProj_lt T hε hε1 hT).1
  rw [hQ_eq]
  exact (ContinuousLinearMap.le_opNorm _ x).trans_lt
    (mul_lt_mul_of_pos_right hnorm_adj (norm_pos_iff.mpr hx0))

end PerturbationOperators

/-- Using the orthogonal projection `Y.starProjection` and surjectivity of `T`, every `x ∈ Xᗮ`
satisfies `‖Y.starProjection x‖ ≤ (ε / (1 - ε)) * ‖x‖`. -/
theorem norm_starProjection_target_le_of_mem_orthogonal {X Y : Submodule ℝ H}
    [Y.HasOrthogonalProjection] {T : X →L[ℝ] Y}
    (hsurj : Function.Surjective T) {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) {x : H} (hx : x ∈ Xᗮ) :
    ‖Y.starProjection x‖ ≤ (ε / (1 - ε)) * ‖x‖ := by
  let η : ℝ := ‖Y.subtypeL.comp T - X.subtypeL‖
  have hη1 : η < 1 := hT.trans hε1
  have hmemY : Y.starProjection x ∈ Y := Y.starProjection_apply_mem x
  obtain ⟨u, hu⟩ := hsurj ⟨Y.starProjection x, hmemY⟩
  have hdiff_u : ‖Y.starProjection x - (u : H)‖ ≤ η * ‖u‖ := by
    rw [show Y.starProjection x - (u : H) = (Y.subtypeL.comp T - X.subtypeL) u by simp [hu]]
    exact ContinuousLinearMap.le_opNorm _ u
  have hu_le : (1 - η) * ‖u‖ ≤ ‖Y.starProjection x‖ := by
    have htri : ‖(u : H)‖ - ‖Y.starProjection x‖ ≤ ‖Y.starProjection x - (u : H)‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    have hnorm_u : ‖(u : H)‖ = ‖u‖ := rfl
    linarith [hdiff_u, htri]
  have hx_u : ⟪x, (u : H)⟫_ℝ = 0 := (Submodule.mem_orthogonal' X x).mp hx (u : H) u.2
  have hnorm_sq : ‖Y.starProjection x‖ ^ 2 ≤ η * ‖x‖ * ‖u‖ := by
    have hpy_sq : ‖Y.starProjection x‖ ^ 2 = ⟪x, Y.starProjection x - (u : H)⟫_ℝ := by
      have hperp := Y.starProjection_inner_eq_zero x (Y.starProjection x) hmemY
      rw [inner_sub_left, sub_eq_zero] at hperp
      rw [inner_sub_right, hx_u, sub_zero, hperp, real_inner_self_eq_norm_sq]
    calc ‖Y.starProjection x‖ ^ 2 = ⟪x, Y.starProjection x - (u : H)⟫_ℝ := hpy_sq
      _ ≤ ‖x‖ * ‖Y.starProjection x - (u : H)‖ := real_inner_le_norm _ _
      _ ≤ η * ‖x‖ * ‖u‖ := by nlinarith [hdiff_u, norm_nonneg x]
  have hη_bound : ‖Y.starProjection x‖ ≤ (η / (1 - η)) * ‖x‖ := by
    by_cases hpy0 : ‖Y.starProjection x‖ = 0
    · rw [hpy0]
      exact mul_nonneg (div_nonneg (norm_nonneg _) (sub_pos.mpr hη1).le) (norm_nonneg x)
    · have hpy_pos : 0 < ‖Y.starProjection x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hpy0)
      have hu_bound : ‖u‖ ≤ ‖Y.starProjection x‖ / (1 - η) :=
        (le_div_iff₀ (sub_pos.mpr hη1)).mpr (by linarith)
      have hmul : ‖Y.starProjection x‖ * ‖Y.starProjection x‖ ≤
          ((η / (1 - η)) * ‖x‖) * ‖Y.starProjection x‖ := by
        calc ‖Y.starProjection x‖ * ‖Y.starProjection x‖ = ‖Y.starProjection x‖ ^ 2 := (sq _).symm
          _ ≤ η * ‖x‖ * ‖u‖ := hnorm_sq
          _ ≤ η * ‖x‖ * (‖Y.starProjection x‖ / (1 - η)) :=
              mul_le_mul_of_nonneg_left hu_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          _ = ((η / (1 - η)) * ‖x‖) * ‖Y.starProjection x‖ := by ring
      exact le_of_mul_le_mul_right hmul hpy_pos
  have hfrac : η / (1 - η) ≤ ε / (1 - ε) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hη1) (sub_pos.mpr hε1)]; nlinarith [hT.le]
  exact hη_bound.trans (mul_le_mul_of_nonneg_right hfrac (norm_nonneg x))

/-- When `ε < 1` and `T` is surjective, every `x ∈ Xᗮ` satisfies
`‖(1 - Y.starProjection) x‖ ≥ (1 - ε / (1 - ε)) * ‖x‖`. -/
theorem norm_one_sub_starProjection_target_ge_of_mem_orthogonal {X Y : Submodule ℝ H}
    [Y.HasOrthogonalProjection] {T : X →L[ℝ] Y}
    (hsurj : Function.Surjective T) {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) {x : H} (hx : x ∈ Xᗮ) :
    (1 - ε / (1 - ε)) * ‖x‖ ≤ ‖(1 - Y.starProjection) x‖ := by
  have hpy := norm_starProjection_target_le_of_mem_orthogonal hsurj hε1 hT hx
  change (1 - ε / (1 - ε)) * ‖x‖ ≤ ‖x - Y.starProjection x‖
  linarith [norm_sub_norm_le x (Y.starProjection x)]

/-- For `ε < 1 / 2`, surjective `T`, and `x ∈ Xᗮ` with `‖x‖ = 1`, the normalized orthogonal
projection `y := ‖(1 - Y.starProjection) x‖⁻¹ • (1 - Y.starProjection) x` lies in `Yᗮ`, has unit
norm `‖y‖ = 1`, and satisfies `‖x - y‖ ≤ 2 * ε / (1 - ε)`. -/
theorem unit_orthogonal_near_of_mem_orthogonal {X Y : Submodule ℝ H}
    [Y.HasOrthogonalProjection] {T : X →L[ℝ] Y}
    (hsurj : Function.Surjective T) {ε : ℝ} (hε2 : ε < 1 / 2)
    (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε) {x : H} (hx : x ∈ Xᗮ) (hx1 : ‖x‖ = 1) :
    let u := (1 - Y.starProjection) x
    let y := ‖u‖⁻¹ • u
    y ∈ Yᗮ ∧ ‖y‖ = 1 ∧ ‖x - y‖ ≤ 2 * ε / (1 - ε) := by
  intro u y
  have hε1 : ε < 1 := by linarith
  have hpy : ‖Y.starProjection x‖ ≤ ε / (1 - ε) := by
    simpa [hx1] using norm_starProjection_target_le_of_mem_orthogonal hsurj hε1 hT hx
  have hu_eq : u = x - Y.starProjection x := rfl
  have hu_ge : 1 - ε / (1 - ε) ≤ ‖u‖ := by
    change 1 - ε / (1 - ε) ≤ ‖(1 - Y.starProjection) x‖
    simpa [hx1] using norm_one_sub_starProjection_target_ge_of_mem_orthogonal hsurj hε1 hT hx
  have hpos_coeff : 0 < 1 - ε / (1 - ε) := by
    rw [sub_pos, div_lt_one (sub_pos.mpr hε1)]; linarith
  have hu_pos : 0 < ‖u‖ := hpos_coeff.trans_le hu_ge
  have hu_le : ‖u‖ ≤ 1 := by
    have hpyth := Y.norm_sq_eq_add_norm_sq_starProjection x
    rw [hx1, one_pow, Y.starProjection_orthogonal_val x] at hpyth
    have hsq : ‖u‖ ^ 2 ≤ 1 := by rw [hu_eq]; nlinarith [sq_nonneg ‖Y.starProjection x‖]
    nlinarith [norm_nonneg u]
  have hdist : ‖x - y‖ ≤ 2 * ε / (1 - ε) := by
    have hxy : x - y = Y.starProjection x + (1 - ‖u‖⁻¹) • u := by
      simp only [y, sub_smul, one_smul]; rw [hu_eq]; abel
    have hnorm_diff : ‖(1 - ‖u‖⁻¹) • u‖ = 1 - ‖u‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr ((one_le_inv₀ hu_pos).mpr hu_le)),
        sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]
    calc ‖x - y‖ = ‖Y.starProjection x + (1 - ‖u‖⁻¹) • u‖ := by rw [hxy]
      _ ≤ ‖Y.starProjection x‖ + ‖(1 - ‖u‖⁻¹) • u‖ := norm_add_le _ _
      _ = ‖Y.starProjection x‖ + (1 - ‖u‖) := by rw [hnorm_diff]
      _ ≤ 2 * ε / (1 - ε) := by
          linarith [show 2 * ε / (1 - ε) = ε / (1 - ε) + ε / (1 - ε) by ring]
  exact ⟨Yᗮ.smul_mem _ (by rw [hu_eq]; exact Y.sub_starProjection_mem_orthogonal x),
    norm_smul_inv_norm (norm_pos_iff.mp hu_pos), hdist⟩

/-- Given `δ > 0`, there exists `ε ∈ (0, 1)` such that for any subspaces `X, Y`, surjective
`T : X →L[ℝ] Y` with `‖Y.subtypeL.comp T - X.subtypeL‖ < ε`, and unit vector `x ∈ Xᗮ`, there
exists a unit vector `y ∈ Yᗮ` with `‖x - y‖ < δ`. -/
theorem exists_eps_orthogonal_unit_near {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ (X Y : Submodule ℝ H) [Y.HasOrthogonalProjection]
        (T : X →L[ℝ] Y), Function.Surjective T →
          ‖Y.subtypeL.comp T - X.subtypeL‖ < ε →
          ∀ x ∈ Xᗮ, ‖x‖ = 1 → ∃ y ∈ Yᗮ, ‖y‖ = 1 ∧ ‖x - y‖ < δ := by
  let ε : ℝ := min (1 / 3) (δ / (3 + δ))
  have hε : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε13 : ε ≤ 1 / 3 := min_le_left _ _
  have hε2 : ε < 1 / 2 := hε13.trans_lt (by norm_num)
  have hε1 : ε < 1 := hε13.trans_lt (by norm_num)
  refine ⟨ε, hε, hε1, fun X Y _ T hsurj hT x hx hx1 ↦ ?_⟩
  obtain ⟨hy_mem, hy_norm, hdist⟩ := unit_orthogonal_near_of_mem_orthogonal hsurj hε2 hT hx hx1
  refine ⟨_, hy_mem, hy_norm, hdist.trans_lt ((div_lt_iff₀ (sub_pos.mpr hε1)).mpr ?_)⟩
  have hmul : ε * (3 + δ) ≤ δ := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  nlinarith [hε]

end GeneralHilbert

private noncomputable def stdVec (n k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  if hk : k < n then EuclideanSpace.basisFun (Fin n) ℝ ⟨k, hk⟩ else 0

private lemma stdVec_of_lt {n k : ℕ} (hk : k < n) :
    stdVec n k = EuclideanSpace.basisFun (Fin n) ℝ ⟨k, hk⟩ :=
  dite_eq_left hk

private lemma stdVec_apply {n k : ℕ} (hk : k < n) (j : Fin n) :
    stdVec n k j = if (j : ℕ) = k then 1 else 0 := by
  rw [stdVec_of_lt hk, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp [Fin.ext_iff]

private lemma stdVec_norm {n k : ℕ} (hk : k < n) : ‖stdVec n k‖ = 1 := by
  rw [stdVec_of_lt hk]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨k, hk⟩

private lemma stdVec_inner {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ⟪stdVec n j, stdVec n k⟫_ℝ = if j = k then 1 else 0 := by
  rw [stdVec_of_lt hj, stdVec_of_lt hk,
    orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal]
  simp [Fin.ext_iff]

section CounterexamplesTheorem42

private noncomputable def scaleFromE0 (v : EuclideanSpace ℝ (Fin 2)) :
    Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2))) →L[ℝ]
      Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) :=
  let f : Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2))) →ₗ[ℝ]
      Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2))) :=
    { toFun := fun x ↦ (x.1 0) • ⟨v, Submodule.subset_span (Set.mem_singleton v)⟩
      map_add' := fun x y ↦ Subtype.ext <| by
        change (x.1 0 + y.1 0) • v = x.1 0 • v + y.1 0 • v
        exact add_smul _ _ v
      map_smul' := fun c x ↦ Subtype.ext <| by
        change (c * x.1 0) • v = c • (x.1 0 • v)
        exact mul_smul c (x.1 0) v }
  f.toContinuousLinearMap

private lemma scaleFromE0_surjective (v : EuclideanSpace ℝ (Fin 2)) :
    Function.Surjective (scaleFromE0 v) := by
  rintro ⟨y, hy⟩
  rw [Submodule.mem_span_singleton] at hy
  rcases hy with ⟨c, rfl⟩
  refine ⟨⟨c • stdVec 2 0, Submodule.smul_mem _ c (Submodule.subset_span rfl)⟩, Subtype.ext ?_⟩
  change ((c • stdVec 2 0) 0) • v = c • v
  simp [stdVec_apply]

private lemma mem_span_e2_zero_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2)))) :
    x = (x 0) • stdVec 2 0 := by
  rw [Submodule.mem_span_singleton] at hx
  rcases hx with ⟨c, rfl⟩
  have hc : (c • stdVec 2 0) 0 = c := by simp [stdVec_apply]
  rw [hc]

private lemma scaleFromE0_norm_le (v : EuclideanSpace ℝ (Fin 2)) :
    ‖(Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))).subtypeL.comp (scaleFromE0 v) -
        (Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2)))).subtypeL‖ ≤
      ‖v - stdVec 2 0‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hx_eq : x.1 = (x.1 0) • stdVec 2 0 := mem_span_e2_zero_eq x.2
  have hdiff : ((Submodule.span ℝ ({v} : Set _)).subtypeL.comp (scaleFromE0 v) -
      (Submodule.span ℝ ({stdVec 2 0} : Set _)).subtypeL) x = (x.1 0) • (v - stdVec 2 0) := by
    change ((scaleFromE0 v x : EuclideanSpace ℝ (Fin 2)) - x.1) = _
    rw [show (scaleFromE0 v x : EuclideanSpace ℝ (Fin 2)) = (x.1 0) • v from rfl]
    conv_lhs => rhs; rw [hx_eq]
    rw [← smul_sub]
  have hcoord_le : |x.1 0| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x.1 0
  rw [hdiff, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left hcoord_le (norm_nonneg _)

private lemma perturbationProj_scaleFromE0 {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v 0 ≠ 0)
    {ε : ℝ} (hε1 : ε < 1)
    (hT : ‖(Submodule.span ℝ ({v} : Set _)).subtypeL.comp (scaleFromE0 v) -
      (Submodule.span ℝ ({stdVec 2 0} : Set _)).subtypeL‖ < ε) :
    let X := Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2)))
    let Y := Submodule.span ℝ ({v} : Set (EuclideanSpace ℝ (Fin 2)))
    let Q := perturbationProj X Y (scaleFromE0 v) hε1 hT
    Q (stdVec 2 0) = (v 0)⁻¹ • v ∧ Q (stdVec 2 1) = 0 := by
  intro X Y Q
  let eS := perturbationEquiv X Y (scaleFromE0 v) hε1 hT
  have he0_mem : stdVec 2 0 ∈ X := Submodule.subset_span (Set.mem_singleton _)
  have he1_orth : stdVec 2 1 ∈ Xᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    rw [mem_span_e2_zero_eq hz, inner_smul_right, stdVec_inner (by omega) (by omega)]
    simp
  have heS_e0 : eS (stdVec 2 0) = v := by
    change (eS : _ →L[ℝ] _) (stdVec 2 0) = v
    rw [coe_perturbationEquiv, perturbationOp_apply,
      X.orthogonalProjectionOnto_mem_subspace_eq_self ⟨stdVec 2 0, he0_mem⟩,
      X.starProjection_eq_self_iff.mpr he0_mem, sub_self, add_zero]
    change (stdVec 2 0 0) • v = v
    simp [stdVec_apply]
  have heS_e1 : eS (stdVec 2 1) = stdVec 2 1 := by
    change (eS : _ →L[ℝ] _) (stdVec 2 1) = stdVec 2 1
    rw [coe_perturbationEquiv, perturbationOp_apply,
      X.orthogonalProjectionOnto_eq_zero_iff.mpr he1_orth, map_zero, Submodule.coe_zero,
      zero_add, X.starProjection_apply_eq_zero_iff.mpr he1_orth, sub_zero]
  have hSinv_e1 : eS.symm (stdVec 2 1) = stdVec 2 1 := eS.symm_apply_eq.mpr heS_e1.symm
  have hSinv_e0 : eS.symm (stdVec 2 0) = (v 0)⁻¹ • stdVec 2 0 - (v 1 / v 0) • stdVec 2 1 := by
    refine eS.symm_apply_eq.mpr ?_
    rw [map_sub, map_smul, map_smul, heS_e0, heS_e1]
    ext i; fin_cases i
    · simp [stdVec_apply, hv0]
    · simp [stdVec_apply]; field_simp [hv0]; ring
  refine ⟨?_, ?_⟩
  · change eS (X.starProjection (eS.symm (stdVec 2 0))) = (v 0)⁻¹ • v
    rw [hSinv_e0, map_sub, map_smul, map_smul, X.starProjection_eq_self_iff.mpr he0_mem,
      X.starProjection_apply_eq_zero_iff.mpr he1_orth, smul_zero, sub_zero, map_smul, heS_e0]
  · change eS (X.starProjection (eS.symm (stdVec 2 1))) = 0
    rw [hSinv_e1, X.starProjection_apply_eq_zero_iff.mpr he1_orth, map_zero]

/-- Without `Function.Surjective T`, `Q = S P S⁻¹` need not have range `Y`: taking
`X = span{e₀} ⊊ Y = ⊤` in `ℝ²` with `T` the inclusion gives
`‖Y.subtypeL.comp T - X.subtypeL‖ = 0 < ε`, yet `range Q = X ≠ Y`. -/
theorem counterexample_thm4_2_item3_not_surjective {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (T : X →L[ℝ] Y)
      (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε),
      LinearMap.range (perturbationProj X Y T hε1 hT).toLinearMap ≠ Y := by
  let X : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {stdVec 2 0}
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := ⊤
  let T : X →L[ℝ] Y :=
    { toFun := fun x ↦ ⟨x.1, trivial⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := Continuous.subtype_mk continuous_subtype_val _ }
  have hT_zero : Y.subtypeL.comp T - X.subtypeL = 0 := by ext x i; simp [T]
  have hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε := by simpa [hT_zero] using hε
  refine ⟨X, Y, T, hT, fun hrange ↦ ?_⟩
  have he1_mem : stdVec 2 1 ∈ LinearMap.range (perturbationProj X Y T hε1 hT).toLinearMap := by
    rw [hrange]; trivial
  obtain ⟨z, hz⟩ := he1_mem
  have hS : perturbationOp X Y T = 1 := by ext w i; simp [perturbationOp_apply, T]
  have hQ_le : perturbationProj X Y T hε1 hT z ∈ X := by
    simp only [ContinuousLinearMap.coe_coe, perturbationProj_apply] at hz ⊢
    change (perturbationEquiv X Y T hε1 hT : _ →L[ℝ] _)
      (X.starProjection ((perturbationEquiv X Y T hε1 hT).symm z)) ∈ X
    rw [coe_perturbationEquiv, hS]
    exact X.starProjection_apply_mem _
  change perturbationProj X Y T hε1 hT z = stdVec 2 1 at hz
  rw [hz] at hQ_le
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) (mem_span_e2_zero_eq hQ_le)
  simp [stdVec_apply] at h1

/-- Taking `X = span{e₀}`, `Y = span{e₀ + (1/4) e₁}`, and `ε = 1/2` in `ℝ²`, `T` is surjective
with `‖Y.subtypeL.comp T - X.subtypeL‖ = 1/4 < ε`, yet at `e₀ ∈ X` (`‖e₀‖ = 1`) we have
`‖Q e₀‖ > ε` and at `e₁ ∈ Xᗮ` (`‖e₁‖ = 1`) we have `Q e₁ = 0` and
`‖(1 - Q) e₁‖⁻¹ • (1 - Q) e₁ = e₁ ∉ Yᗮ`. -/
theorem counterexample_thm4_2_item5_and_item7_formula :
    ∃ (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (T : X →L[ℝ] Y)
      (_ : Function.Surjective T) (ε : ℝ) (hε1 : ε < 1)
      (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε), 0 < ε ∧
      let Q := perturbationProj X Y T hε1 hT
      (∃ x ∈ X, ‖x‖ = 1 ∧ ε < ‖Q x‖) ∧
        (∃ x ∈ Xᗮ, ‖x‖ = 1 ∧ ‖(1 - Q) x‖⁻¹ • (1 - Q) x ∉ Yᗮ) := by
  let v₁ : EuclideanSpace ℝ (Fin 2) := stdVec 2 0 + (1 / 4 : ℝ) • stdVec 2 1
  let X := Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2)))
  let Y := Submodule.span ℝ ({v₁} : Set (EuclideanSpace ℝ (Fin 2)))
  let T : X →L[ℝ] Y := scaleFromE0 v₁
  have hT_le : ‖Y.subtypeL.comp T - X.subtypeL‖ ≤ 1 / 4 := by
    refine (scaleFromE0_norm_le v₁).trans_eq ?_
    have hsub : v₁ - stdVec 2 0 = (1 / 4 : ℝ) • stdVec 2 1 := by simp [v₁]
    rw [hsub, norm_smul, Real.norm_eq_abs, stdVec_norm (by omega), mul_one,
      abs_of_pos (by norm_num)]
  have hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < 1 / 2 := hT_le.trans_lt (by norm_num)
  refine ⟨X, Y, T, scaleFromE0_surjective v₁, 1 / 2, by norm_num, hT, by norm_num, ?_⟩
  have hv0 : v₁ 0 = 1 := by simp [v₁, stdVec_apply]
  obtain ⟨hQ_e0, hQ_e1⟩ := perturbationProj_scaleFromE0 (hv0 ▸ one_ne_zero) (by norm_num) hT
  have he1_orth : stdVec 2 1 ∈ Xᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    rw [mem_span_e2_zero_eq hz, inner_smul_right, stdVec_inner (by omega) (by omega)]
    simp
  refine ⟨⟨stdVec 2 0, Submodule.subset_span rfl, stdVec_norm (by omega), ?_⟩,
    ⟨stdVec 2 1, he1_orth, stdVec_norm (by omega), ?_⟩⟩
  · change (1 / 2 : ℝ) < ‖perturbationProj X Y T (by norm_num) hT (stdVec 2 0)‖
    rw [hQ_e0, hv0, inv_one, one_smul]
    have hv1_sq : ‖v₁‖ ^ 2 = 17 / 16 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [v₁, stdVec_apply]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (norm_nonneg _)).mp (by rw [hv1_sq]; norm_num)
  · change ‖(1 - perturbationProj X Y T (by norm_num) hT) (stdVec 2 1)‖⁻¹ •
      (1 - perturbationProj X Y T (by norm_num) hT) (stdVec 2 1) ∉ Yᗮ
    have h1Q : (1 - perturbationProj X Y T (by norm_num) hT) (stdVec 2 1) = stdVec 2 1 := by
      rw [sub_apply, one_apply_eq_self, hQ_e1, sub_zero]
    rw [h1Q, stdVec_norm (by omega), inv_one, one_smul]
    intro hmem
    have h0 := (Submodule.mem_orthogonal' Y (stdVec 2 1)).mp hmem v₁ (Submodule.subset_span rfl)
    have hdot : ⟪stdVec 2 1, v₁⟫_ℝ = 1 / 4 := by
      rw [inner_add_right, inner_smul_right, stdVec_inner (by omega) (by omega),
        stdVec_inner (by omega) (by omega)]
      simp
    linarith

/-- Taking `X = span{e₀}`, `Y = span{(1/2) e₀ + (2/5) e₁}`, and `ε = 2/3` in `ℝ²`, `T` is
surjective with `‖Y.subtypeL.comp T - X.subtypeL‖ < 2/3`, yet `‖X.starProjection - Q‖ ≥ 4/5 > ε`. -/
theorem counterexample_thm4_2_norm_proj_diff_gt_eps :
    ∃ (X Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (T : X →L[ℝ] Y)
      (_ : Function.Surjective T) (ε : ℝ) (hε1 : ε < 1)
      (hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < ε), 0 < ε ∧
      ε < ‖X.starProjection - perturbationProj X Y T hε1 hT‖ := by
  let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • stdVec 2 0 + (2 / 5 : ℝ) • stdVec 2 1
  let X := Submodule.span ℝ ({stdVec 2 0} : Set (EuclideanSpace ℝ (Fin 2)))
  let Y := Submodule.span ℝ ({w} : Set (EuclideanSpace ℝ (Fin 2)))
  let T : X →L[ℝ] Y := scaleFromE0 w
  have hw_diff_sq : ‖w - stdVec 2 0‖ ^ 2 = 41 / 100 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [w, stdVec_apply]; norm_num
  have hT : ‖Y.subtypeL.comp T - X.subtypeL‖ < 2 / 3 := by
    refine (scaleFromE0_norm_le w).trans_lt ?_
    exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num)).mp (by rw [hw_diff_sq]; norm_num)
  refine ⟨X, Y, T, scaleFromE0_surjective w, 2 / 3, by norm_num, hT, by norm_num, ?_⟩
  have hw0 : w 0 = 1 / 2 := by simp [w, stdVec_apply]
  obtain ⟨hQ_e0, _⟩ := perturbationProj_scaleFromE0 (hw0 ▸ by norm_num) (by norm_num) hT
  have he0_mem : stdVec 2 0 ∈ X := Submodule.subset_span rfl
  have hPQ_e0 : (X.starProjection - perturbationProj X Y T (by norm_num) hT) (stdVec 2 0) =
      -(4 / 5 : ℝ) • stdVec 2 1 := by
    rw [sub_apply, X.starProjection_eq_self_iff.mpr he0_mem]
    change stdVec 2 0 - perturbationProj X Y T (by norm_num) hT (stdVec 2 0) = _
    rw [hQ_e0, hw0]
    ext i; fin_cases i
    · simp [w, stdVec_apply]
    · simp [w, stdVec_apply]; norm_num
  have hnorm_e0 :
      ‖(X.starProjection - perturbationProj X Y T (by norm_num) hT) (stdVec 2 0)‖ = 4 / 5 := by
    rw [hPQ_e0, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), stdVec_norm (by omega), mul_one]
  have hle_op : 4 / 5 ≤ ‖X.starProjection - perturbationProj X Y T (by norm_num) hT‖ := by
    have h := (X.starProjection - perturbationProj X Y T (by norm_num) hT).le_opNorm (stdVec 2 0)
    rwa [hnorm_e0, stdVec_norm (by omega), mul_one] at h
  exact lt_of_lt_of_le (by norm_num) hle_op

end CounterexamplesTheorem42

end PerturbationTheorem42

/-! ### Perturbation instability of non-norm-retrievable frames and non-density -/

section Theorem43AndNonDensity

/-- In `EuclideanSpace ℝ (Fin 3)` (`n = 3`, `m = 4 ≤ 2 * 3 - 2`), the frame
`x = ![e₀, e₁, e₀, e₀ + e₂]` fails `DoesNormRetrieval`, yet has arbitrarily close perturbations
`y_η = ![e₀, e₁, e₀ + η e₂, e₀ + e₂]` satisfying `DoesNormRetrieval y_η`. -/
theorem counterexample_thm4_3_literal :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    let x : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![b 0, b 1, b 0, b 0 + b 2]
    (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ x A B) ∧
      ¬ DoesNormRetrieval x ∧
      ∀ ε : ℝ, 0 < ε → ∃ y : Fin 4 → EuclideanSpace ℝ (Fin 3),
        (∑ i : Fin 4, ‖x i - y i‖) < ε ∧ DoesNormRetrieval y := by
  intro b x
  have hb_norm : ∀ i : Fin 3, ‖b i‖ = 1 := fun i ↦ b.orthonormal.1 i
  have hb_inner : ∀ i j : Fin 3, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  have hspan : Submodule.span ℝ (Set.range x) = ⊤ := by
    have hx0 : b 0 ∈ Submodule.span ℝ (Set.range x) := Submodule.subset_span ⟨0, by simp [x]⟩
    have hx1 : b 1 ∈ Submodule.span ℝ (Set.range x) := Submodule.subset_span ⟨1, by simp [x]⟩
    have hx3 : b 0 + b 2 ∈ Submodule.span ℝ (Set.range x) :=
      Submodule.subset_span ⟨3, by simp [x]⟩
    have hx2 : b 2 ∈ Submodule.span ℝ (Set.range x) := by
      simpa using Submodule.sub_mem _ hx3 hx0
    rw [eq_top_iff]
    intro v _
    rw [← b.sum_repr' v]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    fin_cases k
    · exact hx0
    · exact hx1
    · exact hx2
  refine ⟨exists_isHilbertFrame_of_span_eq_top hspan, ?_, ?_⟩
  · intro hnr
    have heq : ∀ i : Fin 4, |⟪b 0, x i⟫_ℝ| = |⟪b 0 - (2 : ℝ) • b 2, x i⟫_ℝ| := fun i ↦ by
      fin_cases i <;> simp [x, inner_sub_left, inner_smul_left, inner_add_right, hb_inner]
      norm_num
    have hnorm := (doesNormRetrieval_iff.mp hnr) (b 0) (b 0 - (2 : ℝ) • b 2) heq
    have hsq : ‖b 0‖ ^ 2 = ‖b 0 - (2 : ℝ) • b 2‖ ^ 2 := by rw [hnorm]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hb_norm 0, hb_norm 2,
      hb_inner 0 2] at hsq
    norm_num at hsq
  · intro ε hε
    let η : ℝ := min (ε / 2) (1 / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (by norm_num)
    have hη_lt_one : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hη_lt_eps : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    let y : Fin 4 → EuclideanSpace ℝ (Fin 3) := ![b 0, b 1, b 0 + η • b 2, b 0 + b 2]
    refine ⟨y, ?_, ?_⟩
    · have h2 : x 2 - y 2 = -(η • b 2) := by ext k; simp [x, y]
      have hsum : ∑ i : Fin 4, ‖x i - y i‖ = η := by
        rw [Fin.sum_univ_four, show x 0 - y 0 = 0 by simp [x, y],
          show x 1 - y 1 = 0 by simp [x, y], show x 3 - y 3 = 0 by simp [x, y],
          h2, norm_zero, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, hb_norm 2]
        ring
      rwa [hsum]
    · rw [doesNormRetrieval_iff]
      intro u v huv
      have hdot (w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) : ⟪w, b k⟫_ℝ = w k := by
        simp [b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right]
      have hy0 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, y 0⟫_ℝ = w 0 := by simp [y, hdot]
      have hy1 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, y 1⟫_ℝ = w 1 := by simp [y, hdot]
      have hy2 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, y 2⟫_ℝ = w 0 + η * w 2 := by
        simp [y, inner_add_right, inner_smul_right, hdot]
      have hy3 (w : EuclideanSpace ℝ (Fin 3)) : ⟪w, y 3⟫_ℝ = w 0 + w 2 := by
        simp [y, inner_add_right, hdot]
      have h0sq : u 0 ^ 2 = v 0 ^ 2 := by
        have h := congrArg (fun t : ℝ ↦ t ^ 2) (huv 0); rwa [hy0, hy0, sq_abs, sq_abs] at h
      have h1sq : u 1 ^ 2 = v 1 ^ 2 := by
        have h := congrArg (fun t : ℝ ↦ t ^ 2) (huv 1); rwa [hy1, hy1, sq_abs, sq_abs] at h
      have h2sq : (u 0 + η * u 2) ^ 2 = (v 0 + η * v 2) ^ 2 := by
        have h := congrArg (fun t : ℝ ↦ t ^ 2) (huv 2); rwa [hy2, hy2, sq_abs, sq_abs] at h
      have h3sq : (u 0 + u 2) ^ 2 = (v 0 + v 2) ^ 2 := by
        have h := congrArg (fun t : ℝ ↦ t ^ 2) (huv 3); rwa [hy3, hy3, sq_abs, sq_abs] at h
      have hcomb : (η ^ 2 - η) * u 2 ^ 2 = (η ^ 2 - η) * v 2 ^ 2 := by nlinarith
      have hu2sq : u 2 ^ 2 = v 2 ^ 2 :=
        mul_left_cancel₀ (by nlinarith [hη_pos, hη_lt_one]) hcomb
      have hnorm_sq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]; linarith
      exact (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp hnorm_sq

private lemma exists_surjective_perturbation_map {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [Fintype ι] (x : ι → H)
    (hli : LinearIndependent ℝ x) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ι → H),
      ∃ T : (Submodule.span ℝ (Set.range x)) →L[ℝ] (Submodule.span ℝ (Set.range y)),
        Function.Surjective T ∧
          ‖(Submodule.span ℝ (Set.range y)).subtypeL.comp T -
            (Submodule.span ℝ (Set.range x)).subtypeL‖ ≤ C * ∑ i : ι, ‖x i - y i‖ := by
  let X : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  let b : Module.Basis ι ℝ X := Module.Basis.span hli
  let C : ℝ := 1 + ∑ i : ι, ‖(b.coord i).toContinuousLinearMap‖
  have hC : 0 < C := by
    have hsum : 0 ≤ ∑ i : ι, ‖(b.coord i).toContinuousLinearMap‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  refine ⟨C, hC, fun y ↦ ?_⟩
  let Y : Submodule ℝ H := Submodule.span ℝ (Set.range y)
  let Tlin : X →ₗ[ℝ] Y :=
    b.constr ℝ fun i ↦ ⟨y i, Submodule.subset_span (Set.mem_range_self i)⟩
  let T : X →L[ℝ] Y := Tlin.toContinuousLinearMap
  have hT_surj : Function.Surjective T := by
    intro ⟨w, hw⟩
    induction hw using Submodule.span_induction with
    | mem _ h => rcases h with ⟨i, rfl⟩; exact ⟨b i, b.constr_basis ℝ _ i⟩
    | zero => exact ⟨0, map_zero T⟩
    | add _ _ _ _ ha hb =>
      rcases ha with ⟨ua, hua⟩; rcases hb with ⟨ub, hub⟩
      exact ⟨ua + ub, by rw [map_add, hua, hub]; rfl⟩
    | smul c _ _ ha =>
      rcases ha with ⟨ua, hua⟩; exact ⟨c • ua, by rw [map_smul, hua]; rfl⟩
  refine ⟨T, hT_surj, ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg hC.le (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)) fun z ↦ ?_⟩
  have hdiff_eq : (Y.subtypeL.comp T - X.subtypeL) z =
      ∑ i : ι, b.repr z i • (y i - x i) := by
    calc (Y.subtypeL.comp T - X.subtypeL) z
        = Y.subtypeL (T (∑ i : ι, b.repr z i • b i)) -
            X.subtypeL (∑ i : ι, b.repr z i • b i) := by rw [b.sum_repr z]; rfl
      _ = ∑ i : ι, b.repr z i • (Y.subtypeL (T (b i)) - X.subtypeL (b i)) := by
          simp only [map_sum, map_smul, Finset.sum_sub_distrib, smul_sub]
      _ = ∑ i : ι, b.repr z i • (y i - x i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [show (Y.subtypeL (T (b i)) : H) = y i from by
              change ((Tlin (b i) : Y) : H) = y i; rw [b.constr_basis ℝ _ i],
            show (X.subtypeL (b i) : H) = x i from by
              change ((b i : X) : H) = x i; rw [Module.Basis.span_apply]]
  rw [hdiff_eq]
  calc ‖∑ i : ι, b.repr z i • (y i - x i)‖
      ≤ ∑ i : ι, ‖b.repr z i • (y i - x i)‖ := norm_sum_le _ _
    _ = ∑ i : ι, |b.repr z i| * ‖x i - y i‖ :=
        Finset.sum_congr rfl fun i _ ↦ by rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
    _ ≤ ∑ i : ι, (C * ‖z‖) * ‖x i - y i‖ := by
        refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hcoord : |b.repr z i| ≤ ‖(b.coord i).toContinuousLinearMap‖ * ‖z‖ := by
          change ‖(b.coord i).toContinuousLinearMap z‖ ≤ _
          exact ContinuousLinearMap.le_opNorm _ z
        have hi : ‖(b.coord i).toContinuousLinearMap‖ ≤
            ∑ j : ι, ‖(b.coord j).toContinuousLinearMap‖ :=
          Finset.single_le_sum (f := fun j : ι ↦ ‖(b.coord j).toContinuousLinearMap‖)
            (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        exact hcoord.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg z))
    _ = (C * ∑ i : ι, ‖x i - y i‖) * ‖z‖ := by rw [← Finset.mul_sum]; ring

/-- If `x : Fin m → H` in a finite-dimensional real inner product space admits a partition
`(I, Iᶜ)` such that both `{x_i}_{i ∈ I}` and `{x_i}_{i ∈ Iᶜ}` are linearly independent and there
exist unit vectors `u ⊥ span{x_i}_{i ∈ I}`, `v ⊥ span{x_i}_{i ∈ Iᶜ}` with `⟪u, v⟫ ≠ 0`, then
every sufficiently small perturbation `y : Fin m → H` in `∑ i, ‖x i - y i‖` also fails norm
retrieval. -/
theorem exists_ball_not_doesNormRetrieval_of_linearIndependent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {m : ℕ} {x : Fin m → H} {I : Finset (Fin m)} {u v : H}
    (hu_orth : u ∈ (Submodule.span ℝ (x '' (I : Set (Fin m))))ᗮ) (hu1 : ‖u‖ = 1)
    (hv_orth : v ∈ (Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m))))ᗮ)
    (hv1 : ‖v‖ = 1) (huv : ⟪u, v⟫_ℝ ≠ 0)
    (hli₁ : LinearIndependent ℝ (fun i : I ↦ x i.1))
    (hli₂ : LinearIndependent ℝ (fun i : ↥(Iᶜ) ↦ x i.1)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin m → H, (∑ i : Fin m, ‖x i - y i‖) < ε → ¬ DoesNormRetrieval y := by
  have hrange (s : Finset (Fin m)) (f : Fin m → H) :
      f '' (s : Set (Fin m)) = Set.range (fun i : s ↦ f i.1) := by ext w; simp
  rw [hrange I x] at hu_orth
  rw [hrange (Iᶜ) x] at hv_orth
  obtain ⟨C₁, hC₁, hpert₁⟩ := exists_surjective_perturbation_map (fun i : I ↦ x i.1) hli₁
  obtain ⟨C₂, hC₂, hpert₂⟩ := exists_surjective_perturbation_map (fun i : ↥(Iᶜ) ↦ x i.1) hli₂
  let δ : ℝ := |⟪u, v⟫_ℝ| / 3
  obtain ⟨ε₀, hε₀, _, hnear⟩ :=
    exists_eps_orthogonal_unit_near (H := H) (δ := δ) (div_pos (abs_pos.mpr huv) (by norm_num))
  let C : ℝ := max C₁ C₂
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨ε₀ / C, div_pos hε₀ hC, fun y hy hnr ↦ ?_⟩
  obtain ⟨T₁, hT₁_surj, hT₁_norm⟩ := hpert₁ (fun i : I ↦ y i.1)
  obtain ⟨T₂, hT₂_surj, hT₂_norm⟩ := hpert₂ (fun i : ↥(Iᶜ) ↦ y i.1)
  have hsum_le (s : Finset (Fin m)) :
      ∑ i : s, ‖x i.1 - y i.1‖ ≤ ∑ i : Fin m, ‖x i - y i‖ := by
    rw [Finset.sum_coe_sort s fun i ↦ ‖x i - y i‖]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ norm_nonneg _
  have hT₁_lt : ‖(Submodule.span ℝ (Set.range (fun i : I ↦ y i.1))).subtypeL.comp T₁ -
      (Submodule.span ℝ (Set.range (fun i : I ↦ x i.1))).subtypeL‖ < ε₀ :=
    hT₁_norm.trans_lt <| (mul_le_mul (le_max_left _ _) (hsum_le I)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hC.le).trans_lt <| by
      simpa [mul_div_cancel₀ _ hC.ne'] using mul_lt_mul_of_pos_left hy hC
  have hT₂_lt : ‖(Submodule.span ℝ (Set.range (fun i : ↥(Iᶜ) ↦ y i.1))).subtypeL.comp T₂ -
      (Submodule.span ℝ (Set.range (fun i : ↥(Iᶜ) ↦ x i.1))).subtypeL‖ < ε₀ :=
    hT₂_norm.trans_lt <| (mul_le_mul (le_max_right _ _) (hsum_le (Iᶜ))
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hC.le).trans_lt <| by
      simpa [mul_div_cancel₀ _ hC.ne'] using mul_lt_mul_of_pos_left hy hC
  obtain ⟨z, hz_orth, hz1, huz⟩ := hnear _ _ T₁ hT₁_surj hT₁_lt u hu_orth hu1
  obtain ⟨w, hw_orth, hw1, hvw⟩ := hnear _ _ T₂ hT₂_surj hT₂_lt v hv_orth hv1
  rw [← hrange I y] at hz_orth
  rw [← hrange (Iᶜ) y, Finset.coe_compl] at hw_orth
  have hzw0 : ⟪z, w⟫_ℝ = 0 :=
    (doesNormRetrieval_iff_orthogonal y).mp hnr (I : Set (Fin m)) z hz_orth w hw_orth
  have hdiff : |⟪u, v⟫_ℝ| < 2 * δ := by
    have heq : ⟪u, v⟫_ℝ = ⟪u - z, v⟫_ℝ + ⟪z, v - w⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, hzw0]; ring
    calc |⟪u, v⟫_ℝ|
        ≤ |⟪u - z, v⟫_ℝ| + |⟪z, v - w⟫_ℝ| := by rw [heq]; exact abs_add_le _ _
      _ ≤ ‖u - z‖ * ‖v‖ + ‖z‖ * ‖v - w‖ :=
          add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ = ‖u - z‖ + ‖v - w‖ := by rw [hv1, hz1, mul_one, one_mul]
      _ < 2 * δ := by linarith
  linarith [show 2 * δ = 2 / 3 * |⟪u, v⟫_ℝ| by simp only [δ]; ring, abs_pos.mpr huv]

/-- For `m < n`, no `m`-element family in `EuclideanSpace ℝ (Fin n)` does norm retrieval. -/
theorem not_doesNormRetrieval_of_card_lt {n m : ℕ} (hmn : m < n)
    (x : Fin m → EuclideanSpace ℝ (Fin n)) : ¬ DoesNormRetrieval x := by
  intro hnr
  have hspan := span_eq_top_of_doesNormRetrieval hnr
  have hle : Module.finrank ℝ (Submodule.span ℝ (Set.range x)) ≤ m := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  rw [hspan, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hle
  omega

/-- For `1 ≤ n` and `m < n`, norm-retrievable families are not dense in
`Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem not_dense_doesNormRetrieval_of_lt {n m : ℕ} (hmn : m < n) :
    ¬ Dense {x : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval x} := by
  intro hd
  have hset : {x : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_doesNormRetrieval_of_card_lt hmn x
  rw [hset, dense_iff_closure_eq, closure_empty] at hd
  exact Set.empty_ne_univ hd

/-- Explicit `m`-element frame in `EuclideanSpace ℝ (Fin n)` witnessing non-density of norm
retrieval for `2 ≤ n` and `n ≤ m ≤ 2 * n - 2`. -/
noncomputable def nonDenseWitnessFrame (n m : ℕ) : Fin m → EuclideanSpace ℝ (Fin n) :=
  fun i ↦
    if h1 : (i : ℕ) < n - 1 then
      EuclideanSpace.basisFun (Fin n) ℝ ⟨i, h1.trans (Nat.sub_lt (by omega) one_pos)⟩
    else if (i : ℕ) = n - 1 then
      if hn : 0 < n then
        EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ +
          EuclideanSpace.basisFun (Fin n) ℝ ⟨n - 1, Nat.sub_lt hn one_pos⟩
      else 0
    else if h3 : (i : ℕ) - (n - 1) < n then
      EuclideanSpace.basisFun (Fin n) ℝ ⟨(i : ℕ) - (n - 1), h3⟩
    else 0

/-- Definitional equation for `nonDenseWitnessFrame`. -/
theorem nonDenseWitnessFrame_def (n m : ℕ) :
    nonDenseWitnessFrame n m = fun i : Fin m ↦
      if h1 : (i : ℕ) < n - 1 then
        EuclideanSpace.basisFun (Fin n) ℝ ⟨i, h1.trans (Nat.sub_lt (by omega) one_pos)⟩
      else if (i : ℕ) = n - 1 then
        if hn : 0 < n then
          EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ +
            EuclideanSpace.basisFun (Fin n) ℝ ⟨n - 1, Nat.sub_lt hn one_pos⟩
        else 0
      else if h3 : (i : ℕ) - (n - 1) < n then
        EuclideanSpace.basisFun (Fin n) ℝ ⟨(i : ℕ) - (n - 1), h3⟩
      else 0 := by rfl

/-- Pointwise evaluation of `nonDenseWitnessFrame`. -/
@[simp, grind =]
theorem nonDenseWitnessFrame_apply (n m : ℕ) (i : Fin m) :
    nonDenseWitnessFrame n m i =
      if h1 : (i : ℕ) < n - 1 then
        EuclideanSpace.basisFun (Fin n) ℝ ⟨i, h1.trans (Nat.sub_lt (by omega) one_pos)⟩
      else if (i : ℕ) = n - 1 then
        if hn : 0 < n then
          EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩ +
            EuclideanSpace.basisFun (Fin n) ℝ ⟨n - 1, Nat.sub_lt hn one_pos⟩
        else 0
      else if h3 : (i : ℕ) - (n - 1) < n then
        EuclideanSpace.basisFun (Fin n) ℝ ⟨(i : ℕ) - (n - 1), h3⟩
      else 0 := by rfl

private lemma nonDenseWitnessFrame_of_lt {n m : ℕ} {i : Fin m} (hi : (i : ℕ) < n - 1) :
    nonDenseWitnessFrame n m i = stdVec n i := by
  rw [nonDenseWitnessFrame_apply, dite_eq_left hi, stdVec_of_lt]

private lemma nonDenseWitnessFrame_of_eq {n m : ℕ} (hn : 2 ≤ n) {i : Fin m}
    (hi : (i : ℕ) = n - 1) :
    nonDenseWitnessFrame n m i = stdVec n 0 + stdVec n (n - 1) := by
  have h0n : 0 < n := by omega
  rw [nonDenseWitnessFrame_apply, dite_eq_right (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd hi h), dite_eq_left h0n, stdVec_of_lt h0n,
    stdVec_of_lt (Nat.sub_lt h0n one_pos)]

private lemma nonDenseWitnessFrame_of_gt {n m : ℕ} {i : Fin m} (hi : n - 1 < (i : ℕ))
    (hk : (i : ℕ) - (n - 1) < n) :
    nonDenseWitnessFrame n m i = stdVec n ((i : ℕ) - (n - 1)) := by
  rw [nonDenseWitnessFrame_apply, dite_eq_right (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega), dite_eq_left hk, stdVec_of_lt hk]

/-- When `2 ≤ n` and `n ≤ m`, `nonDenseWitnessFrame n m` spans `EuclideanSpace ℝ (Fin n)` and
hence is a Hilbert frame. -/
theorem exists_isHilbertFrame_nonDenseWitnessFrame {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ (nonDenseWitnessFrame n m) A B := by
  refine exists_isHilbertFrame_of_span_eq_top ?_
  have hmem_b (k : Fin n) :
      EuclideanSpace.basisFun (Fin n) ℝ k ∈
        Submodule.span ℝ (Set.range (nonDenseWitnessFrame n m)) := by
    by_cases hk : (k : ℕ) < n - 1
    · have hik : (k : ℕ) < m := k.isLt.trans_le hnm
      rw [← stdVec_of_lt k.isLt, ← nonDenseWitnessFrame_of_lt hk]
      exact Submodule.subset_span ⟨⟨k, hik⟩, rfl⟩
    · have hk_eq : (k : ℕ) = n - 1 := by omega
      have h0m : 0 < m := by omega
      have hnm1 : n - 1 < m := by omega
      have hx0 : stdVec n 0 ∈ Submodule.span ℝ (Set.range (nonDenseWitnessFrame n m)) := by
        rw [← nonDenseWitnessFrame_of_lt (i := ⟨0, h0m⟩) (by dsimp; omega)]
        exact Submodule.subset_span ⟨⟨0, h0m⟩, rfl⟩
      have hx_last : stdVec n 0 + stdVec n (n - 1) ∈
          Submodule.span ℝ (Set.range (nonDenseWitnessFrame n m)) := by
        rw [← nonDenseWitnessFrame_of_eq hn (i := ⟨n - 1, hnm1⟩) rfl]
        exact Submodule.subset_span ⟨⟨n - 1, hnm1⟩, rfl⟩
      have hdiff : stdVec n (n - 1) ∈
          Submodule.span ℝ (Set.range (nonDenseWitnessFrame n m)) := by
        simpa using Submodule.sub_mem _ hx_last hx0
      rwa [show EuclideanSpace.basisFun (Fin n) ℝ k = stdVec n (n - 1) by
        rw [stdVec_of_lt (by omega)]; congr 1; exact Fin.ext hk_eq]
  rw [eq_top_iff]
  intro v _
  rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v]
  exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (hmem_b k)

private lemma linearIndependent_of_biorthogonal {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite ι] {b v : ι → H}
    (hdiag : ∀ i, ⟪b i, v i⟫_ℝ ≠ 0) (hoff : ∀ i j, i ≠ j → ⟪b i, v j⟫_ℝ = 0) :
    LinearIndependent ℝ v := by
  cases nonempty_fintype ι
  refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
  have h0 := congrArg (fun w ↦ ⟪b i, w⟫_ℝ) hc
  rw [inner_sum, inner_zero_right] at h0
  have hsum : ∑ j, ⟪b i, c j • v j⟫_ℝ = c i * ⟪b i, v i⟫_ℝ := by
    rw [Finset.sum_eq_single i
      (fun j _ hji ↦ by rw [inner_smul_right, hoff i j hji.symm, mul_zero])
      (fun hi ↦ absurd (Finset.mem_univ i) hi), inner_smul_right]
  exact (mul_eq_zero.mp (hsum.symm.trans h0)).resolve_right (hdiag i)

/-- For `2 ≤ n` and `m ≤ 2 * n - 2`, `nonDenseWitnessFrame n m` has an open ball
disjoint from norm-retrievable families and therefore does not lie in
`closure {y | DoesNormRetrieval y}`. -/
theorem nonDenseWitnessFrame_mem_not_closure {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ 2 * n - 2) :
    (∃ ε : ℝ, 0 < ε ∧ ∀ y : Fin m → EuclideanSpace ℝ (Fin n),
      (∑ i : Fin m, ‖nonDenseWitnessFrame n m i - y i‖) < ε → ¬ DoesNormRetrieval y) ∧
    nonDenseWitnessFrame n m ∉
      closure {y : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval y} := by
  let x := nonDenseWitnessFrame n m
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ (i : ℕ) < n - 1
  let u : EuclideanSpace ℝ (Fin n) := stdVec n (n - 1)
  let v₀ : EuclideanSpace ℝ (Fin n) := stdVec n 0 - stdVec n (n - 1)
  let v : EuclideanSpace ℝ (Fin n) := (Real.sqrt 2)⁻¹ • v₀
  have h0n : 0 < n := by omega
  have hlast_n : n - 1 < n := by omega
  have hv0_norm : ‖v₀‖ = Real.sqrt 2 := by
    have hsq : ‖v₀‖ ^ 2 = 2 := by
      dsimp only [v₀]
      rw [norm_sub_sq_real, stdVec_norm h0n, stdVec_norm hlast_n,
        stdVec_inner h0n hlast_n, ite_eq_right_iff.mpr (fun h ↦ by omega)]
      norm_num
    rw [← Real.sqrt_sq (norm_nonneg v₀), hsq]
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hv1 : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs2), hv0_norm,
      inv_mul_cancel₀ hs2.ne']
  have huv : ⟪u, v⟫_ℝ ≠ 0 := by
    have hval : ⟪u, v⟫_ℝ = -(Real.sqrt 2)⁻¹ := by
      dsimp only [u, v, v₀]
      rw [inner_smul_right, inner_sub_right, stdVec_inner hlast_n h0n,
        ite_eq_right_iff.mpr (fun h ↦ by omega), stdVec_inner hlast_n hlast_n,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      ring
    rw [hval]; exact neg_ne_zero.mpr (inv_ne_zero hs2.ne')
  have hu_orth : u ∈ (Submodule.span ℝ (x '' (I : Set (Fin m))))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨i, hi, rfl⟩
      have hi_lt : (i : ℕ) < n - 1 := (Finset.mem_filter.mp hi).2
      rw [show x i = stdVec n i from nonDenseWitnessFrame_of_lt hi_lt]
      exact (stdVec_inner hlast_n (hi_lt.trans hlast_n)).trans
        (ite_eq_right_iff.mpr fun h ↦ by omega)
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]
  have hge_of_compl (i : Fin m) (hi : i ∈ Iᶜ) : n - 1 ≤ (i : ℕ) := by
    have := Finset.mem_compl.mp hi
    simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using this
  have hv_orth : v ∈ (Submodule.span ℝ (x '' ((Iᶜ : Finset (Fin m)) : Set (Fin m))))ᗮ := by
    rw [Submodule.mem_orthogonal']
    intro z hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨i, hi, rfl⟩
      have hi_ge := hge_of_compl i hi
      have hxi_orth : ⟪v₀, x i⟫_ℝ = 0 := by
        by_cases heq : (i : ℕ) = n - 1
        · rw [show x i = stdVec n 0 + stdVec n (n - 1) from nonDenseWitnessFrame_of_eq hn heq,
            inner_sub_left, inner_add_right, inner_add_right, stdVec_inner h0n h0n,
            stdVec_inner h0n hlast_n, stdVec_inner hlast_n h0n, stdVec_inner hlast_n hlast_n]
          simp [show (0 : ℕ) ≠ n - 1 by omega, show n - 1 ≠ 0 by omega]
        · have hk_n : (i : ℕ) - (n - 1) < n := by have := i.isLt; omega
          rw [show x i = stdVec n ((i : ℕ) - (n - 1)) from
            nonDenseWitnessFrame_of_gt (by omega) hk_n,
            inner_sub_left, stdVec_inner h0n hk_n, stdVec_inner hlast_n hk_n,
            ite_eq_right_iff.mpr (fun h ↦ by omega),
            ite_eq_right_iff.mpr (fun h ↦ by have := i.isLt; omega), sub_zero]
      change ⟪(Real.sqrt 2)⁻¹ • v₀, x i⟫_ℝ = 0
      rw [inner_smul_left, RCLike.conj_to_real, hxi_orth, mul_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [inner_add_right, ha, hb, add_zero]
    | smul _ _ _ ha => rw [inner_smul_right, ha, mul_zero]
  have hli₁ : LinearIndependent ℝ (fun i : I ↦ x i.1) := by
    refine linearIndependent_of_biorthogonal (b := fun i : I ↦ stdVec n i.1) (fun i ↦ ?_)
      (fun i j hij ↦ ?_)
    · have hi_lt : (i.1 : ℕ) < n - 1 := (Finset.mem_filter.mp i.2).2
      rw [show x i.1 = stdVec n i.1 from nonDenseWitnessFrame_of_lt hi_lt,
        stdVec_inner (hi_lt.trans hlast_n) (hi_lt.trans hlast_n), ite_eq_left_iff.mpr (by tauto)]
      exact one_ne_zero
    · have hi_lt : (i.1 : ℕ) < n - 1 := (Finset.mem_filter.mp i.2).2
      have hj_lt : (j.1 : ℕ) < n - 1 := (Finset.mem_filter.mp j.2).2
      rw [show x j.1 = stdVec n j.1 from nonDenseWitnessFrame_of_lt hj_lt,
        stdVec_inner (hi_lt.trans hlast_n) (hj_lt.trans hlast_n),
        ite_eq_right_iff.mpr fun eq ↦ absurd eq fun h ↦ hij (Subtype.ext (Fin.ext h))]
  have hli₂ : LinearIndependent ℝ (fun i : ↥(Iᶜ) ↦ x i.1) := by
    have hk_n (i : ↥(Iᶜ)) : (i.1 : ℕ) - (n - 1) < n := by
      have := i.1.isLt; have := hge_of_compl i.1 i.2; omega
    refine linearIndependent_of_biorthogonal (b := fun i : ↥(Iᶜ) ↦ stdVec n ((i.1 : ℕ) - (n - 1)))
      (fun i ↦ ?_) (fun i j hij ↦ ?_)
    · by_cases hi : (i.1 : ℕ) = n - 1
      · rw [show x i.1 = stdVec n 0 + stdVec n (n - 1) from nonDenseWitnessFrame_of_eq hn hi,
          hi, Nat.sub_self, inner_add_right, stdVec_inner h0n h0n, stdVec_inner h0n hlast_n]
        simp [show (0 : ℕ) ≠ n - 1 by omega]
      · have hgt : n - 1 < (i.1 : ℕ) := lt_of_le_of_ne (hge_of_compl i.1 i.2) (Ne.symm hi)
        rw [show x i.1 = stdVec n ((i.1 : ℕ) - (n - 1)) from
            nonDenseWitnessFrame_of_gt hgt (hk_n i),
          stdVec_inner (hk_n i) (hk_n i), ite_eq_left_iff.mpr (by tauto)]
        exact one_ne_zero
    · have hne : (i.1 : ℕ) - (n - 1) ≠ (j.1 : ℕ) - (n - 1) := by
        have := hge_of_compl i.1 i.2; have := hge_of_compl j.1 j.2
        exact fun eq ↦ hij (Subtype.ext (Fin.ext (by omega)))
      by_cases hj : (j.1 : ℕ) = n - 1
      · have hi1 : 0 < (i.1 : ℕ) - (n - 1) := by have := hge_of_compl i.1 i.2; omega
        rw [show x j.1 = stdVec n 0 + stdVec n (n - 1) from nonDenseWitnessFrame_of_eq hn hj,
          inner_add_right, stdVec_inner (hk_n i) h0n, stdVec_inner (hk_n i) hlast_n,
          ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by have := i.1.isLt; omega),
          add_zero]
      · have hgt : n - 1 < (j.1 : ℕ) := lt_of_le_of_ne (hge_of_compl j.1 j.2) (Ne.symm hj)
        rw [show x j.1 = stdVec n ((j.1 : ℕ) - (n - 1)) from
            nonDenseWitnessFrame_of_gt hgt (hk_n j),
          stdVec_inner (hk_n i) (hk_n j), ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  obtain ⟨ε, hε, hball⟩ := exists_ball_not_doesNormRetrieval_of_linearIndependent
    hu_orth (stdVec_norm hlast_n) hv_orth hv1 huv hli₁ hli₂
  refine ⟨⟨ε, hε, hball⟩, fun hcl ↦ ?_⟩
  let f : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ := fun y ↦ ∑ i : Fin m, ‖x i - y i‖
  have hopen : IsOpen {y : Fin m → EuclideanSpace ℝ (Fin n) | f y < ε} :=
    isOpen_lt (by fun_prop) continuous_const
  have hx_mem : x ∈ {y : Fin m → EuclideanSpace ℝ (Fin n) | f y < ε} := by
    simp only [f, Set.mem_ofPred_eq, sub_self, norm_zero, Finset.sum_const_zero]
    exact hε
  obtain ⟨y, hy_open, hy_nr⟩ := mem_closure_iff.mp hcl _ hopen hx_mem
  exact hball y hy_open hy_nr

/-- For `2 ≤ n` and `n ≤ m ≤ 2 * n - 2`, norm-retrievable families are neither dense in
`Fin m → EuclideanSpace ℝ (Fin n)` nor dense in the subspace of `m`-element Hilbert frames in
`EuclideanSpace ℝ (Fin n)`. -/
theorem not_dense_doesNormRetrieval_of_le {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hm : m ≤ 2 * n - 2) :
    ¬ Dense {y : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval y} ∧
      (∃ x : Fin m → EuclideanSpace ℝ (Fin n),
        (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ x A B) ∧
        x ∉ closure {y : Fin m → EuclideanSpace ℝ (Fin n) |
          DoesNormRetrieval y ∧ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B}) ∧
      ¬ Dense {y : {y : Fin m → EuclideanSpace ℝ (Fin n) //
        ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} | DoesNormRetrieval y.1} := by
  have hnot_cl := (nonDenseWitnessFrame_mem_not_closure hn hm).2
  have hframe := exists_isHilbertFrame_nonDenseWitnessFrame hn hnm
  refine ⟨fun hd ↦ hnot_cl (hd _), ⟨nonDenseWitnessFrame n m, hframe, fun hcl ↦ hnot_cl ?_⟩,
    fun hd ↦ hnot_cl ?_⟩
  · exact closure_mono (fun _ h ↦ And.left h) hcl
  · let x₀ : {y : Fin m → EuclideanSpace ℝ (Fin n) //
        ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} :=
      ⟨nonDenseWitnessFrame n m, hframe⟩
    have himg : Subtype.val '' closure {y : {y : Fin m → EuclideanSpace ℝ (Fin n) //
        ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} | DoesNormRetrieval y.1} ⊆
        closure (Subtype.val '' {y : {y : Fin m → EuclideanSpace ℝ (Fin n) //
          ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} | DoesNormRetrieval y.1}) :=
      image_closure_subset_closure_image continuous_subtype_val
    have hsub : Subtype.val '' {y : {y : Fin m → EuclideanSpace ℝ (Fin n) //
        ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} | DoesNormRetrieval y.1} ⊆
        {y : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval y} := by
      rintro _ ⟨⟨y, _⟩, hy, rfl⟩; exact hy
    exact closure_mono hsub (himg ⟨x₀, hd x₀, rfl⟩)

/-- For every `n ≥ 1` and `m ≤ 2 * n - 2`, norm-retrievable families (and norm-retrievable
frames) are not dense in `Fin m → EuclideanSpace ℝ (Fin n)`. -/
theorem not_dense_doesNormRetrieval_of_le_two_mul_sub_two {n m : ℕ} (hn : 1 ≤ n)
    (hm : m ≤ 2 * n - 2) :
    ¬ Dense {y : Fin m → EuclideanSpace ℝ (Fin n) | DoesNormRetrieval y} ∧
      ¬ Dense {y : Fin m → EuclideanSpace ℝ (Fin n) |
        DoesNormRetrieval y ∧ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℝ y A B} := by
  by_cases hmn : m < n
  · have hnd := not_dense_doesNormRetrieval_of_lt (n := n) (m := m) hmn
    exact ⟨hnd, fun hd ↦ hnd (hd.mono fun _ h ↦ And.left h)⟩
  · have hnm : n ≤ m := Nat.le_of_not_lt hmn
    have hres := (not_dense_doesNormRetrieval_of_le (by omega) hnm hm).1
    exact ⟨hres, fun hd ↦ hres (hd.mono fun _ h ↦ And.left h)⟩

end Theorem43AndNonDensity

end Papers.arxiv_2107_09606
