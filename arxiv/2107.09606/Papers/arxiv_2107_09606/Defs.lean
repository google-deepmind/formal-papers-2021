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

public import PaperLib.Analysis.EquiangularTightFrame.Spark
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Core Definitions for Phase and Norm Retrieval in Real Hilbert Spaces

Foundational definitions and basic invariance properties from F. Akrami, P. G. Casazza,
M. A. Hasankhani Fard, and A. Rahimi, *A note on phase (norm) retrievable Real Hilbert space
(fusion) frames* (`main.tex`, `arXiv:2107.09606v2`), verified under
standard Lean axioms on `Mathlib` and `InnerProductSpace.IsHilbertFrame` /
`InnerProductSpace.IsRieszBasis` / `Matrix.IsFullSpark` carriers.

## Main declarations

- Vector phase and norm retrieval (``):
  `DoesPhaseRetrieval`, `DoesNormRetrieval`, `DoesPhaseRetrieval.doesNormRetrieval`,
  `DoesPhaseRetrieval.smul`, `DoesNormRetrieval.smul`, `isHilbertFrame_smul_of_bounds`.
- Complement property (``,
  ``):
  `HasComplementProperty`, `hasComplementProperty_iff_span`.
- Finite-dimensional spark and full spark (``):
  `HasSparkVec`, `IsFullSparkVec`, `hasSparkVec_finrank_add_one_iff`, `isFullSparkVec_iff_span`,
  `isFullSparkVec_iff_matrixIsFullSpark`.
- Fusion frames and projection/subspace phase and norm retrieval (``,
  ``):
  `IsFusionFrame`, `IsTightFusionFrame`, `IsParsevalFusionFrame`, `ProjectionsDoPhaseRetrieval`,
  `ProjectionsDoNormRetrieval`, `SubspacesDoPhaseRetrieval`, `SubspacesDoNormRetrieval`.
- Infinite-dimensional full spark and finitely full spark (``,
  ``):
  `IsInfiniteFullSpark`, `coordSubspace`, `coordSubspace_def`, `IsFinitelyFullSpark`.

## Source correspondence

From `main.tex` (`arXiv:2107.09606v2`):
- Section 1 (``): ``, ``,
  ``, ``,
  ``, ``.
- Section 2 (``): ``,
  ``, Remark 2.4.
- Section 4: ``, ``,
  ``.

## Formalization Notes

None.
-/

public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace ENNReal NNReal lp

namespace Papers.arxiv_2107_09606

/-! ### Phase and norm retrieval by vectors -/

section VectorDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family of vectors `f : ι → H` in a real inner product space does **phase retrieval** if
whenever `|⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|` for all `i : ι`, we have `x = y` or `x = -y`. -/
def DoesPhaseRetrieval (f : ι → H) : Prop :=
  ∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → x = y ∨ x = -y

/-- Definitional equation for `DoesPhaseRetrieval`. -/
theorem doesPhaseRetrieval_def (f : ι → H) :
    DoesPhaseRetrieval f =
      (∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → x = y ∨ x = -y) := by rfl

/-- Characterization of `DoesPhaseRetrieval`. -/
@[simp, grind =]
theorem doesPhaseRetrieval_iff {f : ι → H} :
    DoesPhaseRetrieval f ↔
      ∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → x = y ∨ x = -y := by rfl

/-- A family of vectors `f : ι → H` in a real inner product space does **norm retrieval** if
whenever `|⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|` for all `i : ι`, we have `‖x‖ = ‖y‖`. -/
def DoesNormRetrieval (f : ι → H) : Prop :=
  ∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → ‖x‖ = ‖y‖

/-- Definitional equation for `DoesNormRetrieval`. -/
theorem doesNormRetrieval_def (f : ι → H) :
    DoesNormRetrieval f =
      (∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → ‖x‖ = ‖y‖) := by rfl

/-- Characterization of `DoesNormRetrieval`. -/
@[simp, grind =]
theorem doesNormRetrieval_iff {f : ι → H} :
    DoesNormRetrieval f ↔
      ∀ x y : H, (∀ i : ι, |⟪x, f i⟫_ℝ| = |⟪y, f i⟫_ℝ|) → ‖x‖ = ‖y‖ := by rfl

/-- Phase retrieval implies norm retrieval. -/
theorem DoesPhaseRetrieval.doesNormRetrieval {f : ι → H} (hf : DoesPhaseRetrieval f) :
    DoesNormRetrieval f := by
  intro x y hxy
  rcases hf x y hxy with rfl | rfl
  · rfl
  · exact norm_neg y

/-- Nonzero scalar rescaling preserves phase retrieval. -/
theorem DoesPhaseRetrieval.smul {f : ι → H} (hf : DoesPhaseRetrieval f) {a : ι → ℝ}
    (ha : ∀ i, a i ≠ 0) : DoesPhaseRetrieval (fun i ↦ a i • f i) := by
  intro x y hxy
  refine hf x y fun i ↦ ?_
  have hi := hxy i
  rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul] at hi
  exact mul_left_cancel₀ (abs_ne_zero.mpr (ha i)) hi

/-- Nonzero scalar rescaling preserves norm retrieval. -/
theorem DoesNormRetrieval.smul {f : ι → H} (hf : DoesNormRetrieval f) {a : ι → ℝ}
    (ha : ∀ i, a i ≠ 0) : DoesNormRetrieval (fun i ↦ a i • f i) := by
  intro x y hxy
  refine hf x y fun i ↦ ?_
  have hi := hxy i
  rw [inner_smul_right, inner_smul_right, abs_mul, abs_mul] at hi
  exact mul_left_cancel₀ (abs_ne_zero.mpr (ha i)) hi

/-- Uniformly bounded positive weights `0 < c ≤ a i ≤ C` preserve Hilbert frame bounds under
rescaling `i ↦ a i • f i`. -/
theorem isHilbertFrame_smul_of_bounds {f : ι → H} {a : ι → ℝ} {A B c C : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℝ f A B) (hc : 0 < c) (hcC : c ≤ C)
    (ha : ∀ i, c ≤ a i ∧ a i ≤ C) :
    InnerProductSpace.IsHilbertFrame ℝ (fun i ↦ a i • f i) (c ^ 2 * A) (C ^ 2 * B) := by
  obtain ⟨hA, hAB, hxf⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  have hC : 0 < C := hc.trans_le hcC
  refine InnerProductSpace.isHilbertFrame_iff.mpr ⟨mul_pos (sq_pos_of_pos hc) hA,
    mul_le_mul (sq_le_sq.mpr (by rw [abs_of_pos hc, abs_of_pos hC]; exact hcC))
      hAB hA.le (sq_nonneg C), fun x ↦ ?_⟩
  obtain ⟨hsum, hlow, hhigh⟩ := hxf x
  have hterm : ∀ i, ‖⟪a i • f i, x⟫_ℝ‖ ^ 2 = a i ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 := fun i ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, Real.norm_eq_abs, sq_abs, mul_pow,
      Real.norm_eq_abs, sq_abs]
  have hsum_a : Summable (fun i ↦ a i ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun i ↦ by positivity) (fun i ↦ ?_) (hsum.mul_left (C ^ 2))
    have hai0 : 0 ≤ a i := hc.le.trans (ha i).1
    have haiC : a i ^ 2 ≤ C ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_nonneg hai0, abs_of_pos hC]; exact (ha i).2)
    exact mul_le_mul_of_nonneg_right haiC (sq_nonneg _)
  have htsum_eq : (∑' i, ‖⟪a i • f i, x⟫_ℝ‖ ^ 2) = ∑' i, a i ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 :=
    tsum_congr hterm
  refine ⟨by rw [funext hterm]; exact hsum_a, ?_, ?_⟩
  · calc c ^ 2 * A * ‖x‖ ^ 2 = c ^ 2 * (A * ‖x‖ ^ 2) := by ring
      _ ≤ c ^ 2 * ∑' i, ‖⟪f i, x⟫_ℝ‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hlow (sq_nonneg c)
      _ = ∑' i, c ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 := (tsum_mul_left).symm
      _ ≤ ∑' i, a i ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 := by
        refine (hsum.mul_left (c ^ 2)).tsum_le_tsum (fun i ↦ ?_) hsum_a
        have hci : c ^ 2 ≤ a i ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_pos hc, abs_of_nonneg (hc.le.trans (ha i).1)]; exact (ha i).1)
        exact mul_le_mul_of_nonneg_right hci (sq_nonneg _)
      _ = ∑' i, ‖⟪a i • f i, x⟫_ℝ‖ ^ 2 := htsum_eq.symm
  · calc (∑' i, ‖⟪a i • f i, x⟫_ℝ‖ ^ 2) = ∑' i, a i ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 := htsum_eq
      _ ≤ ∑' i, C ^ 2 * ‖⟪f i, x⟫_ℝ‖ ^ 2 := by
        refine hsum_a.tsum_le_tsum (fun i ↦ ?_) (hsum.mul_left (C ^ 2))
        have hiC : a i ^ 2 ≤ C ^ 2 := sq_le_sq.mpr (by
          rw [abs_of_nonneg (hc.le.trans (ha i).1), abs_of_pos hC]; exact (ha i).2)
        exact mul_le_mul_of_nonneg_right hiC (sq_nonneg _)
      _ = C ^ 2 * ∑' i, ‖⟪f i, x⟫_ℝ‖ ^ 2 := tsum_mul_left
      _ ≤ C ^ 2 * (B * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_left hhigh (sq_nonneg C)
      _ = C ^ 2 * B * ‖x‖ ^ 2 := by ring

/-! ### Complement property -/

/-- A family of vectors `f : ι → H` has the **complement property** if for every subset `I : Set ι`,
either `span (f '' I)` or `span (f '' Iᶜ)` is dense in `H`. -/
def HasComplementProperty (f : ι → H) : Prop :=
  ∀ I : Set ι, (Submodule.span ℝ (f '' I)).topologicalClosure = ⊤ ∨
    (Submodule.span ℝ (f '' Iᶜ)).topologicalClosure = ⊤

/-- Definitional equation for `HasComplementProperty`. -/
theorem hasComplementProperty_def (f : ι → H) :
    HasComplementProperty f =
      (∀ I : Set ι, (Submodule.span ℝ (f '' I)).topologicalClosure = ⊤ ∨
        (Submodule.span ℝ (f '' Iᶜ)).topologicalClosure = ⊤) := by rfl

/-- Characterization of `HasComplementProperty`. -/
@[simp, grind =]
theorem hasComplementProperty_iff {f : ι → H} :
    HasComplementProperty f ↔
      ∀ I : Set ι, (Submodule.span ℝ (f '' I)).topologicalClosure = ⊤ ∨
        (Submodule.span ℝ (f '' Iᶜ)).topologicalClosure = ⊤ := by rfl

/-- In a finite-dimensional real inner product space, every subspace is closed, so the complement
property reduces to unclosed `Submodule.span`. -/
theorem hasComplementProperty_iff_span [FiniteDimensional ℝ H] {f : ι → H} :
    HasComplementProperty f ↔
      ∀ I : Set ι, Submodule.span ℝ (f '' I) = ⊤ ∨ Submodule.span ℝ (f '' Iᶜ) = ⊤ := by
  refine forall_congr' fun I ↦ ?_
  have h1 : (Submodule.span ℝ (f '' I)).topologicalClosure = Submodule.span ℝ (f '' I) :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  have h2 : (Submodule.span ℝ (f '' Iᶜ)).topologicalClosure = Submodule.span ℝ (f '' Iᶜ) :=
    (Submodule.isClosed_of_finiteDimensional _).submodule_topologicalClosure_eq
  rw [h1, h2]

/-! ### Finite-dimensional full spark -/

/-- A finite family `f : ι → H` in a real inner product space has **full spark** if `H` is
finite-dimensional, `finrank ℝ H ≤ Fintype.card ι`, and every subfamily of cardinality
`finrank ℝ H` is linearly independent. -/
def IsFullSparkVec [Fintype ι] (f : ι → H) : Prop :=
  FiniteDimensional ℝ H ∧ Module.finrank ℝ H ≤ Fintype.card ι ∧
    ∀ s : Finset ι, s.card = Module.finrank ℝ H → LinearIndependent ℝ (fun i : s ↦ f i.1)

/-- Definitional equation for `IsFullSparkVec`. -/
theorem isFullSparkVec_def [Fintype ι] (f : ι → H) :
    IsFullSparkVec f = (FiniteDimensional ℝ H ∧ Module.finrank ℝ H ≤ Fintype.card ι ∧
      ∀ s : Finset ι, s.card = Module.finrank ℝ H →
        LinearIndependent ℝ (fun i : s ↦ f i.1)) := by rfl

/-- Characterization of `IsFullSparkVec` in a finite-dimensional real inner product space. -/
@[simp, grind =]
theorem isFullSparkVec_iff [Fintype ι] [FiniteDimensional ℝ H] {f : ι → H} :
    IsFullSparkVec f ↔ Module.finrank ℝ H ≤ Fintype.card ι ∧
      ∀ s : Finset ι, s.card = Module.finrank ℝ H →
        LinearIndependent ℝ (fun i : s ↦ f i.1) :=
  ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨‹_›, h1, h2⟩⟩

/-- Full spark in a finite-dimensional space is equivalent to every `finrank`-element subfamily
spanning the whole space. -/
theorem isFullSparkVec_iff_span [Fintype ι] [FiniteDimensional ℝ H] {f : ι → H} :
    IsFullSparkVec f ↔ Module.finrank ℝ H ≤ Fintype.card ι ∧
      ∀ s : Finset ι, s.card = Module.finrank ℝ H →
        Submodule.span ℝ (f '' (s : Set ι)) = ⊤ := by
  rw [isFullSparkVec_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun s hs ↦ ?_
  have hrange : Set.range (fun i : s ↦ f i.1) = f '' (s : Set ι) := by
    ext x; simp
  have hcard : Fintype.card s = Module.finrank ℝ H := by rw [Fintype.card_coe, hs]
  refine ⟨fun hli ↦ ?_, fun htop ↦ ?_⟩
  · rw [← hrange]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, hcard]
  · rw [← hrange] at htop
    exact linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard

/-- A finite family `f : ι → H` in a real inner product space has **spark `k`** if `H` is
finite-dimensional, `finrank ℝ H ≤ Fintype.card ι`, `1 ≤ k`, and every `(k - 1)`-element subfamily
is linearly independent. -/
def HasSparkVec [Fintype ι] (f : ι → H) (k : ℕ) : Prop :=
  FiniteDimensional ℝ H ∧ Module.finrank ℝ H ≤ Fintype.card ι ∧ 1 ≤ k ∧
    ∀ s : Finset ι, s.card = k - 1 → LinearIndependent ℝ (fun i : s ↦ f i.1)

/-- Definitional equation for `HasSparkVec`. -/
theorem hasSparkVec_def [Fintype ι] (f : ι → H) (k : ℕ) :
    HasSparkVec f k = (FiniteDimensional ℝ H ∧ Module.finrank ℝ H ≤ Fintype.card ι ∧ 1 ≤ k ∧
      ∀ s : Finset ι, s.card = k - 1 → LinearIndependent ℝ (fun i : s ↦ f i.1)) := by rfl

/-- Characterization of `HasSparkVec` in a finite-dimensional real inner product space. -/
@[simp, grind =]
theorem hasSparkVec_iff [Fintype ι] [FiniteDimensional ℝ H] {f : ι → H} {k : ℕ} :
    HasSparkVec f k ↔ Module.finrank ℝ H ≤ Fintype.card ι ∧ 1 ≤ k ∧
      ∀ s : Finset ι, s.card = k - 1 → LinearIndependent ℝ (fun i : s ↦ f i.1) :=
  ⟨fun ⟨_, h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨‹_›, h1, h2, h3⟩⟩

/-- Having spark `finrank ℝ H + 1` agrees with `IsFullSparkVec`. -/
theorem hasSparkVec_finrank_add_one_iff [Fintype ι] {f : ι → H} :
    HasSparkVec f (Module.finrank ℝ H + 1) ↔ IsFullSparkVec f := by
  simp [HasSparkVec, IsFullSparkVec]

/-- When `n < m`, a family `f : Fin m → EuclideanSpace ℝ (Fin n)` has `IsFullSparkVec f` if and
only if its column matrix `Matrix.of fun i j ↦ f j i` has `Matrix.IsFullSpark`. -/
theorem isFullSparkVec_iff_matrixIsFullSpark {n m : ℕ} (hnm : n < m)
    (f : Fin m → EuclideanSpace ℝ (Fin n)) :
    IsFullSparkVec f ↔ Matrix.IsFullSpark (Matrix.of fun i j ↦ f j i) := by
  let Φ : Matrix (Fin n) (Fin m) ℝ := Matrix.of fun i j ↦ f j i
  have hcol : ∀ j : Fin m, Matrix.frameCol Φ j = f j := fun j ↦ by
    ext i; rw [Matrix.frameCol_apply]; rfl
  rw [isFullSparkVec_iff, Matrix.isFullSpark_iff_forall_card_le (by simpa using hnm)]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  refine ⟨fun ⟨_, hli⟩ S hS ↦ ?_, fun hdep ↦ ⟨hnm.le, fun s hs ↦ ?_⟩⟩
  · obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hnm.le)
    rw [Matrix.isLinearlyDependentSubfamily_iff, not_not]
    have hT := hli T hTcard
    have hT' : LinearIndependent ℝ (fun j : T ↦ Matrix.frameCol Φ j.1) := by
      convert hT using 2; exact hcol _
    exact hT'.comp (Set.inclusion hST) (Set.inclusion_injective hST)
  · have hS := hdep s hs.le
    rw [Matrix.isLinearlyDependentSubfamily_iff, not_not] at hS
    convert hS using 2; exact hcol _

end VectorDefs

/-! ### Fusion frames and projection/subspace retrieval -/

section FusionDefs

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A family `{(W i, v i)}_{i : ι}` of closed subspaces admitting orthogonal projections and
positive weights `v : ι → ℝ` is an `(A, B)`-**fusion frame** for `H` if `0 < A ≤ B` and
`A * ‖f‖ ^ 2 ≤ ∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2 ≤ B * ‖f‖ ^ 2` for all `f : H`. -/
def IsFusionFrame (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) (A B : ℝ) : Prop :=
  0 < A ∧ A ≤ B ∧ (∀ i, 0 < v i) ∧
    ∀ f : H, Summable (fun i ↦ v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
      (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2

/-- Definitional equation for `IsFusionFrame`. -/
theorem isFusionFrame_def (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) (A B : ℝ) :
    IsFusionFrame W v A B = (0 < A ∧ A ≤ B ∧ (∀ i, 0 < v i) ∧
      ∀ f : H, Summable (fun i ↦ v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2) := by rfl

/-- Characterization of `IsFusionFrame`. -/
@[simp, grind =]
theorem isFusionFrame_iff {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A B : ℝ} :
    IsFusionFrame W v A B ↔ 0 < A ∧ A ≤ B ∧ (∀ i, 0 < v i) ∧
      ∀ f : H, Summable (fun i ↦ v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        A * ‖f‖ ^ 2 ≤ (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ∧
        (∑' i, v i ^ 2 * ‖(W i).starProjection f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by rfl

/-- An `A`-**tight fusion frame** is an `(A, A)`-fusion frame. -/
def IsTightFusionFrame (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) (A : ℝ) : Prop :=
  IsFusionFrame W v A A

/-- Definitional equation for `IsTightFusionFrame`. -/
theorem isTightFusionFrame_def (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) (A : ℝ) :
    IsTightFusionFrame W v A = IsFusionFrame W v A A := by rfl

/-- Characterization of `IsTightFusionFrame`. -/
@[simp, grind =]
theorem isTightFusionFrame_iff {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} {A : ℝ} :
    IsTightFusionFrame W v A ↔ IsFusionFrame W v A A := by rfl

/-- A **Parseval fusion frame** is a `1`-tight fusion frame. -/
def IsParsevalFusionFrame (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) : Prop :=
  IsFusionFrame W v 1 1

/-- Definitional equation for `IsParsevalFusionFrame`. -/
theorem isParsevalFusionFrame_def (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection]
    (v : ι → ℝ) :
    IsParsevalFusionFrame W v = IsFusionFrame W v 1 1 := by rfl

/-- Characterization of `IsParsevalFusionFrame`. -/
@[simp, grind =]
theorem isParsevalFusionFrame_iff {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection]
    {v : ι → ℝ} :
    IsParsevalFusionFrame W v ↔ IsFusionFrame W v 1 1 := by rfl

/-- A family of operators `P : ι → H →L[ℝ] H` (in particular orthogonal projections) does
**phase retrieval** if `∀ i, ‖P i x‖ = ‖P i y‖` implies `x = y ∨ x = -y`. -/
def ProjectionsDoPhaseRetrieval (P : ι → H →L[ℝ] H) : Prop :=
  ∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → x = y ∨ x = -y

/-- Definitional equation for `ProjectionsDoPhaseRetrieval`. -/
theorem projectionsDoPhaseRetrieval_def (P : ι → H →L[ℝ] H) :
    ProjectionsDoPhaseRetrieval P =
      (∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → x = y ∨ x = -y) := by rfl

/-- Characterization of `ProjectionsDoPhaseRetrieval`. -/
@[simp, grind =]
theorem projectionsDoPhaseRetrieval_iff {P : ι → H →L[ℝ] H} :
    ProjectionsDoPhaseRetrieval P ↔
      ∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → x = y ∨ x = -y := by rfl

/-- A family of operators `P : ι → H →L[ℝ] H` (in particular orthogonal projections) does
**norm retrieval** if `∀ i, ‖P i x‖ = ‖P i y‖` implies `‖x‖ = ‖y‖`. -/
def ProjectionsDoNormRetrieval (P : ι → H →L[ℝ] H) : Prop :=
  ∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → ‖x‖ = ‖y‖

/-- Definitional equation for `ProjectionsDoNormRetrieval`. -/
theorem projectionsDoNormRetrieval_def (P : ι → H →L[ℝ] H) :
    ProjectionsDoNormRetrieval P =
      (∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → ‖x‖ = ‖y‖) := by rfl

/-- Characterization of `ProjectionsDoNormRetrieval`. -/
@[simp, grind =]
theorem projectionsDoNormRetrieval_iff {P : ι → H →L[ℝ] H} :
    ProjectionsDoNormRetrieval P ↔
      ∀ x y : H, (∀ i : ι, ‖P i x‖ = ‖P i y‖) → ‖x‖ = ‖y‖ := by rfl

/-- Projection phase retrieval implies projection norm retrieval. -/
theorem ProjectionsDoPhaseRetrieval.projectionsDoNormRetrieval {P : ι → H →L[ℝ] H}
    (hP : ProjectionsDoPhaseRetrieval P) : ProjectionsDoNormRetrieval P := by
  intro x y hxy
  rcases hP x y hxy with rfl | rfl
  · rfl
  · exact norm_neg y

/-- A family of subspaces `W : ι → Submodule ℝ H` does **phase retrieval** if their orthogonal
projections do phase retrieval (independent of any fusion-frame weights). -/
def SubspacesDoPhaseRetrieval (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] : Prop :=
  ProjectionsDoPhaseRetrieval fun i ↦ (W i).starProjection

/-- Definitional equation for `SubspacesDoPhaseRetrieval`. -/
theorem subspacesDoPhaseRetrieval_def (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoPhaseRetrieval W =
      ProjectionsDoPhaseRetrieval (fun i ↦ (W i).starProjection) := by rfl

/-- Characterization of `SubspacesDoPhaseRetrieval`. -/
@[simp, grind =]
theorem subspacesDoPhaseRetrieval_iff {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoPhaseRetrieval W ↔
      ∀ x y : H, (∀ i : ι, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
        x = y ∨ x = -y := by rfl

/-- A family of subspaces `W : ι → Submodule ℝ H` does **norm retrieval** if their orthogonal
projections do norm retrieval (independent of any fusion-frame weights). -/
def SubspacesDoNormRetrieval (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] : Prop :=
  ProjectionsDoNormRetrieval fun i ↦ (W i).starProjection

/-- Definitional equation for `SubspacesDoNormRetrieval`. -/
theorem subspacesDoNormRetrieval_def (W : ι → Submodule ℝ H) [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoNormRetrieval W =
      ProjectionsDoNormRetrieval (fun i ↦ (W i).starProjection) := by rfl

/-- Characterization of `SubspacesDoNormRetrieval`. -/
@[simp, grind =]
theorem subspacesDoNormRetrieval_iff {W : ι → Submodule ℝ H} [∀ i, (W i).HasOrthogonalProjection] :
    SubspacesDoNormRetrieval W ↔
      ∀ x y : H, (∀ i : ι, ‖(W i).starProjection x‖ = ‖(W i).starProjection y‖) →
        ‖x‖ = ‖y‖ := by rfl

/-- Subspace phase retrieval implies subspace norm retrieval. -/
theorem SubspacesDoPhaseRetrieval.subspacesDoNormRetrieval {W : ι → Submodule ℝ H}
    [∀ i, (W i).HasOrthogonalProjection] (hW : SubspacesDoPhaseRetrieval W) :
    SubspacesDoNormRetrieval W :=
  hW.projectionsDoNormRetrieval

end FusionDefs

/-! ### Infinite-dimensional full spark and finitely full spark -/

section InfiniteSparkDefs

/-- A sequence of vectors `f : ℕ → H` in a real inner product space is **full spark** if every
infinite subsequence has dense linear span in `H`. -/
def IsInfiniteFullSpark {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℕ → H) : Prop :=
  ∀ S : Set ℕ, S.Infinite → (Submodule.span ℝ (f '' S)).topologicalClosure = ⊤

/-- Definitional equation for `IsInfiniteFullSpark`. -/
theorem isInfiniteFullSpark_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : ℕ → H) :
    IsInfiniteFullSpark f =
      (∀ S : Set ℕ, S.Infinite → (Submodule.span ℝ (f '' S)).topologicalClosure = ⊤) := by rfl

/-- Characterization of `IsInfiniteFullSpark`. -/
@[simp, grind =]
theorem isInfiniteFullSpark_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {f : ℕ → H} :
    IsInfiniteFullSpark f ↔
      ∀ S : Set ℕ, S.Infinite → (Submodule.span ℝ (f '' S)).topologicalClosure = ⊤ := by rfl

/-- The finite-dimensional coordinate subspace `span {e_k : k ∈ I}` of `ℓ²(ℕ, ℝ)` supported on
`I : Finset ℕ`. -/
noncomputable def coordSubspace (I : Finset ℕ) : Submodule ℝ (lp (fun _ : ℕ ↦ ℝ) 2) :=
  Submodule.span ℝ ((fun k : ℕ ↦ lp.single 2 k (1 : ℝ)) '' (I : Set ℕ))

/-- Definitional equation for `coordSubspace`. -/
theorem coordSubspace_def (I : Finset ℕ) :
    coordSubspace I =
      Submodule.span ℝ ((fun k : ℕ ↦ lp.single 2 k (1 : ℝ)) '' (I : Set ℕ)) := by rfl

/-- Every finite coordinate subspace `coordSubspace I` is finite-dimensional. -/
instance instFiniteDimensionalCoordSubspace (I : Finset ℕ) :
    FiniteDimensional ℝ (coordSubspace I) :=
  FiniteDimensional.span_of_finite ℝ ((I.finite_toSet).image _)

/-- The basis vector `lp.single 2 k (1 : ℝ)` lies in `coordSubspace I` iff `k ∈ I`. -/
theorem lp_single_mem_coordSubspace_iff (I : Finset ℕ) (k : ℕ) :
    (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) ∈ coordSubspace I ↔ k ∈ I := by
  classical
  refine ⟨fun hmem ↦ ?_, fun hk ↦ Submodule.subset_span ⟨k, hk, rfl⟩⟩
  by_contra hnot
  have horth : ∀ w ∈ coordSubspace I,
      ⟪w, (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ = 0 := by
    intro w hw
    rw [coordSubspace_def] at hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨j, hj, rfl⟩
      have hne : j ≠ k := fun h ↦ hnot (h ▸ hj)
      rw [lp.inner_single_right]
      simp [hne]
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, RCLike.conj_to_real, hu, mul_zero]
  have hzero := horth _ hmem
  rw [lp.inner_single_right] at hzero
  simp at hzero

/-- `finrank ℝ (coordSubspace I) = I.card`. -/
theorem finrank_coordSubspace (I : Finset ℕ) :
    Module.finrank ℝ (coordSubspace I) = I.card := by
  rw [coordSubspace_def]
  have hrng : (fun k : ℕ ↦ (lp.single 2 k (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) '' (I : Set ℕ) =
      Set.range (fun k : I ↦ (lp.single 2 k.1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
    ext x; simp
  have horth : Orthonormal ℝ (fun k : I ↦ (lp.single 2 k.1 (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2)) := by
    refine ⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩
    · have h2 : (0 : ℝ≥0∞) < 2 := by norm_num
      rw [lp.norm_single h2]
      norm_num
    · dsimp only
      rw [lp.inner_single_right]
      have hne : k.1 ≠ j.1 := fun h ↦ hjk (Subtype.ext h.symm)
      simp [hne]
  rw [hrng, finrank_span_eq_card horth.linearIndependent, Fintype.card_coe]

/-- A sequence of vectors `f : ℕ → ℓ²(ℕ, ℝ)` is **finitely full spark** if for every finite
coordinate set `I : Finset ℕ`, every `I.card`-element subfamily of `{P_I f_k}_{k ∈ ℕ}` is
linearly independent. -/
def IsFinitelyFullSpark (f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) : Prop :=
  ∀ (I s : Finset ℕ), s.card = I.card →
    LinearIndependent ℝ (fun k : s ↦ (coordSubspace I).starProjection (f k.1))

/-- Definitional equation for `IsFinitelyFullSpark`. -/
theorem isFinitelyFullSpark_def (f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2) :
    IsFinitelyFullSpark f = (∀ (I s : Finset ℕ), s.card = I.card →
      LinearIndependent ℝ (fun k : s ↦ (coordSubspace I).starProjection (f k.1))) := by rfl

/-- Characterization of `IsFinitelyFullSpark`. -/
@[simp, grind =]
theorem isFinitelyFullSpark_iff {f : ℕ → lp (fun _ : ℕ ↦ ℝ) 2} :
    IsFinitelyFullSpark f ↔ ∀ (I s : Finset ℕ), s.card = I.card →
      LinearIndependent ℝ (fun k : s ↦ (coordSubspace I).starProjection (f k.1)) := by rfl

end InfiniteSparkDefs

end Papers.arxiv_2107_09606
