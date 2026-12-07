module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Der-Chen Chang, Ophir Frieder, Chi-Feng
   Hung, Hao-Ren Yao, "The Analysis from Nonlinear Distance Metric to Kernel-based Drug
   Prescription Prediction System", arXiv:2102.02446 (v2), https://arxiv.org/abs/2102.02446.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.ReproducingKernel.NevanlinnaPick
public import Papers.arxiv_2102_02446.PatientGraph

import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Graph Kernels and Reproducing Kernel Hilbert Spaces on Patient Graphs

Formalization in Lean with standard Lean axioms of the three-kernel patient graph architecture
for electronic health records: the vertex histogram kernel $K_{vh}$, the $h$-step
Weisfeiler--Lehman subtree kernel $K_{wl}^{(h)}$, and the temporal topological kernel $K_{tp}$,
together with their positive semidefinite pairwise Gram matrices and canonical reproducing kernel
Hilbert spaces.

## Main declarations

- **Vertex histogram kernel & RKHS**: `vertexCount`, `vertexHistogramVec`,
  `vertexHistogramKernel`, `vertexHistogramKernel_eq_sum_of_subset`, `vertexHistogramKernel_eq_sum`,
  `vertexHistogramKernel_eq_inner`, `vertexHistogramGramMatrix`,
  `posSemidef_vertexHistogramGramMatrix`, `vertexHistogramComplexKernel`, `vertexHistogramRKHS`,
  `vertexHistogramRKHS_kernel_apply`.
- **Weisfeiler--Lehman subtree kernel & RKHS**: `wlInLabels`, `wlOutLabels`, `wlInLabels_count`,
  `wlOutLabels_count`, `WLLabel`, `wlStepAux`, `wlIterate`, `weisfeilerLehmanKernel`,
  `weisfeilerLehmanGramMatrix`, `posSemidef_weisfeilerLehmanGramMatrix`,
  `weisfeilerLehmanComplexKernel`, `weisfeilerLehmanRKHS`, `weisfeilerLehmanRKHS_kernel_apply`.
- **Temporal topological kernel & RKHS**: `edgePairCount`, `edgePairTimeWeight`,
  `edgeLabelSupport`, `temporalTopologicalFeatureVec`, `temporalTopologicalKernel`,
  `temporalTopologicalKernel_eq_sum_of_subset`, `temporalTopologicalKernel_eq_inner`,
  `temporalTopologicalGramMatrix`, `posSemidef_temporalTopologicalGramMatrix`,
  `temporalTopologicalComplexKernel`, `temporalTopologicalRKHS`,
  `temporalTopologicalRKHS_kernel_apply`.
- **Concrete non-vacuity and distinguishing power**: `pos_graphKernels_augmented_ofEventTimes`,
  `pgDeg22`, `pgDeg31`, `wl_distinguishes_degree_partitions`.

## Source correspondence

From `main.tex` (`arXiv:2102.02446v2`), Sections 2.3 and 4
(`vertexHistogramKernel`, `weisfeilerLehmanKernel`, `temporalTopologicalKernel`, and their
associated pairwise Gram matrices and reproducing kernel Hilbert spaces).
-/

public section

open PaperLib
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2102_02446

/-! ### Vertex Histogram Kernel and RKHS -/

/-- Number of vertices in `pg` carrying event label `lbl`. -/
@[expose] def vertexCount {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl : Label) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ pg.event i = lbl).card

/-- Definitional equation for `vertexCount`. -/
theorem vertexCount_def {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl : Label) :
    vertexCount pg lbl = (Finset.univ.filter fun i : Fin n ↦ pg.event i = lbl).card := rfl

private lemma vertexCount_eq_zero_of_not_mem_image {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) {lbl : Label} (h : lbl ∉ Finset.univ.image pg.event) :
    vertexCount pg lbl = 0 := by
  rw [vertexCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hi
  exact h (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩)

/-- The sum of vertex label counts over a finite label alphabet equals `n`. -/
theorem sum_vertexCount {n : ℕ} {Label : Type*} [Fintype Label] [DecidableEq Label]
    (pg : PatientGraph n Label) : ∑ lbl : Label, vertexCount pg lbl = n := by
  simpa [vertexCount_def] using (Finset.card_eq_sum_card_fiberwise (f := pg.event)
    (s := Finset.univ) (t := Finset.univ) fun i _ ↦ Finset.mem_univ (pg.event i)).symm

/-- Vertex histogram feature vector of `pg` in `EuclideanSpace ℝ Label`. -/
@[expose] noncomputable def vertexHistogramVec {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) : EuclideanSpace ℝ Label :=
  (WithLp.equiv 2 (Label → ℝ)).symm fun lbl ↦ (vertexCount pg lbl : ℝ)

/-- Coordinate evaluation of `vertexHistogramVec`. -/
@[simp, grind =] theorem vertexHistogramVec_apply {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl : Label) :
    vertexHistogramVec pg lbl = (vertexCount pg lbl : ℝ) := rfl

private lemma posSemidef_scalarKernelMatrix_of_finReal {X ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ s, DecidableEq (α s)]
    (k : X → X → ℝ) (S : (s : ι) → X → Finset (α s)) (c : (s : ι) → X → α s → ℝ)
    (hk : ∀ p₁ p₂, k p₁ p₂ =
      ∑ s : ι, ∑ a ∈ S s p₁ ∩ S s p₂, c s p₁ a * c s p₂ a)
    (hk_symm : ∀ p₁ p₂, k p₁ p₂ = k p₂ p₁)
    (hc0 : ∀ s p a, a ∉ S s p → c s p a = 0) :
    (RKHS.scalarKernelMatrix fun p₁ p₂ : X ↦ (k p₁ p₂ : ℂ)).PosSemidef := by
  rw [RKHS.posSemidef_scalarKernelMatrix_iff]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext p₁ p₂
    simp [Matrix.conjTranspose_apply, Complex.conj_ofReal, hk_symm p₂ p₁]
  · let active (s : ι) : Finset (α s) := x.support.biUnion (S s)
    have hterm : ∀ p₁ ∈ x.support, ∀ p₂ ∈ x.support,
        (k p₁ p₂ : ℂ) = ∑ s : ι, ∑ a ∈ active s, (c s p₁ a : ℂ) * (c s p₂ a : ℂ) := by
      intro p₁ hp₁ p₂ hp₂
      rw [hk p₁ p₂]
      push_cast
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      refine Finset.sum_subset (Finset.inter_subset_left.trans
        (Finset.subset_biUnion_of_mem _ hp₁)) fun a _ ha ↦ ?_
      rw [Finset.mem_inter, not_and_or] at ha
      rcases ha with h1 | h2
      · simp [hc0 s p₁ a h1]
      · simp [hc0 s p₂ a h2]
    have hsum : (x.sum fun p₁ z₁ ↦ x.sum fun p₂ z₂ ↦
          star z₁ * (Matrix.of (fun u v : X ↦ (k u v : ℂ)) p₁ p₂) * z₂) =
        ((∑ s : ι, ∑ a ∈ active s,
          Complex.normSq (∑ p ∈ x.support, (c s p a : ℂ) * x p) : ℝ) : ℂ) := by
      simp only [Finsupp.sum, Matrix.of_apply]
      calc
        ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support, star (x p₁) * (k p₁ p₂ : ℂ) * x p₂
          = ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support, ∑ s : ι, ∑ a ∈ active s,
              (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) := by
            refine Finset.sum_congr rfl fun p₁ hp₁ ↦ Finset.sum_congr rfl fun p₂ hp₂ ↦ ?_
            rw [hterm p₁ hp₁ p₂ hp₂, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ p₁ ∈ x.support, ∑ s : ι, ∑ p₂ ∈ x.support, ∑ a ∈ active s,
              (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) := by
            refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
        _ = ∑ s : ι, ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support, ∑ a ∈ active s,
              (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) := Finset.sum_comm
        _ = ∑ s : ι, ∑ a ∈ active s,
              (∑ p₁ ∈ x.support, star (x p₁) * (c s p₁ a : ℂ)) *
                (∑ p₂ ∈ x.support, (c s p₂ a : ℂ) * x p₂) := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have hswap : (∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support, ∑ a ∈ active s,
                  (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂)) =
                ∑ a ∈ active s, ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support,
                  (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) := by
              calc
                ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support, ∑ a ∈ active s,
                    (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂)
                  = ∑ p₁ ∈ x.support, ∑ a ∈ active s, ∑ p₂ ∈ x.support,
                      (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) :=
                    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
                _ = ∑ a ∈ active s, ∑ p₁ ∈ x.support, ∑ p₂ ∈ x.support,
                      (star (x p₁) * (c s p₁ a : ℂ)) * ((c s p₂ a : ℂ) * x p₂) :=
                    Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_mul_sum]
        _ = ((∑ s : ι, ∑ a ∈ active s,
              Complex.normSq (∑ p ∈ x.support, (c s p a : ℂ) * x p) : ℝ) : ℂ) := by
            push_cast
            refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
            have hconj : (∑ p₁ ∈ x.support, star (x p₁) * (c s p₁ a : ℂ)) =
                starRingEnd ℂ (∑ p ∈ x.support, (c s p a : ℂ) * x p) := by
              simp only [map_sum, map_mul, Complex.conj_ofReal, Complex.star_def, mul_comm]
            rw [hconj, ← Complex.normSq_eq_conj_mul_self]
    rw [hsum, Complex.zero_le_real]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

private lemma posSemidef_scalarKernelMatrix_of_finCount {X ι : Type*} [Fintype ι]
    {α : ι → Type*} [∀ s, DecidableEq (α s)]
    (k : X → X → ℝ) (S : (s : ι) → X → Finset (α s)) (c : (s : ι) → X → α s → ℕ)
    (hk : ∀ p₁ p₂, k p₁ p₂ =
      ∑ s : ι, ∑ a ∈ S s p₁ ∩ S s p₂, (c s p₁ a : ℝ) * (c s p₂ a : ℝ))
    (hk_symm : ∀ p₁ p₂, k p₁ p₂ = k p₂ p₁)
    (hc0 : ∀ s p a, a ∉ S s p → c s p a = 0) :
    (RKHS.scalarKernelMatrix fun p₁ p₂ : X ↦ (k p₁ p₂ : ℂ)).PosSemidef :=
  posSemidef_scalarKernelMatrix_of_finReal k S (fun s p a ↦ (c s p a : ℝ)) hk hk_symm
    (fun s p a ha ↦ by simp [hc0 s p a ha])

section VertexHistogramBinary
variable {n₁ n₂ : ℕ} {Label : Type*} [DecidableEq Label]

/-- Vertex histogram kernel $K_{vh}(P_1, P_2)$ summed over common active event labels. -/
@[expose] noncomputable def vertexHistogramKernel
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) : ℝ :=
  ∑ lbl ∈ Finset.univ.image pg₁.event ∩ Finset.univ.image pg₂.event,
    (vertexCount pg₁ lbl : ℝ) * (vertexCount pg₂ lbl : ℝ)

/-- Definitional equation for `vertexHistogramKernel`. -/
theorem vertexHistogramKernel_def (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ =
      ∑ lbl ∈ Finset.univ.image pg₁.event ∩ Finset.univ.image pg₂.event,
        (vertexCount pg₁ lbl : ℝ) * (vertexCount pg₂ lbl : ℝ) := rfl

/-- Sum representation of `vertexHistogramKernel` over any finite superset `S` of common active
event labels. -/
theorem vertexHistogramKernel_eq_sum_of_subset
    {pg₁ : PatientGraph n₁ Label} {pg₂ : PatientGraph n₂ Label} {S : Finset Label}
    (hS : Finset.univ.image pg₁.event ∩ Finset.univ.image pg₂.event ⊆ S) :
    vertexHistogramKernel pg₁ pg₂ =
      ∑ lbl ∈ S, (vertexCount pg₁ lbl : ℝ) * (vertexCount pg₂ lbl : ℝ) := by
  rw [vertexHistogramKernel_def]
  refine Finset.sum_subset hS fun lbl _ hnot ↦ ?_
  rw [Finset.mem_inter, not_and_or] at hnot
  rcases hnot with h1 | h2
  · simp [vertexCount_eq_zero_of_not_mem_image pg₁ h1]
  · simp [vertexCount_eq_zero_of_not_mem_image pg₂ h2]

/-- Explicit full-alphabet label-sum expansion of `vertexHistogramKernel` when `Label` is finite. -/
theorem vertexHistogramKernel_eq_sum [Fintype Label]
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ =
      ∑ lbl : Label, (vertexCount pg₁ lbl : ℝ) * (vertexCount pg₂ lbl : ℝ) :=
  vertexHistogramKernel_eq_sum_of_subset (Finset.subset_univ _)

/-- Inner-product representation of `vertexHistogramKernel` in `EuclideanSpace ℝ Label` when
`Label` is finite. -/
theorem vertexHistogramKernel_eq_inner [Fintype Label]
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ = ⟪vertexHistogramVec pg₁, vertexHistogramVec pg₂⟫_ℝ := by
  rw [vertexHistogramKernel_eq_sum, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Symmetry of `vertexHistogramKernel`. -/
theorem vertexHistogramKernel_symm (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ = vertexHistogramKernel pg₂ pg₁ := by
  rw [vertexHistogramKernel_def, vertexHistogramKernel_def, Finset.inter_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Nonnegativity of `vertexHistogramKernel`. -/
theorem vertexHistogramKernel_nonneg (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    0 ≤ vertexHistogramKernel pg₁ pg₂ := by
  rw [vertexHistogramKernel_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Cauchy--Schwarz inequality for `vertexHistogramKernel`. -/
theorem vertexHistogramKernel_cauchy_schwarz
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ ^ 2 ≤
      vertexHistogramKernel pg₁ pg₁ * vertexHistogramKernel pg₂ pg₂ := by
  let S : Finset Label := Finset.univ.image pg₁.event ∪ Finset.univ.image pg₂.event
  rw [vertexHistogramKernel_eq_sum_of_subset (S := S)
        (Finset.inter_subset_left.trans Finset.subset_union_left),
      vertexHistogramKernel_eq_sum_of_subset (S := S)
        (Finset.inter_subset_left.trans Finset.subset_union_left),
      vertexHistogramKernel_eq_sum_of_subset (S := S)
        (Finset.inter_subset_left.trans Finset.subset_union_right)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S
    (fun lbl ↦ (vertexCount pg₁ lbl : ℝ)) (fun lbl ↦ (vertexCount pg₂ lbl : ℝ))
  simp only [sq] at hcs ⊢
  exact hcs
end VertexHistogramBinary

/-- Real `N × N` Gram matrix for `vertexHistogramKernel`. -/
@[expose] noncomputable def vertexHistogramGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label] (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ vertexHistogramKernel (pgs i).2 (pgs j).2

/-- The `N × N` vertex histogram Gram matrix is positive semidefinite. -/
theorem posSemidef_vertexHistogramGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label] (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) :
    (vertexHistogramGramMatrix pgs).PosSemidef := by
  let activeLabels : Finset Label :=
    Finset.univ.biUnion fun i ↦ Finset.univ.image (pgs i).2.event
  let feat : Fin N → EuclideanSpace ℝ activeLabels := fun i ↦
    (WithLp.equiv 2 (activeLabels → ℝ)).symm fun lbl ↦ (vertexCount (pgs i).2 lbl.1 : ℝ)
  have hgram : vertexHistogramGramMatrix pgs = Matrix.gram ℝ feat := by
    ext i j
    have hi : Finset.univ.image (pgs i).2.event ∩ Finset.univ.image (pgs j).2.event ⊆
        activeLabels :=
      Finset.inter_subset_left.trans
        (Finset.subset_biUnion_of_mem (fun k ↦ Finset.univ.image (pgs k).2.event)
          (Finset.mem_univ i))
    simp only [vertexHistogramGramMatrix, Matrix.of_apply,
      vertexHistogramKernel_eq_sum_of_subset hi, Matrix.gram_apply, PiLp.inner_apply, feat,
      WithLp.equiv_symm_apply, RCLike.inner_apply, conj_trivial]
    rw [← Finset.sum_coe_sort activeLabels]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hgram ▸ Matrix.posSemidef_gram ℝ _

/-- Complex-valued scalar vertex histogram kernel on patient graphs. -/
noncomputable def vertexHistogramComplexKernel (Label : Type*) [DecidableEq Label]
    (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) : ℂ := (vertexHistogramKernel p₁.2 p₂.2 : ℂ)

/-- Evaluation of `vertexHistogramComplexKernel` casts `vertexHistogramKernel` to `ℂ`. -/
@[simp] theorem vertexHistogramComplexKernel_apply (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    vertexHistogramComplexKernel Label p₁ p₂ = (vertexHistogramKernel p₁.2 p₂.2 : ℂ) := by rfl

/-- `Fact` instance witnessing positive semidefiniteness of the vertex histogram kernel matrix. -/
instance instFactPosSemidefVertexHistogram (Label : Type*) [DecidableEq Label] :
    Fact (RKHS.scalarKernelMatrix (vertexHistogramComplexKernel Label)).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix_of_finCount
    (fun p₁ p₂ : Σ n : ℕ, PatientGraph n Label ↦ vertexHistogramKernel p₁.2 p₂.2)
    (fun _ : Fin 1 ↦ fun p ↦ Finset.univ.image p.2.event)
    (fun _ p a ↦ vertexCount p.2 a)
    (fun p₁ p₂ ↦ by simp only [Fin.sum_univ_one, vertexHistogramKernel_def])
    (fun p₁ p₂ ↦ vertexHistogramKernel_symm p₁.2 p₂.2)
    (fun _ p a ha ↦ vertexCount_eq_zero_of_not_mem_image p.2 ha)⟩

/-- Reproducing kernel Hilbert space generated by the vertex histogram kernel. -/
noncomputable abbrev vertexHistogramRKHS (Label : Type*) [DecidableEq Label] :=
  RKHS.OfKernel (RKHS.scalarKernelMatrix (vertexHistogramComplexKernel Label))

/-- Reproducing kernel evaluation in `vertexHistogramRKHS` recovers `vertexHistogramKernel`. -/
theorem vertexHistogramRKHS_kernel_apply (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    RKHS.kernel (vertexHistogramRKHS Label) p₁ p₂ 1 = (vertexHistogramKernel p₁.2 p₂.2 : ℂ) := by
  simp [vertexHistogramRKHS, RKHS.OfKernel.kernel_ofKernel, RKHS.scalarKernelMatrix_apply_one]

/-! ### Weisfeiler--Lehman Subtree Kernel and RKHS -/

/-- Incoming neighbor label multiset of vertex `i` in `pg`. -/
noncomputable def wlInLabels {n : ℕ} {Label : Type*}
    (pg : PatientGraph n Label) (i : Fin n) : Multiset Label := by
  classical exact (Finset.univ.filter fun j : Fin n ↦ pg.adj.Adj j i).val.map pg.event

/-- Outgoing neighbor label multiset of vertex `i` in `pg`. -/
noncomputable def wlOutLabels {n : ℕ} {Label : Type*}
    (pg : PatientGraph n Label) (i : Fin n) : Multiset Label := by
  classical exact (Finset.univ.filter fun j : Fin n ↦ pg.adj.Adj i j).val.map pg.event

/-- Multiplicity of `lbl` in the incoming neighbor multiset `wlInLabels pg i`. -/
theorem wlInLabels_count {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (i : Fin n) (lbl : Label) :
    (wlInLabels pg i).count lbl =
      Nat.card {j : Fin n // pg.adj.Adj j i ∧ pg.event j = lbl} := by
  classical
  rw [wlInLabels, Multiset.count_map, ← Finset.filter_val, Finset.filter_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext j
  simp [eq_comm]

/-- Multiplicity of `lbl` in the outgoing neighbor multiset `wlOutLabels pg i`. -/
theorem wlOutLabels_count {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (i : Fin n) (lbl : Label) :
    (wlOutLabels pg i).count lbl =
      Nat.card {j : Fin n // pg.adj.Adj i j ∧ pg.event j = lbl} := by
  classical
  rw [wlOutLabels, Multiset.count_map, ← Finset.filter_val, Finset.filter_filter,
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1; ext j
  simp [eq_comm]

/-- Iterated Weisfeiler--Lehman label alphabet at refinement depth `s : ℕ`. -/
@[expose] def WLLabel (Label : Type*) : ℕ → Type _
  | 0 => Label
  | s + 1 => WLLabel Label s × Multiset (WLLabel Label s) × Multiset (WLLabel Label s)

/-- Canonical `DecidableEq` instance on `WLLabel Label s`. -/
instance instDecidableEqWLLabel (Label : Type*) [DecidableEq Label] :
    ∀ s : ℕ, DecidableEq (WLLabel Label s)
  | 0 => inferInstanceAs (DecidableEq Label)
  | s + 1 =>
    let _ := instDecidableEqWLLabel Label s
    inferInstanceAs (DecidableEq
      (WLLabel Label s × Multiset (WLLabel Label s) × Multiset (WLLabel Label s)))

/-- One Weisfeiler--Lehman relabeling step preserving edges and timestamps. -/
@[expose] noncomputable def wlStepAux {n : ℕ} {α : Type*}
    (pg : PatientGraph n α) : PatientGraph n (α × Multiset α × Multiset α) :=
  ⟨pg.adj, fun i ↦ (pg.event i, wlInLabels pg i, wlOutLabels pg i),
    pg.time, pg.time_le_of_adj, pg.acyclic⟩

/-- `h`-step iterated Weisfeiler--Lehman relabeling of `pg : PatientGraph n Label`. -/
@[expose] noncomputable def wlIterate {n : ℕ} {Label : Type*} :
    (h : ℕ) → PatientGraph n Label → PatientGraph n (WLLabel Label h)
  | 0, pg => pg
  | h + 1, pg => wlStepAux (wlIterate h pg)

/-- Base case `h = 0` of `wlIterate`. -/
@[simp, grind =] theorem wlIterate_zero {n : ℕ} {Label : Type*}
    (pg : PatientGraph n Label) : wlIterate 0 pg = pg := rfl

/-- Inductive step `h + 1` of `wlIterate`. -/
@[simp, grind =] theorem wlIterate_succ {n : ℕ} {Label : Type*}
    (h : ℕ) (pg : PatientGraph n Label) : wlIterate (h + 1) pg = wlStepAux (wlIterate h pg) := rfl

section WLBinary
variable {n₁ n₂ : ℕ} {Label : Type*} [DecidableEq Label]

/-- Weisfeiler--Lehman subtree kernel $K_{wl}^{(h)}(P_1, P_2)$ across depths `0, ..., h`. -/
@[expose] noncomputable def weisfeilerLehmanKernel
    (h : ℕ) (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) : ℝ :=
  ∑ s : Fin (h + 1), vertexHistogramKernel (wlIterate s.1 pg₁) (wlIterate s.1 pg₂)

/-- Definitional equation for `weisfeilerLehmanKernel`. -/
theorem weisfeilerLehmanKernel_def
    (h : ℕ) (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    weisfeilerLehmanKernel h pg₁ pg₂ =
      ∑ s : Fin (h + 1), vertexHistogramKernel (wlIterate s.1 pg₁) (wlIterate s.1 pg₂) := rfl

/-- At depth `h = 0`, `weisfeilerLehmanKernel` coincides with `vertexHistogramKernel`. -/
@[simp, grind =] theorem weisfeilerLehmanKernel_zero
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    weisfeilerLehmanKernel 0 pg₁ pg₂ = vertexHistogramKernel pg₁ pg₂ := by
  rw [weisfeilerLehmanKernel_def, Fin.sum_univ_one]; rfl

/-- Depth recurrence for `weisfeilerLehmanKernel`. -/
theorem weisfeilerLehmanKernel_succ
    (h : ℕ) (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    weisfeilerLehmanKernel (h + 1) pg₁ pg₂ = weisfeilerLehmanKernel h pg₁ pg₂ +
      vertexHistogramKernel (wlIterate (h + 1) pg₁) (wlIterate (h + 1) pg₂) := by
  rw [weisfeilerLehmanKernel_def, Fin.sum_univ_castSucc]; rfl

/-- Symmetry of `weisfeilerLehmanKernel`. -/
theorem weisfeilerLehmanKernel_symm
    (h : ℕ) (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    weisfeilerLehmanKernel h pg₁ pg₂ = weisfeilerLehmanKernel h pg₂ pg₁ := by
  simp only [weisfeilerLehmanKernel_def, vertexHistogramKernel_symm]

/-- Nonnegativity of `weisfeilerLehmanKernel`. -/
theorem weisfeilerLehmanKernel_nonneg
    (h : ℕ) (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    0 ≤ weisfeilerLehmanKernel h pg₁ pg₂ := by
  rw [weisfeilerLehmanKernel_def]
  exact Finset.sum_nonneg fun _ _ ↦ vertexHistogramKernel_nonneg _ _

/-- Monotonicity of `weisfeilerLehmanKernel` in the refinement depth `h`. -/
theorem weisfeilerLehmanKernel_mono {h₁ h₂ : ℕ} (hh : h₁ ≤ h₂)
    (pg₁ : PatientGraph n₁ Label) (pg₂ : PatientGraph n₂ Label) :
    weisfeilerLehmanKernel h₁ pg₁ pg₂ ≤ weisfeilerLehmanKernel h₂ pg₁ pg₂ := by
  let f : ℕ → ℝ := fun k ↦ vertexHistogramKernel (wlIterate k pg₁) (wlIterate k pg₂)
  rw [weisfeilerLehmanKernel_def, weisfeilerLehmanKernel_def,
    Fin.sum_univ_eq_sum_range f (h₁ + 1), Fin.sum_univ_eq_sum_range f (h₂ + 1)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hh))
    fun _ _ _ ↦ vertexHistogramKernel_nonneg _ _
end WLBinary

/-- Real `N × N` Gram matrix for the `h`-step Weisfeiler--Lehman subtree kernel. -/
@[expose] noncomputable def weisfeilerLehmanGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label]
    (h : ℕ) (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ weisfeilerLehmanKernel h (pgs i).2 (pgs j).2

/-- The `N × N` Weisfeiler--Lehman Gram matrix is positive semidefinite for every depth `h`. -/
theorem posSemidef_weisfeilerLehmanGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label] (h : ℕ) (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) :
    (weisfeilerLehmanGramMatrix h pgs).PosSemidef := by
  let activeLabels (s : Fin (h + 1)) : Finset (WLLabel Label s.1) :=
    Finset.univ.biUnion fun i ↦ Finset.univ.image (wlIterate s.1 (pgs i).2).event
  let feat : Fin N → PiLp 2 (fun s : Fin (h + 1) ↦ EuclideanSpace ℝ (activeLabels s)) :=
    fun i ↦ (WithLp.equiv 2 _).symm fun s ↦
      (WithLp.equiv 2 (activeLabels s → ℝ)).symm fun lbl ↦
        (vertexCount (wlIterate s.1 (pgs i).2) lbl.1 : ℝ)
  have hgram : weisfeilerLehmanGramMatrix h pgs = Matrix.gram ℝ feat := by
    ext i j
    simp only [weisfeilerLehmanGramMatrix, Matrix.of_apply, weisfeilerLehmanKernel_def,
      Matrix.gram_apply, PiLp.inner_apply, feat, WithLp.equiv_symm_apply, RCLike.inner_apply,
      conj_trivial]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hs : Finset.univ.image (wlIterate s.1 (pgs i).2).event ∩
        Finset.univ.image (wlIterate s.1 (pgs j).2).event ⊆ activeLabels s :=
      Finset.inter_subset_left.trans
        (Finset.subset_biUnion_of_mem (fun k ↦ Finset.univ.image (wlIterate s.1 (pgs k).2).event)
          (Finset.mem_univ i))
    rw [vertexHistogramKernel_eq_sum_of_subset hs, ← Finset.sum_coe_sort (activeLabels s)]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hgram ▸ Matrix.posSemidef_gram ℝ _

/-- Complex-valued scalar Weisfeiler--Lehman kernel on patient graphs. -/
noncomputable def weisfeilerLehmanComplexKernel (h : ℕ) (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) : ℂ :=
  (weisfeilerLehmanKernel h p₁.2 p₂.2 : ℂ)

/-- Evaluation of `weisfeilerLehmanComplexKernel` casts `weisfeilerLehmanKernel` to `ℂ`. -/
@[simp] theorem weisfeilerLehmanComplexKernel_apply (h : ℕ) (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    weisfeilerLehmanComplexKernel h Label p₁ p₂ = (weisfeilerLehmanKernel h p₁.2 p₂.2 : ℂ) := by
  rfl

/-- `Fact` instance witnessing positive semidefiniteness of the Weisfeiler--Lehman kernel. -/
instance instFactPosSemidefWeisfeilerLehman (h : ℕ) (Label : Type*)
    [DecidableEq Label] :
    Fact (RKHS.scalarKernelMatrix (weisfeilerLehmanComplexKernel h Label)).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix_of_finCount
    (fun p₁ p₂ : Σ n : ℕ, PatientGraph n Label ↦ weisfeilerLehmanKernel h p₁.2 p₂.2)
    (fun s : Fin (h + 1) ↦ fun p ↦ Finset.univ.image (wlIterate s.1 p.2).event)
    (fun s p a ↦ vertexCount (wlIterate s.1 p.2) a)
    (fun p₁ p₂ ↦ by simp only [weisfeilerLehmanKernel_def, vertexHistogramKernel_def])
    (fun p₁ p₂ ↦ weisfeilerLehmanKernel_symm h p₁.2 p₂.2)
    (fun _ p a ha ↦ vertexCount_eq_zero_of_not_mem_image _ ha)⟩

/-- Reproducing kernel Hilbert space generated by the `h`-step Weisfeiler--Lehman kernel. -/
noncomputable abbrev weisfeilerLehmanRKHS (h : ℕ) (Label : Type*)
    [DecidableEq Label] :=
  RKHS.OfKernel (RKHS.scalarKernelMatrix (weisfeilerLehmanComplexKernel h Label))

/-- Reproducing kernel evaluation in `weisfeilerLehmanRKHS` recovers `weisfeilerLehmanKernel`. -/
theorem weisfeilerLehmanRKHS_kernel_apply (h : ℕ) (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    RKHS.kernel (weisfeilerLehmanRKHS h Label) p₁ p₂ 1 =
      (weisfeilerLehmanKernel h p₁.2 p₂.2 : ℂ) := by
  simp [weisfeilerLehmanRKHS, RKHS.OfKernel.kernel_ofKernel, RKHS.scalarKernelMatrix_apply_one]

/-! ### Temporal Topological Kernel and RKHS -/

/-- Count of directed edges `(i, j)` in `pg` whose endpoints carry labels `lbl₁` and `lbl₂`. -/
noncomputable def edgePairCount {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl₁ lbl₂ : Label) : ℕ := by
  classical
  exact (Finset.univ.filter fun e : Fin n × Fin n ↦
    pg.adj.Adj e.1 e.2 ∧ pg.event e.1 = lbl₁ ∧ pg.event e.2 = lbl₂).card

/-- Accumulated temporal edge weight over directed edges with endpoint labels `lbl₁`, `lbl₂`. -/
noncomputable def edgePairTimeWeight {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl₁ lbl₂ : Label) : ℝ := by
  classical
  exact ∑ e ∈ Finset.univ.filter (fun e : Fin n × Fin n ↦
    pg.adj.Adj e.1 e.2 ∧ pg.event e.1 = lbl₁ ∧ pg.event e.2 = lbl₂), pg.edgeWeight e.1 e.2

/-- `edgePairTimeWeight` is nonnegative because every directed edge has nonnegative weight. -/
theorem edgePairTimeWeight_nonneg {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) (lbl₁ lbl₂ : Label) : 0 ≤ edgePairTimeWeight pg lbl₁ lbl₂ := by
  classical
  rw [edgePairTimeWeight]
  refine Finset.sum_nonneg fun e he ↦ ?_
  rw [Finset.mem_filter] at he; exact pg.edgeWeight_nonneg he.2.1

/-- Finite set of active directed endpoint label pairs `(pg.event i, pg.event j)` appearing
along edges of `pg`. -/
@[expose] noncomputable def edgeLabelSupport {n : ℕ} {Label : Type*} [DecidableEq Label]
    (pg : PatientGraph n Label) : Finset (Label × Label) := by
  classical
  exact (Finset.univ.filter fun e : Fin n × Fin n ↦ pg.adj.Adj e.1 e.2).image
    fun e ↦ (pg.event e.1, pg.event e.2)

private lemma edgePairCount_eq_zero_of_not_mem_edgeLabelSupport {n : ℕ} {Label : Type*}
    [DecidableEq Label] (pg : PatientGraph n Label) {p : Label × Label}
    (hp : p ∉ edgeLabelSupport pg) : edgePairCount pg p.1 p.2 = 0 := by
  classical
  rw [edgePairCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro e _ h
  apply hp
  rw [edgeLabelSupport, Finset.mem_image]
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Prod.ext h.2.1 h.2.2⟩

private lemma edgePairTimeWeight_eq_zero_of_not_mem_edgeLabelSupport {n : ℕ} {Label : Type*}
    [DecidableEq Label] (pg : PatientGraph n Label) {p : Label × Label}
    (hp : p ∉ edgeLabelSupport pg) : edgePairTimeWeight pg p.1 p.2 = 0 := by
  classical
  rw [edgePairTimeWeight, Finset.sum_eq_zero]
  intro e he
  rw [Finset.mem_filter] at he
  exfalso
  apply hp
  rw [edgeLabelSupport, Finset.mem_image]
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2.1⟩, Prod.ext he.2.2.1 he.2.2.2⟩

/-- Feature embedding combining vertex counts, directed edge-pair counts, and temporal weights. -/
@[expose] noncomputable def temporalTopologicalFeatureVec {n : ℕ} {Label : Type*}
    [DecidableEq Label] (pg : PatientGraph n Label) :
    EuclideanSpace ℝ (Label ⊕ (Label × Label) ⊕ (Label × Label)) :=
  (WithLp.equiv 2 _).symm <| Sum.elim (fun lbl ↦ (vertexCount pg lbl : ℝ))
    (Sum.elim (fun p : Label × Label ↦ (edgePairCount pg p.1 p.2 : ℝ))
      (fun p : Label × Label ↦ edgePairTimeWeight pg p.1 p.2))

section TemporalTopologicalBinary
variable {n₁ n₂ : ℕ} {Label : Type*} [DecidableEq Label]

/-- Temporal topological kernel $K_{tp}(P_1, P_2)$ combining vertex-label counts, directed
edge-pair counts, and accumulated temporal edge weights over active finite supports. -/
@[expose] noncomputable def temporalTopologicalKernel (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) : ℝ :=
  vertexHistogramKernel pg₁ pg₂ +
    (∑ p ∈ edgeLabelSupport pg₁ ∩ edgeLabelSupport pg₂,
      (edgePairCount pg₁ p.1 p.2 : ℝ) * (edgePairCount pg₂ p.1 p.2 : ℝ)) +
    (∑ p ∈ edgeLabelSupport pg₁ ∩ edgeLabelSupport pg₂,
      edgePairTimeWeight pg₁ p.1 p.2 * edgePairTimeWeight pg₂ p.1 p.2)

/-- Definitional equation for `temporalTopologicalKernel`. -/
theorem temporalTopologicalKernel_def (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) : temporalTopologicalKernel pg₁ pg₂ =
      vertexHistogramKernel pg₁ pg₂ +
        (∑ p ∈ edgeLabelSupport pg₁ ∩ edgeLabelSupport pg₂,
          (edgePairCount pg₁ p.1 p.2 : ℝ) * (edgePairCount pg₂ p.1 p.2 : ℝ)) +
        (∑ p ∈ edgeLabelSupport pg₁ ∩ edgeLabelSupport pg₂,
          edgePairTimeWeight pg₁ p.1 p.2 * edgePairTimeWeight pg₂ p.1 p.2) := rfl

/-- Sum representation of `temporalTopologicalKernel` over any finite supersets `S₁`, `S₂` of
common active vertex labels and directed edge-label pairs. -/
theorem temporalTopologicalKernel_eq_sum_of_subset
    {pg₁ : PatientGraph n₁ Label} {pg₂ : PatientGraph n₂ Label}
    {S₁ : Finset Label} {S₂ : Finset (Label × Label)}
    (hS₁ : Finset.univ.image pg₁.event ∩ Finset.univ.image pg₂.event ⊆ S₁)
    (hS₂ : edgeLabelSupport pg₁ ∩ edgeLabelSupport pg₂ ⊆ S₂) :
    temporalTopologicalKernel pg₁ pg₂ =
      (∑ lbl ∈ S₁, (vertexCount pg₁ lbl : ℝ) * (vertexCount pg₂ lbl : ℝ)) +
      (∑ p ∈ S₂, (edgePairCount pg₁ p.1 p.2 : ℝ) * (edgePairCount pg₂ p.1 p.2 : ℝ)) +
      (∑ p ∈ S₂, edgePairTimeWeight pg₁ p.1 p.2 * edgePairTimeWeight pg₂ p.1 p.2) := by
  rw [temporalTopologicalKernel_def, vertexHistogramKernel_eq_sum_of_subset hS₁]
  congr 1
  · congr 1
    refine Finset.sum_subset hS₂ fun p _ hp ↦ ?_
    rw [Finset.mem_inter, not_and_or] at hp
    rcases hp with h1 | h2
    · simp [edgePairCount_eq_zero_of_not_mem_edgeLabelSupport pg₁ h1]
    · simp [edgePairCount_eq_zero_of_not_mem_edgeLabelSupport pg₂ h2]
  · refine Finset.sum_subset hS₂ fun p _ hp ↦ ?_
    rw [Finset.mem_inter, not_and_or] at hp
    rcases hp with h1 | h2
    · simp [edgePairTimeWeight_eq_zero_of_not_mem_edgeLabelSupport pg₁ h1]
    · simp [edgePairTimeWeight_eq_zero_of_not_mem_edgeLabelSupport pg₂ h2]

/-- Decomposition of `temporalTopologicalKernel` into vertex, edge-pair, and interval terms when
`Label` is finite. -/
theorem temporalTopologicalKernel_eq_sum [Fintype Label] (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) :
    temporalTopologicalKernel pg₁ pg₂ = vertexHistogramKernel pg₁ pg₂ +
      (∑ p : Label × Label, (edgePairCount pg₁ p.1 p.2 : ℝ) * (edgePairCount pg₂ p.1 p.2 : ℝ)) +
      (∑ p : Label × Label, edgePairTimeWeight pg₁ p.1 p.2 * edgePairTimeWeight pg₂ p.1 p.2) := by
  rw [temporalTopologicalKernel_eq_sum_of_subset (Finset.subset_univ _) (Finset.subset_univ _),
    vertexHistogramKernel_eq_sum]

/-- Inner-product representation of `temporalTopologicalKernel` in `EuclideanSpace` when `Label`
is finite. -/
theorem temporalTopologicalKernel_eq_inner [Fintype Label] (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) :
    temporalTopologicalKernel pg₁ pg₂ =
      ⟪temporalTopologicalFeatureVec pg₁, temporalTopologicalFeatureVec pg₂⟫_ℝ := by
  rw [temporalTopologicalKernel_eq_sum, PiLp.inner_apply, Fintype.sum_sum_type,
    Fintype.sum_sum_type, vertexHistogramKernel_eq_sum, add_assoc]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [temporalTopologicalFeatureVec, mul_comm]
  · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      simp [temporalTopologicalFeatureVec, mul_comm]

/-- Symmetry of `temporalTopologicalKernel`. -/
theorem temporalTopologicalKernel_symm (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) :
    temporalTopologicalKernel pg₁ pg₂ = temporalTopologicalKernel pg₂ pg₁ := by
  let S₁ : Finset Label := Finset.univ.image pg₁.event ∪ Finset.univ.image pg₂.event
  let S₂ : Finset (Label × Label) := edgeLabelSupport pg₁ ∪ edgeLabelSupport pg₂
  rw [temporalTopologicalKernel_eq_sum_of_subset (S₁ := S₁) (S₂ := S₂)
        (Finset.inter_subset_left.trans Finset.subset_union_left)
        (Finset.inter_subset_left.trans Finset.subset_union_left),
      temporalTopologicalKernel_eq_sum_of_subset (S₁ := S₁) (S₂ := S₂)
        (Finset.inter_subset_right.trans Finset.subset_union_left)
        (Finset.inter_subset_right.trans Finset.subset_union_left)]
  simp only [mul_comm]

/-- Nonnegativity of `temporalTopologicalKernel`. -/
theorem temporalTopologicalKernel_nonneg (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) : 0 ≤ temporalTopologicalKernel pg₁ pg₂ := by
  rw [temporalTopologicalKernel_def]
  exact add_nonneg (add_nonneg (vertexHistogramKernel_nonneg pg₁ pg₂)
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (edgePairTimeWeight_nonneg pg₁ p.1 p.2) (edgePairTimeWeight_nonneg pg₂ p.1 p.2))

/-- `temporalTopologicalKernel` dominates `vertexHistogramKernel` pointwise. -/
theorem vertexHistogramKernel_le_temporalTopologicalKernel (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) :
    vertexHistogramKernel pg₁ pg₂ ≤ temporalTopologicalKernel pg₁ pg₂ := by
  rw [temporalTopologicalKernel_def, add_assoc]
  exact le_add_of_nonneg_right (add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun p _ ↦
      mul_nonneg (edgePairTimeWeight_nonneg pg₁ p.1 p.2) (edgePairTimeWeight_nonneg pg₂ p.1 p.2)))

/-- Cauchy--Schwarz inequality for `temporalTopologicalKernel`. -/
theorem temporalTopologicalKernel_cauchy_schwarz (pg₁ : PatientGraph n₁ Label)
    (pg₂ : PatientGraph n₂ Label) :
    temporalTopologicalKernel pg₁ pg₂ ^ 2 ≤
      temporalTopologicalKernel pg₁ pg₁ * temporalTopologicalKernel pg₂ pg₂ := by
  let S₁ : Finset Label := Finset.univ.image pg₁.event ∪ Finset.univ.image pg₂.event
  let S₂ : Finset (Label × Label) := edgeLabelSupport pg₁ ∪ edgeLabelSupport pg₂
  let e1 : Label ↪ Label ⊕ (Label × Label) ⊕ (Label × Label) :=
    ⟨Sum.inl, Sum.inl_injective⟩
  let e2 : Label × Label ↪ Label ⊕ (Label × Label) ⊕ (Label × Label) :=
    ⟨fun p ↦ Sum.inr (Sum.inl p), Sum.inr_injective.comp Sum.inl_injective⟩
  let e3 : Label × Label ↪ Label ⊕ (Label × Label) ⊕ (Label × Label) :=
    ⟨fun p ↦ Sum.inr (Sum.inr p), Sum.inr_injective.comp Sum.inr_injective⟩
  let S : Finset (Label ⊕ (Label × Label) ⊕ (Label × Label)) :=
    S₁.map e1 ∪ (S₂.map e2 ∪ S₂.map e3)
  let f₁ : Label ⊕ (Label × Label) ⊕ (Label × Label) → ℝ :=
    Sum.elim (fun lbl ↦ (vertexCount pg₁ lbl : ℝ))
      (Sum.elim (fun p ↦ (edgePairCount pg₁ p.1 p.2 : ℝ))
        (fun p ↦ edgePairTimeWeight pg₁ p.1 p.2))
  let f₂ : Label ⊕ (Label × Label) ⊕ (Label × Label) → ℝ :=
    Sum.elim (fun lbl ↦ (vertexCount pg₂ lbl : ℝ))
      (Sum.elim (fun p ↦ (edgePairCount pg₂ p.1 p.2 : ℝ))
        (fun p ↦ edgePairTimeWeight pg₂ p.1 p.2))
  have hsum_eq : ∀ {m₁ m₂ : ℕ} (q₁ : PatientGraph m₁ Label) (q₂ : PatientGraph m₂ Label),
      Finset.univ.image q₁.event ∩ Finset.univ.image q₂.event ⊆ S₁ →
      edgeLabelSupport q₁ ∩ edgeLabelSupport q₂ ⊆ S₂ →
      temporalTopologicalKernel q₁ q₂ =
        ∑ x ∈ S,
          Sum.elim (fun lbl ↦ (vertexCount q₁ lbl : ℝ))
            (Sum.elim (fun p ↦ (edgePairCount q₁ p.1 p.2 : ℝ))
              (fun p ↦ edgePairTimeWeight q₁ p.1 p.2)) x *
          Sum.elim (fun lbl ↦ (vertexCount q₂ lbl : ℝ))
            (Sum.elim (fun p ↦ (edgePairCount q₂ p.1 p.2 : ℝ))
              (fun p ↦ edgePairTimeWeight q₂ p.1 p.2)) x := by
    intro m₁ m₂ q₁ q₂ hq₁ hq₂
    rw [temporalTopologicalKernel_eq_sum_of_subset (S₁ := S₁) (S₂ := S₂) hq₁ hq₂]
    have hdisj1 : Disjoint (S₁.map e1) (S₂.map e2 ∪ S₂.map e3) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hx2 with hx2 | hx2 <;>
        rcases Finset.mem_map.mp hx2 with ⟨_, _, hcontra⟩ <;> cases hcontra
    have hdisj2 : Disjoint (S₂.map e2) (S₂.map e3) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, hcontra⟩
      cases hcontra
    simp only [S, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_map,
      e1, e2, e3, Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr, add_assoc]
  rw [hsum_eq pg₁ pg₂
        (Finset.inter_subset_left.trans Finset.subset_union_left)
        (Finset.inter_subset_left.trans Finset.subset_union_left),
      hsum_eq pg₁ pg₁
        (Finset.inter_subset_left.trans Finset.subset_union_left)
        (Finset.inter_subset_left.trans Finset.subset_union_left),
      hsum_eq pg₂ pg₂
        (Finset.inter_subset_left.trans Finset.subset_union_right)
        (Finset.inter_subset_left.trans Finset.subset_union_right)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S f₁ f₂
  simp only [sq] at hcs ⊢
  exact hcs
end TemporalTopologicalBinary

/-- Real `N × N` Gram matrix for `temporalTopologicalKernel`. -/
@[expose] noncomputable def temporalTopologicalGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label] (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ temporalTopologicalKernel (pgs i).2 (pgs j).2

/-- The `N × N` temporal topological Gram matrix is positive semidefinite. -/
theorem posSemidef_temporalTopologicalGramMatrix {N : ℕ} {Label : Type*}
    [DecidableEq Label] (pgs : Fin N → Σ n : ℕ, PatientGraph n Label) :
    (temporalTopologicalGramMatrix pgs).PosSemidef := by
  let activeLabels : Finset Label :=
    Finset.univ.biUnion fun i ↦ Finset.univ.image (pgs i).2.event
  let activeEdges : Finset (Label × Label) :=
    Finset.univ.biUnion fun i ↦ edgeLabelSupport (pgs i).2
  let feat : Fin N → EuclideanSpace ℝ (↥activeLabels ⊕ ↥activeEdges ⊕ ↥activeEdges) := fun i ↦
    (WithLp.equiv 2 _).symm <| Sum.elim
      (fun lbl ↦ (vertexCount (pgs i).2 lbl.1 : ℝ))
      (Sum.elim
        (fun p ↦ (edgePairCount (pgs i).2 p.1.1 p.1.2 : ℝ))
        (fun p ↦ edgePairTimeWeight (pgs i).2 p.1.1 p.1.2))
  have hgram : temporalTopologicalGramMatrix pgs = Matrix.gram ℝ feat := by
    ext i j
    have hi₁ : Finset.univ.image (pgs i).2.event ∩ Finset.univ.image (pgs j).2.event ⊆
        activeLabels :=
      Finset.inter_subset_left.trans
        (Finset.subset_biUnion_of_mem (fun k ↦ Finset.univ.image (pgs k).2.event)
          (Finset.mem_univ i))
    have hi₂ : edgeLabelSupport (pgs i).2 ∩ edgeLabelSupport (pgs j).2 ⊆ activeEdges :=
      Finset.inter_subset_left.trans
        (Finset.subset_biUnion_of_mem (fun k ↦ edgeLabelSupport (pgs k).2) (Finset.mem_univ i))
    rw [temporalTopologicalGramMatrix, Matrix.of_apply,
      temporalTopologicalKernel_eq_sum_of_subset hi₁ hi₂, Matrix.gram_apply, PiLp.inner_apply,
      Fintype.sum_sum_type, Fintype.sum_sum_type, add_assoc]
    simp only [feat, WithLp.equiv_symm_apply, Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply,
      conj_trivial]
    simp_rw [← Finset.sum_coe_sort activeLabels, ← Finset.sum_coe_sort activeEdges]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  exact hgram ▸ Matrix.posSemidef_gram ℝ _

/-- Complex-valued scalar temporal topological kernel on patient graphs. -/
noncomputable def temporalTopologicalComplexKernel (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) : ℂ :=
  (temporalTopologicalKernel p₁.2 p₂.2 : ℂ)

/-- Evaluation of `temporalTopologicalComplexKernel` casts `temporalTopologicalKernel` to `ℂ`. -/
@[simp] theorem temporalTopologicalComplexKernel_apply (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    temporalTopologicalComplexKernel Label p₁ p₂ = (temporalTopologicalKernel p₁.2 p₂.2 : ℂ) := by
  rfl

/-- `Fact` instance witnessing positive semidefiniteness of the temporal topological kernel. -/
instance instFactPosSemidefTemporalTopological (Label : Type*)
    [DecidableEq Label] :
    Fact (RKHS.scalarKernelMatrix (temporalTopologicalComplexKernel Label)).PosSemidef := by
  let α : Fin 3 → Type _ := fun s ↦ match s with
    | ⟨0, _⟩ => Label
    | ⟨1, _⟩ => Label × Label
    | ⟨2, _⟩ => Label × Label
  let inst : ∀ s : Fin 3, DecidableEq (α s) := fun s ↦ match s with
    | ⟨0, _⟩ => inferInstance
    | ⟨1, _⟩ => inferInstance
    | ⟨2, _⟩ => inferInstance
  let S : (s : Fin 3) → (Σ n : ℕ, PatientGraph n Label) → Finset (α s) := fun s p ↦
    match s with
    | ⟨0, _⟩ => Finset.univ.image p.2.event
    | ⟨1, _⟩ => edgeLabelSupport p.2
    | ⟨2, _⟩ => edgeLabelSupport p.2
  let c : (s : Fin 3) → (Σ n : ℕ, PatientGraph n Label) → α s → ℝ := fun s p a ↦
    match s, a with
    | ⟨0, _⟩, a => (vertexCount p.2 a : ℝ)
    | ⟨1, _⟩, a => (edgePairCount p.2 a.1 a.2 : ℝ)
    | ⟨2, _⟩, a => edgePairTimeWeight p.2 a.1 a.2
  refine ⟨posSemidef_scalarKernelMatrix_of_finReal
    (fun p₁ p₂ : Σ n : ℕ, PatientGraph n Label ↦ temporalTopologicalKernel p₁.2 p₂.2) S c
    (fun p₁ p₂ ↦ by
      rw [Fin.sum_univ_three]
      rfl)
    (fun p₁ p₂ ↦ temporalTopologicalKernel_symm p₁.2 p₂.2)
    (fun s p a ha ↦ by
      fin_cases s
      · exact Nat.cast_eq_zero.mpr (vertexCount_eq_zero_of_not_mem_image p.2 ha)
      · exact Nat.cast_eq_zero.mpr (edgePairCount_eq_zero_of_not_mem_edgeLabelSupport p.2 ha)
      · exact edgePairTimeWeight_eq_zero_of_not_mem_edgeLabelSupport p.2 ha)⟩

/-- Reproducing kernel Hilbert space generated by the temporal topological kernel. -/
noncomputable abbrev temporalTopologicalRKHS (Label : Type*) [DecidableEq Label] :=
  RKHS.OfKernel (RKHS.scalarKernelMatrix (temporalTopologicalComplexKernel Label))

/-- Reproducing kernel evaluation in `temporalTopologicalRKHS`. -/
theorem temporalTopologicalRKHS_kernel_apply (Label : Type*)
    [DecidableEq Label] (p₁ p₂ : Σ n : ℕ, PatientGraph n Label) :
    RKHS.kernel (temporalTopologicalRKHS Label) p₁ p₂ 1 =
      (temporalTopologicalKernel p₁.2 p₂.2 : ℂ) := by
  simp [temporalTopologicalRKHS, RKHS.OfKernel.kernel_ofKernel, RKHS.scalarKernelMatrix_apply_one]

/-! ### Concrete Non-Vacuity and Distinguishing Power -/

/-- Two explicit sequential `PatientGraph`s of distinct lengths (`3` and `4` vertices), built
from monotone event timestamps via `PatientGraph.ofEventTimes` and
`PatientGraph.augmentDemographic`, yield strictly positive `vertexHistogramKernel`,
`weisfeilerLehmanKernel` (at every depth `h`), and `temporalTopologicalKernel` values, with
`temporalTopologicalKernel` strictly exceeding `vertexHistogramKernel`. -/
theorem pos_graphKernels_augmented_ofEventTimes (h : ℕ) :
    let pg₁ : PatientGraph 3 Bool :=
      (PatientGraph.ofEventTimes (fun _ : Fin 2 ↦ true) (fun i : Fin 2 ↦ (i.1 : ℝ) + 1)
        (by intro a b hab; have : (a.1 : ℝ) ≤ b.1 := Nat.cast_le.mpr hab; linarith)
      ).augmentDemographic false 40 (by norm_num)
    let pg₂ : PatientGraph 4 Bool :=
      (PatientGraph.ofEventTimes (fun i : Fin 3 ↦ decide (i.1 < 2))
        (fun i : Fin 3 ↦ 2 * (i.1 : ℝ) + 1)
        (by intro a b hab; have : (a.1 : ℝ) ≤ b.1 := Nat.cast_le.mpr hab; linarith)
      ).augmentDemographic false 55 (by norm_num)
    0 < vertexHistogramKernel pg₁ pg₂ ∧
      0 < weisfeilerLehmanKernel h pg₁ pg₂ ∧
      0 < temporalTopologicalKernel pg₁ pg₂ ∧
      vertexHistogramKernel pg₁ pg₂ < temporalTopologicalKernel pg₁ pg₂ := by
  intro pg₁ pg₂
  have hc₁ : 0 < vertexCount pg₁ false := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
  have hc₂ : 0 < vertexCount pg₂ false := Finset.card_pos.mpr
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, rfl⟩⟩
  have hvh : 0 < vertexHistogramKernel pg₁ pg₂ := by
    rw [vertexHistogramKernel_eq_sum]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ false))
    exact mul_pos (Nat.cast_pos.mpr hc₁) (Nat.cast_pos.mpr hc₂)
  have hwl : 0 < weisfeilerLehmanKernel h pg₁ pg₂ := by
    refine lt_of_lt_of_le ?_ (weisfeilerLehmanKernel_mono (Nat.zero_le h) pg₁ pg₂)
    simpa only [weisfeilerLehmanKernel_zero] using hvh
  have hedge₁ : 0 < edgePairCount pg₁ false true := by
    classical
    rw [edgePairCount]
    exact Finset.card_pos.mpr ⟨(0, Fin.succ 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (PatientGraph.augmentDemographic_adj_zero_succ _ _ _ _ 0).mpr rfl, rfl, rfl⟩⟩
  have hedge₂ : 0 < edgePairCount pg₂ false true := by
    classical
    rw [edgePairCount]
    exact Finset.card_pos.mpr ⟨(0, Fin.succ 0), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (PatientGraph.augmentDemographic_adj_zero_succ _ _ _ _ 0).mpr rfl, rfl, rfl⟩⟩
  have hlt_tp : vertexHistogramKernel pg₁ pg₂ < temporalTopologicalKernel pg₁ pg₂ := by
    rw [temporalTopologicalKernel_eq_sum, add_assoc]
    refine lt_add_of_pos_right _ (add_pos_of_pos_of_nonneg ?_
      (Finset.sum_nonneg fun p _ ↦
        mul_nonneg (edgePairTimeWeight_nonneg pg₁ p.1 p.2) (edgePairTimeWeight_nonneg pg₂ p.1 p.2)))
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.mem_univ (false, true)))
    exact mul_pos (Nat.cast_pos.mpr hedge₁) (Nat.cast_pos.mpr hedge₂)
  exact ⟨hvh, hwl, lt_trans hvh hlt_tp, hlt_tp⟩

/-- Six-vertex patient DAG with two `true` sources having out-degrees `(2, 2)` to four `false`
sinks (`0 → {2, 3}`, `1 → {4, 5}`). -/
@[expose] def pgDeg22 : PatientGraph 6 Bool where
  adj := ⟨fun i j ↦ ((i == 0 && (j == 2 || j == 3)) || (i == 1 && (j == 4 || j == 5))) = true⟩
  event i := decide (i.1 < 2)
  time i := (i.1 : ℝ)
  time_le_of_adj := by
    have hlt : ∀ a b : Fin 6,
        ((a == 0 && (b == 2 || b == 3)) || (a == 1 && (b == 4 || b == 5))) = true → a.1 < b.1 := by
      decide
    intro i j hij
    exact Nat.cast_le.mpr (hlt i j hij).le
  acyclic := PatientGraph.acyclic_of_strict_time _ (fun k : Fin 6 ↦ (k.1 : ℝ)) fun {a b} hij ↦
    Nat.cast_lt.mpr ((by decide : ∀ x y : Fin 6,
      ((x == 0 && (y == 2 || y == 3)) || (x == 1 && (y == 4 || y == 5))) = true → x.1 < y.1)
      a b hij)

/-- Six-vertex patient DAG with two `true` sources having out-degrees `(3, 1)` to four `false`
sinks (`0 → {2, 3, 4}`, `1 → {5}`). -/
@[expose] def pgDeg31 : PatientGraph 6 Bool where
  adj := ⟨fun i j ↦ ((i == 0 && (j == 2 || j == 3 || j == 4)) || (i == 1 && j == 5)) = true⟩
  event i := decide (i.1 < 2)
  time i := (i.1 : ℝ)
  time_le_of_adj := by
    have hlt : ∀ a b : Fin 6,
        ((a == 0 && (b == 2 || b == 3 || b == 4)) || (a == 1 && b == 5)) = true → a.1 < b.1 := by
      decide
    intro i j hij
    exact Nat.cast_le.mpr (hlt i j hij).le
  acyclic := PatientGraph.acyclic_of_strict_time _ (fun k : Fin 6 ↦ (k.1 : ℝ)) fun {a b} hij ↦
    Nat.cast_lt.mpr ((by decide : ∀ x y : Fin 6,
      ((x == 0 && (y == 2 || y == 3 || y == 4)) || (x == 1 && y == 5)) = true → x.1 < y.1)
      a b hij)

/-- Adjacency characterization for `pgDeg22`. -/
@[simp] theorem pgDeg22_adj (i j : Fin 6) :
    pgDeg22.adj.Adj i j ↔
      ((i == 0 && (j == 2 || j == 3)) || (i == 1 && (j == 4 || j == 5))) = true := Iff.rfl

/-- Vertex event label evaluation for `pgDeg22`. -/
@[simp] theorem pgDeg22_event (i : Fin 6) : pgDeg22.event i = decide (i.1 < 2) := rfl

/-- Adjacency characterization for `pgDeg31`. -/
@[simp] theorem pgDeg31_adj (i j : Fin 6) :
    pgDeg31.adj.Adj i j ↔
      ((i == 0 && (j == 2 || j == 3 || j == 4)) || (i == 1 && j == 5)) = true := Iff.rfl

/-- Vertex event label evaluation for `pgDeg31`. -/
@[simp] theorem pgDeg31_event (i : Fin 6) : pgDeg31.event i = decide (i.1 < 2) := rfl

/-- Multiset neighborhood aggregation gives the 1-step Weisfeiler--Lehman kernel strictly greater
discriminative power than `vertexHistogramKernel` on non-isomorphic degree-partition DAGs:
`pgDeg22` and `pgDeg31` agree under `vertexHistogramKernel` (`20 = 20`) yet satisfy
`weisfeilerLehmanKernel 1 pgDeg22 pgDeg31 < weisfeilerLehmanKernel 1 pgDeg22 pgDeg22`
(`36 < 40`). -/
theorem wl_distinguishes_degree_partitions :
    (∀ e : Fin 6 ≃ Fin 6,
      ¬ (∀ i j : Fin 6, pgDeg22.adj.Adj i j ↔ pgDeg31.adj.Adj (e i) (e j))) ∧
      vertexHistogramKernel pgDeg22 pgDeg31 = vertexHistogramKernel pgDeg22 pgDeg22 ∧
      weisfeilerLehmanKernel 1 pgDeg22 pgDeg31 < weisfeilerLehmanKernel 1 pgDeg22 pgDeg22 := by
  have hnoniso : ∀ e : Fin 6 ≃ Fin 6,
      ¬ (∀ i j : Fin 6, pgDeg22.adj.Adj i j ↔ pgDeg31.adj.Adj (e i) (e j)) := by
    intro e he
    let u : Fin 6 := e.symm 0
    let s22 : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 ↦
      ((u == 0 && (j == 2 || j == 3)) || (u == 1 && (j == 4 || j == 5))) = true
    let s31 : Finset (Fin 6) := Finset.univ.filter fun k : Fin 6 ↦
      (((0 : Fin 6) == 0 && (k == 2 || k == 3 || k == 4)) || ((0 : Fin 6) == 1 && k == 5)) = true
    have hcard : s22.card = s31.card := by
      refine Finset.card_bij (fun j _ ↦ e j) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
      · intro j hj
        rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← pgDeg31_adj 0 (e j)]
        simpa [u] using (he u j).mp ((pgDeg22_adj u j).mpr hj.2)
      · intro k hk
        rw [Finset.mem_filter] at hk
        refine ⟨e.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply k⟩
        rw [← pgDeg22_adj]
        exact (he u (e.symm k)).mpr (by simpa [u, pgDeg31_adj] using hk.2)
    have hle2_all : ∀ v : Fin 6, (Finset.univ.filter fun j : Fin 6 ↦
        ((v == 0 && (j == 2 || j == 3)) || (v == 1 && (j == 4 || j == 5))) = true).card ≤ 2 :=
      by decide
    have hle2 : s22.card ≤ 2 := hle2_all u
    have heq3 : s31.card = 3 := by decide
    omega
  have hc22_t : vertexCount pgDeg22 true = 2 := by
    rw [vertexCount_def]; simp only [pgDeg22_event]; decide
  have hc22_f : vertexCount pgDeg22 false = 4 := by
    rw [vertexCount_def]; simp only [pgDeg22_event]; decide
  have hc31_t : vertexCount pgDeg31 true = 2 := by
    rw [vertexCount_def]; simp only [pgDeg31_event]; decide
  have hc31_f : vertexCount pgDeg31 false = 4 := by
    rw [vertexCount_def]; simp only [pgDeg31_event]; decide
  have hvh_eq : vertexHistogramKernel pgDeg22 pgDeg31 = vertexHistogramKernel pgDeg22 pgDeg22 := by
    simp only [vertexHistogramKernel_eq_sum, Fintype.sum_bool, hc22_t, hc22_f, hc31_t, hc31_f]
  let lblF : WLLabel Bool 1 := (false, Multiset.replicate 1 true, 0)
  let lbl2 : WLLabel Bool 1 := (true, 0, Multiset.replicate 2 false)
  let lbl3 : WLLabel Bool 1 := (true, 0, Multiset.replicate 3 false)
  let lbl1 : WLLabel Bool 1 := (true, 0, Multiset.replicate 1 false)
  have h_in22 (i : Fin 6) : wlInLabels pgDeg22 i =
      if i.1 < 2 then 0 else Multiset.replicate 1 true := by
    ext lbl
    simp only [wlInLabels_count, pgDeg22_adj, pgDeg22_event]
    rw [Nat.card_eq_fintype_card]
    fin_cases i <;> fin_cases lbl <;> decide
  have h_out22 (i : Fin 6) : wlOutLabels pgDeg22 i =
      if i.1 < 2 then Multiset.replicate 2 false else 0 := by
    ext lbl
    simp only [wlOutLabels_count, pgDeg22_adj, pgDeg22_event]
    rw [Nat.card_eq_fintype_card]
    fin_cases i <;> fin_cases lbl <;> decide
  have h_in31 (i : Fin 6) : wlInLabels pgDeg31 i =
      if i.1 < 2 then 0 else Multiset.replicate 1 true := by
    ext lbl
    simp only [wlInLabels_count, pgDeg31_adj, pgDeg31_event]
    rw [Nat.card_eq_fintype_card]
    fin_cases i <;> fin_cases lbl <;> decide
  have h_out31 (i : Fin 6) : wlOutLabels pgDeg31 i =
      if i = 0 then Multiset.replicate 3 false
      else if i = 1 then Multiset.replicate 1 false else 0 := by
    ext lbl
    simp only [wlOutLabels_count, pgDeg31_adj, pgDeg31_event]
    rw [Nat.card_eq_fintype_card]
    fin_cases i <;> fin_cases lbl <;> decide
  have hev22 (i : Fin 6) :
      (wlIterate 1 pgDeg22).event i = if i.1 < 2 then lbl2 else lblF := by
    change (pgDeg22.event i, wlInLabels pgDeg22 i, wlOutLabels pgDeg22 i) = _
    rw [pgDeg22_event, h_in22, h_out22]
    fin_cases i <;> rfl
  have hev31 (i : Fin 6) :
      (wlIterate 1 pgDeg31).event i =
        if i = 0 then lbl3 else if i = 1 then lbl1 else lblF := by
    change (pgDeg31.event i, wlInLabels pgDeg31 i, wlOutLabels pgDeg31 i) = _
    rw [pgDeg31_event, h_in31, h_out31]
    fin_cases i <;> rfl
  have hne_F2 : lblF ≠ lbl2 := fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)
  have hne_F3 : lblF ≠ lbl3 := fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)
  have hne_F1 : lblF ≠ lbl1 := fun h ↦ Bool.false_ne_true (congrArg Prod.fst h)
  have hne_23 : lbl2 ≠ lbl3 := fun h ↦ by
    have hc := congrArg (fun x : WLLabel Bool 1 ↦ x.2.2.card) h
    dsimp only [lbl2, lbl3] at hc
    change (Multiset.replicate 2 (false : Bool)).card =
      (Multiset.replicate 3 (false : Bool)).card at hc
    rw [Multiset.card_replicate, Multiset.card_replicate] at hc
    omega
  have hne_21 : lbl2 ≠ lbl1 := fun h ↦ by
    have hc := congrArg (fun x : WLLabel Bool 1 ↦ x.2.2.card) h
    dsimp only [lbl2, lbl1] at hc
    change (Multiset.replicate 2 (false : Bool)).card =
      (Multiset.replicate 1 (false : Bool)).card at hc
    rw [Multiset.card_replicate, Multiset.card_replicate] at hc
    omega
  have hne_31 : lbl3 ≠ lbl1 := fun h ↦ by
    have hc := congrArg (fun x : WLLabel Bool 1 ↦ x.2.2.card) h
    dsimp only [lbl3, lbl1] at hc
    change (Multiset.replicate 3 (false : Bool)).card =
      (Multiset.replicate 1 (false : Bool)).card at hc
    rw [Multiset.card_replicate, Multiset.card_replicate] at hc
    omega
  let S : Finset (WLLabel Bool 1) := {lblF, lbl2, lbl3, lbl1}
  have hsub22 : Finset.univ.image (wlIterate 1 pgDeg22).event ⊆ S := by
    intro lbl hlbl
    rcases Finset.mem_image.mp hlbl with ⟨i, _, rfl⟩
    rw [hev22 i]
    fin_cases i <;> simp [S]
  have hsub31 : Finset.univ.image (wlIterate 1 pgDeg31).event ⊆ S := by
    intro lbl hlbl
    rcases Finset.mem_image.mp hlbl with ⟨i, _, rfl⟩
    rw [hev31 i]
    fin_cases i <;> simp [S]
  have hv22 (lbl : WLLabel Bool 1) : vertexCount (wlIterate 1 pgDeg22) lbl =
      (if lbl = lbl2 then 2 else 0) + (if lbl = lblF then 4 else 0) := by
    rw [vertexCount_def, Finset.card_filter]
    simp_rw [hev22]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue, Fin.val_zero,
      Fin.val_succ, zero_add]
    by_cases h2 : lbl = lbl2 <;> by_cases hF : lbl = lblF <;>
      simp [h2, hF, hne_F2, hne_F2.symm, eq_comm]
  have hv31 (lbl : WLLabel Bool 1) : vertexCount (wlIterate 1 pgDeg31) lbl =
      (if lbl = lbl3 then 1 else 0) + (if lbl = lbl1 then 1 else 0) +
        (if lbl = lblF then 4 else 0) := by
    rw [vertexCount_def, Finset.card_filter]
    simp_rw [hev31]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
    by_cases h3 : lbl = lbl3 <;> by_cases h1 : lbl = lbl1 <;> by_cases hF : lbl = lblF <;>
      simp [h3, h1, hF, hne_F3, hne_F3.symm, hne_F1, hne_F1.symm, hne_31, hne_31.symm, eq_comm]
  have hk1_22 : vertexHistogramKernel (wlIterate 1 pgDeg22) (wlIterate 1 pgDeg22) = 20 := by
    rw [vertexHistogramKernel_eq_sum_of_subset (Finset.inter_subset_left.trans hsub22)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, hne_F2, hne_F3, hne_F1, hne_23,
      hne_21, hne_31, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hv22]
    norm_num [hne_F2.symm, hne_23.symm, hne_21.symm, hne_F3.symm, hne_F1.symm]
  have hk1_23 : vertexHistogramKernel (wlIterate 1 pgDeg22) (wlIterate 1 pgDeg31) = 16 := by
    rw [vertexHistogramKernel_eq_sum_of_subset (Finset.inter_subset_left.trans hsub22)]
    simp only [S, Finset.mem_insert, Finset.mem_singleton, hne_F2, hne_F3, hne_F1, hne_23,
      hne_21, hne_31, or_self, not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hv22,
      hv31]
    norm_num [hne_F2.symm, hne_23.symm, hne_21.symm, hne_F3.symm, hne_F1.symm, hne_31.symm]
  refine ⟨hnoniso, hvh_eq, ?_⟩
  rw [weisfeilerLehmanKernel_succ, weisfeilerLehmanKernel_succ, weisfeilerLehmanKernel_zero,
    weisfeilerLehmanKernel_zero, hvh_eq, hk1_22, hk1_23]
  linarith

end Papers.arxiv_2102_02446
