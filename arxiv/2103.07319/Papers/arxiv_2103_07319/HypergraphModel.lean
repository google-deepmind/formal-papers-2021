module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Desmond John Higham, Henry-Louis de
   Kergorlay, "Epidemics on Hypergraphs: Spectral Thresholds for Extinction", arXiv:2103.07319
   (v1), https://arxiv.org/abs/2103.07319, DOI: https://doi.org/10.1098/rspa.2021.0232. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.Hypergraph.Basic

import Mathlib.Basic.Real.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Hypergraph Incidence Matrices, Spectral Invariants, and Cheeger Bounds

This module formalizes the foundational hypergraph structures, incidence and co-occurrence
matrices, partitioned hypergraph sub-matrices, largest eigenvalues, weighted graph Laplacians,
and nonlinear boundary-infection / Cheeger constants from Higham and de Kergorlay
(`arXiv:2103.07319v1`, Sections 3 and 8.2).

## Main declarations

- `incidenceMatrix`, `cooccurrenceMatrix`: the node-hyperedge incidence matrix `ℐ` and
  weighted co-occurrence matrix `W = ℐ * ℐᵀ` of a finite `Hypergraph V` (Definition 2).
- `categoryIncidenceMatrix`, `categoryCooccurrenceMatrix`: incidence and co-occurrence matrices
  `ℐ^{(k)}` and `W^{(k)}` for a partition of hyperedges into categories (Section 3.3).
- `largestEigenvalue`: the largest real eigenvalue `λ(M)` of a real symmetric matrix `M`, with
  Rayleigh-quotient characterization, scalar/shift identities, and entrywise monotonicity for
  nonnegative symmetric matrices.
- `maxEdgeSize`, `degreeMatrix`, `laplacianMatrix`, `algebraicConnectivity`: maximum hyperedge
  cardinality `e_max`, weighted degree matrix `D`, weighted Laplacian `Δ = D - W`, and smallest
  nontrivial eigenvalue `λ_c(Δ)`.
- `boundaryInfectionRate`, `cheegerFunctional`, `cheegerConstant`: boundary infection rate
  `E(S, f)`, nonlinear isoperimetric functional `η(ℋ, m, f)`, and weighted Cheeger constant
  `η(ℋ, m)` (Definition 4).
- `cheeger_inequality`: `algebraicConnectivity ≤ 2 * cheegerConstant H (Fintype.card V / 2)`.
- `concave_cheegerFunctional_ge`: Lemma 8.6 relating `η(ℋ, m, f)` and `η(ℋ, m)` for concave
  nonnegative `f`.

## Source correspondence

- Definition 1 (`main.tex`, lines 390–393): `Hypergraph V`
  from `Mathlib.Combinatorics.Hypergraph.Basic`.
- Definition 2 (lines 400–413): `incidenceMatrix`, `cooccurrenceMatrix`.
- Section 3.3 (lines 463–478): `categoryIncidenceMatrix`, `categoryCooccurrenceMatrix`.
- Section 8.2 (lines 1315–1333): `maxEdgeSize`, `degreeMatrix`, `laplacianMatrix`,
  `algebraicConnectivity`, `boundaryInfectionRate`, `cheegerFunctional`, `cheegerConstant`.
- Cheeger bound (line 1356): `cheeger_inequality`.
- Lemma 8.6 (lines 1362–1371): `concave_cheegerFunctional_ge`.

## Formalization Notes

Section 8.2 (`main.tex`, lines 1309–1317, 1356) states that the weighted graph of `W` need not be
connected and defines `λ_c(Δ)` as its smallest *non-zero* eigenvalue, while asserting
`2 η(ℋ, ⌊n/2⌋) ≥ λ_c(Δ)`. For a disconnected hypergraph this fails because `η(ℋ, ⌊n/2⌋) = 0`
whereas the smallest non-zero eigenvalue is strictly positive. Using the second smallest eigenvalue
(`algebraicConnectivity`, `λ_2(Δ)`) repairs the Cheeger inequality unconditionally (see `README.md`
`## Formalization Notes` and `WitnessesAndNotes.lean`).
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2103_07319

/-- File-local `Fintype` instance for the finite hyperedge set of a hypergraph on a finite
vertex type. -/
noncomputable local instance instFintypeHypergraphEdgeSet {V : Type*} [Finite V]
    (H : Hypergraph V) : Fintype H.edgeSet :=
  Fintype.ofFinite H.edgeSet

section IncidenceAndCooccurrence

variable {V : Type*}

/-- The node-hyperedge incidence matrix `ℐ` of a hypergraph `H : Hypergraph V`, with
`ℐ i h = 1` if `i ∈ h` and `0` otherwise (Definition 2). -/
noncomputable def incidenceMatrix (H : Hypergraph V) : Matrix V H.edgeSet ℝ :=
  Matrix.of fun i h ↦ by classical exact if i ∈ (h : Set V) then 1 else 0

lemma incidenceMatrix_apply (H : Hypergraph V) (i : V) (h : H.edgeSet) :
    incidenceMatrix H i h = by classical exact if i ∈ (h : Set V) then 1 else 0 := by rfl

lemma incidenceMatrix_nonneg (H : Hypergraph V) (i : V) (h : H.edgeSet) :
    0 ≤ incidenceMatrix H i h := by
  classical
  simp only [incidenceMatrix_apply]
  split_ifs <;> norm_num

lemma incidenceMatrix_le_one (H : Hypergraph V) (i : V) (h : H.edgeSet) :
    incidenceMatrix H i h ≤ 1 := by
  classical
  simp only [incidenceMatrix_apply]
  split_ifs <;> norm_num

/-- Category-restricted incidence matrix `ℐ^{(k)}` for a partition `cat : H.edgeSet → κ` of the
hyperedges of `H` (Section 3.3). -/
noncomputable def categoryIncidenceMatrix {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) : Matrix V H.edgeSet ℝ :=
  Matrix.of fun i h ↦ by classical exact if cat h = k ∧ i ∈ (h : Set V) then 1 else 0

lemma categoryIncidenceMatrix_apply {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) (i : V) (h : H.edgeSet) :
    categoryIncidenceMatrix H cat k i h =
      by classical exact if cat h = k ∧ i ∈ (h : Set V) then 1 else 0 := by rfl

lemma categoryIncidenceMatrix_nonneg {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) (i : V) (h : H.edgeSet) :
    0 ≤ categoryIncidenceMatrix H cat k i h := by
  classical
  simp only [categoryIncidenceMatrix_apply]
  split_ifs <;> norm_num

/-- The weighted co-occurrence matrix `W = ℐ * ℐᵀ`, whose `(i, j)` entry counts the number of
hyperedges containing both `i` and `j`. -/
noncomputable def cooccurrenceMatrix [Finite V] (H : Hypergraph V) : Matrix V V ℝ :=
  incidenceMatrix H * (incidenceMatrix H)ᵀ

lemma cooccurrenceMatrix_def [Finite V] (H : Hypergraph V) :
    cooccurrenceMatrix H = incidenceMatrix H * (incidenceMatrix H)ᵀ := by rfl

lemma cooccurrenceMatrix_apply [Finite V] (H : Hypergraph V) (i j : V) :
    cooccurrenceMatrix H i j = ∑ h : H.edgeSet, incidenceMatrix H i h * incidenceMatrix H j h := by
  simp [cooccurrenceMatrix_def, Matrix.mul_apply]

lemma cooccurrenceMatrix_nonneg [Finite V] (H : Hypergraph V) (i j : V) :
    0 ≤ cooccurrenceMatrix H i j := by
  rw [cooccurrenceMatrix_apply]
  exact Finset.sum_nonneg fun h _ ↦
    mul_nonneg (incidenceMatrix_nonneg H i h) (incidenceMatrix_nonneg H j h)

lemma cooccurrenceMatrix_transpose [Finite V] (H : Hypergraph V) :
    (cooccurrenceMatrix H)ᵀ = cooccurrenceMatrix H := by
  simp [cooccurrenceMatrix_def, Matrix.transpose_mul]

lemma cooccurrenceMatrix_isHermitian [Finite V] (H : Hypergraph V) :
    (cooccurrenceMatrix H).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact cooccurrenceMatrix_transpose H

/-- Category-restricted co-occurrence matrix `W^{(k)} = ℐ^{(k)} * (ℐ^{(k)})ᵀ` (Section 3.3). -/
noncomputable def categoryCooccurrenceMatrix [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) : Matrix V V ℝ :=
  categoryIncidenceMatrix H cat k * (categoryIncidenceMatrix H cat k)ᵀ

lemma categoryCooccurrenceMatrix_def [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) :
    categoryCooccurrenceMatrix H cat k =
      categoryIncidenceMatrix H cat k * (categoryIncidenceMatrix H cat k)ᵀ := by rfl

lemma categoryCooccurrenceMatrix_apply [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) (i j : V) :
    categoryCooccurrenceMatrix H cat k i j =
      ∑ h : H.edgeSet,
        categoryIncidenceMatrix H cat k i h * categoryIncidenceMatrix H cat k j h := by
  simp [categoryCooccurrenceMatrix_def, Matrix.mul_apply]

lemma categoryCooccurrenceMatrix_nonneg [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) (i j : V) :
    0 ≤ categoryCooccurrenceMatrix H cat k i j := by
  rw [categoryCooccurrenceMatrix_apply]
  exact Finset.sum_nonneg fun h _ ↦
    mul_nonneg (categoryIncidenceMatrix_nonneg H cat k i h)
      (categoryIncidenceMatrix_nonneg H cat k j h)

lemma categoryCooccurrenceMatrix_transpose [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) :
    (categoryCooccurrenceMatrix H cat k)ᵀ = categoryCooccurrenceMatrix H cat k := by
  simp [categoryCooccurrenceMatrix_def, Matrix.transpose_mul]

lemma categoryCooccurrenceMatrix_isHermitian [Finite V] {κ : Type*} (H : Hypergraph V)
    (cat : H.edgeSet → κ) (k : κ) :
    (categoryCooccurrenceMatrix H cat k).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact categoryCooccurrenceMatrix_transpose H cat k

/-- Summing `W^{(k)}` over all categories `k` recovers the full co-occurrence matrix `W`. -/
theorem sum_categoryCooccurrenceMatrix [Finite V] {κ : Type*} [Fintype κ]
    (H : Hypergraph V) (cat : H.edgeSet → κ) :
    ∑ k : κ, categoryCooccurrenceMatrix H cat k = cooccurrenceMatrix H := by
  classical
  ext i j
  simp only [Matrix.sum_apply, categoryCooccurrenceMatrix_apply, cooccurrenceMatrix_apply,
    categoryIncidenceMatrix_apply, incidenceMatrix_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  by_cases hi : i ∈ (h : Set V) <;> by_cases hj : j ∈ (h : Set V)
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]
  · simp [hi, hj]

end IncidenceAndCooccurrence

section SpectralBounds

lemma isHermitian_sub_diagonal {V : Type*} [DecidableEq V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (d : V → ℝ) :
    (M - Matrix.diagonal d).IsHermitian :=
  hM.sub (Matrix.isHermitian_diagonal d)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Largest real eigenvalue `λ(M)` of a real Hermitian/symmetric matrix `M` on a nonempty
finite vertex set `V`. -/
noncomputable def largestEigenvalue [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian) : ℝ :=
  hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩

lemma largestEigenvalue_def [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian) :
    largestEigenvalue hM = hM.eigenvalues₀ ⟨0, Fintype.card_pos⟩ := by rfl

lemma largestEigenvalue_eq_eigenvaluesInc_last [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) :
    largestEigenvalue hM =
      hM.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
  rw [largestEigenvalue_def, hM.eigenvaluesInc_def]
  congr 1
  ext
  simp only [Fin.val_rev]
  omega

theorem largestEigenvalue_congr [Nonempty V] {M₁ M₂ : Matrix V V ℝ} (h : M₁ = M₂)
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian) :
    largestEigenvalue hM₁ = largestEigenvalue hM₂ := by
  subst h; rfl

/-- Rayleigh-quotient upper bound `R_M(x) ≤ λ(M)` for nonzero `x : V → ℝ`. -/
theorem rayleighQuotient_le_largestEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) {x : V → ℝ} (hx : x ≠ 0) :
    Matrix.rayleighQuotient M x ≤ largestEigenvalue hM := by
  rw [largestEigenvalue_eq_eigenvaluesInc_last]
  exact hM.rayleighQuotient_le_eigenvaluesInc_last hx

/-- Quadratic-form bound `x ⬝ᵥ (M *ᵥ x) ≤ λ(M) * (x ⬝ᵥ x)` for all `x : V → ℝ`. -/
theorem dotProduct_mulVec_le_largestEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ largestEigenvalue hM * (x ⬝ᵥ x) := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact (Matrix.rayleighQuotient_le_iff hx).mp (rayleighQuotient_le_largestEigenvalue hM hx)

/-- Existence of a unit eigenvector attaining `largestEigenvalue hM`. -/
theorem exists_unit_eigenvector_largestEigenvalue [Nonempty V] {M : Matrix V V ℝ}
    (hM : M.IsHermitian) :
    ∃ x : V → ℝ, x ⬝ᵥ x = 1 ∧ M *ᵥ x = largestEigenvalue hM • x := by
  let idx : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  let v0 : V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V)) idx
  let v : EuclideanSpace ℝ V := hM.eigenvectorBasis v0
  refine ⟨v.ofLp, ?_, ?_⟩
  · have hnorm : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 v0
    have hsq : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, Real.norm_eq_abs, sq, abs_mul_abs_self]
    rw [hsq, hnorm, one_pow]
  · have heig := hM.mulVec_eigenvectorBasis v0
    rw [hM.eigenvalues_apply_equivOfCardEq idx] at heig
    simpa only [v, largestEigenvalue_def, idx, RCLike.ofReal_real_eq_id, id_eq] using heig

/-- The largest eigenvalue of a co-occurrence matrix `W = ℐ * ℐᵀ` is non-negative. -/
theorem largestEigenvalue_cooccurrenceMatrix_nonneg [Nonempty V] (H : Hypergraph V) :
    0 ≤ largestEigenvalue (cooccurrenceMatrix_isHermitian H) := by
  obtain ⟨x, hx1, _⟩ := exists_unit_eigenvector_largestEigenvalue (cooccurrenceMatrix_isHermitian H)
  have hq : 0 ≤ x ⬝ᵥ (cooccurrenceMatrix H *ᵥ x) := by
    calc 0 ≤ ∑ h : H.edgeSet, (∑ i : V, incidenceMatrix H i h * x i) ^ 2 :=
          Finset.sum_nonneg fun h _ ↦ sq_nonneg _
      _ = x ⬝ᵥ (cooccurrenceMatrix H *ᵥ x) := by
          simp only [cooccurrenceMatrix_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
            Finset.sum_mul, sq]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hle := dotProduct_mulVec_le_largestEigenvalue (cooccurrenceMatrix_isHermitian H) x
  rw [hx1, mul_one] at hle
  linarith

/-- Scaling a real symmetric matrix by `c ≥ 0` scales its largest eigenvalue by `c`. -/
theorem largestEigenvalue_smul_nonneg [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    {c : ℝ} (hc : 0 ≤ c) :
    largestEigenvalue (hM.smul (IsSelfAdjoint.all c)) = c * largestEigenvalue hM := by
  apply le_antisymm
  · obtain ⟨x, hx1, heig⟩ :=
      exists_unit_eigenvector_largestEigenvalue (hM.smul (IsSelfAdjoint.all c))
    have h1 : x ⬝ᵥ ((c • M) *ᵥ x) = largestEigenvalue (hM.smul (IsSelfAdjoint.all c)) := by
      rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
    have h2 : x ⬝ᵥ ((c • M) *ᵥ x) = c * (x ⬝ᵥ (M *ᵥ x)) := by
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have h3 : x ⬝ᵥ (M *ᵥ x) ≤ largestEigenvalue hM := by
      have := dotProduct_mulVec_le_largestEigenvalue hM x
      rwa [hx1, mul_one] at this
    linarith [mul_le_mul_of_nonneg_left h3 hc]
  · obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_largestEigenvalue hM
    have h1 : x ⬝ᵥ ((c • M) *ᵥ x) = c * largestEigenvalue hM := by
      rw [Matrix.smul_mulVec, heig, smul_smul, dotProduct_smul, hx1, smul_eq_mul, mul_one]
    have h2 := dotProduct_mulVec_le_largestEigenvalue (hM.smul (IsSelfAdjoint.all c)) x
    rw [hx1, mul_one] at h2
    linarith

/-- Shifting a real symmetric matrix by `- δ • 1` shifts its largest eigenvalue by `- δ`. -/
theorem largestEigenvalue_sub_scalar [Nonempty V] {M : Matrix V V ℝ} (hM : M.IsHermitian)
    (δ : ℝ) :
    largestEigenvalue (isHermitian_sub_diagonal hM (fun _ ↦ δ)) = largestEigenvalue hM - δ := by
  set D : Matrix V V ℝ := Matrix.diagonal (fun _ ↦ δ)
  have hDx : ∀ x : V → ℝ, x ⬝ᵥ (D *ᵥ x) = δ * (x ⬝ᵥ x) := by
    intro x
    simp [D, dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum, mul_left_comm]
  apply le_antisymm
  · obtain ⟨x, hx1, heig⟩ :=
      exists_unit_eigenvector_largestEigenvalue (isHermitian_sub_diagonal hM (fun _ ↦ δ))
    have h1 : x ⬝ᵥ ((M - D) *ᵥ x) =
        largestEigenvalue (isHermitian_sub_diagonal hM (fun _ ↦ δ)) := by
      rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
    have h2 : x ⬝ᵥ ((M - D) *ᵥ x) = x ⬝ᵥ (M *ᵥ x) - δ := by
      rw [Matrix.sub_mulVec, dotProduct_sub, hDx, hx1, mul_one]
    have h3 : x ⬝ᵥ (M *ᵥ x) ≤ largestEigenvalue hM := by
      have := dotProduct_mulVec_le_largestEigenvalue hM x
      rwa [hx1, mul_one] at this
    linarith
  · obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_largestEigenvalue hM
    have h1 : x ⬝ᵥ ((M - D) *ᵥ x) = largestEigenvalue hM - δ := by
      rw [Matrix.sub_mulVec, dotProduct_sub, heig, dotProduct_smul, hDx, hx1,
        smul_eq_mul, mul_one, mul_one]
    have h2 := dotProduct_mulVec_le_largestEigenvalue (isHermitian_sub_diagonal hM (fun _ ↦ δ)) x
    rw [hx1, mul_one] at h2
    linarith

/-- Entrywise monotonicity of `largestEigenvalue` for nonnegative real symmetric matrices:
if `0 ≤ M₁ i j ≤ M₂ i j` for all `i, j`, then `λ(M₁) ≤ λ(M₂)`. -/
theorem largestEigenvalue_mono_of_nonneg [Nonempty V] {M₁ M₂ : Matrix V V ℝ}
    (hM₁ : M₁.IsHermitian) (hM₂ : M₂.IsHermitian)
    (hnn : ∀ i j, 0 ≤ M₁ i j) (hle : ∀ i j, M₁ i j ≤ M₂ i j) :
    largestEigenvalue hM₁ ≤ largestEigenvalue hM₂ := by
  obtain ⟨x, hx1, heig⟩ := exists_unit_eigenvector_largestEigenvalue hM₁
  let y : V → ℝ := fun i ↦ |x i|
  have hy1 : y ⬝ᵥ y = 1 := by
    simpa [y, dotProduct, sq_abs] using hx1
  have h1 : largestEigenvalue hM₁ = x ⬝ᵥ (M₁ *ᵥ x) := by
    rw [heig, dotProduct_smul, hx1, smul_eq_mul, mul_one]
  have h2 : x ⬝ᵥ (M₁ *ᵥ x) ≤ y ⬝ᵥ (M₁ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have habs : x i * (M₁ i j * x j) ≤ |x i * (M₁ i j * x j)| := le_abs_self _
    have heq : |x i * (M₁ i j * x j)| = y i * (M₁ i j * y j) := by
      simp only [y, abs_mul, abs_of_nonneg (hnn i j)]
    linarith
  have h3 : y ⬝ᵥ (M₁ *ᵥ y) ≤ y ⬝ᵥ (M₂ *ᵥ y) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hyi : 0 ≤ y i := abs_nonneg _
    have hyj : 0 ≤ y j := abs_nonneg _
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hle i j) hyj) hyi
  have h4 : y ⬝ᵥ (M₂ *ᵥ y) ≤ largestEigenvalue hM₂ := by
    have := dotProduct_mulVec_le_largestEigenvalue hM₂ y
    rwa [hy1, mul_one] at this
  linarith

end SpectralBounds

section CheegerAndLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Maximum hyperedge size `e_max` of a finite hypergraph `H` (Section 8.2). -/
noncomputable def maxEdgeSize (H : Hypergraph V) : ℕ :=
  Finset.univ.sup fun h : H.edgeSet ↦ (h : Set V).ncard

omit [DecidableEq V] in
lemma maxEdgeSize_def (H : Hypergraph V) :
    maxEdgeSize H = Finset.univ.sup fun h : H.edgeSet ↦ (h : Set V).ncard := by rfl

lemma card_compl_inter_edge_le_maxEdgeSize_sub_one (H : Hypergraph V) (S : Finset V)
    {i : V} (hi : i ∈ S) {h : H.edgeSet} (hih : i ∈ (h : Set V)) :
    (∑ j ∈ Sᶜ, incidenceMatrix H j h) ≤ (maxEdgeSize H : ℝ) - 1 := by
  classical
  have hfin : (h : Set V).Finite := Set.toFinite _
  have hcard_le : (h : Set V).ncard ≤ maxEdgeSize H :=
    Finset.le_sup (f := fun e : H.edgeSet ↦ (e : Set V).ncard) (Finset.mem_univ h)
  have hsum_eq : (∑ j ∈ Sᶜ, incidenceMatrix H j h) =
      ((Sᶜ.filter (fun j ↦ j ∈ (h : Set V))).card : ℝ) := by
    simp [incidenceMatrix_apply, Finset.sum_boole]
  have hsub : Sᶜ.filter (fun j ↦ j ∈ (h : Set V)) ⊂ hfin.toFinset := by
    refine ⟨fun j hj ↦ ?_, fun hcontra ↦ ?_⟩
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hj ⊢
      exact hj.2
    · have himem : i ∈ Sᶜ.filter (fun j ↦ j ∈ (h : Set V)) :=
        hcontra (hfin.mem_toFinset.mpr hih)
      simp only [Finset.mem_filter, Finset.mem_compl] at himem
      exact himem.1 hi
  have hlt : (Sᶜ.filter (fun j ↦ j ∈ (h : Set V))).card < hfin.toFinset.card :=
    Finset.card_lt_card hsub
  have hncard : hfin.toFinset.card = (h : Set V).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hsum_eq]
  have hnat : (Sᶜ.filter (fun j ↦ j ∈ (h : Set V))).card + 1 ≤ maxEdgeSize H := by omega
  have hcast : ((Sᶜ.filter (fun j ↦ j ∈ (h : Set V))).card : ℝ) + 1 ≤ (maxEdgeSize H : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Weighted degree matrix `D = diag(∑_j W_{ij})` associated with a symmetric weight matrix `W`. -/
def degreeMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  Matrix.diagonal fun i ↦ ∑ j : V, W i j

lemma degreeMatrix_def (W : Matrix V V ℝ) :
    degreeMatrix W = Matrix.diagonal fun i ↦ ∑ j : V, W i j := by rfl

/-- Weighted graph Laplacian `Δ = D - W` associated with `W` (Section 8.2). -/
def laplacianMatrix (W : Matrix V V ℝ) : Matrix V V ℝ :=
  degreeMatrix W - W

lemma laplacianMatrix_def (W : Matrix V V ℝ) :
    laplacianMatrix W = degreeMatrix W - W := by rfl

lemma laplacianMatrix_isHermitian {W : Matrix V V ℝ} (hW : W.IsHermitian) :
    (laplacianMatrix W).IsHermitian :=
  (Matrix.isHermitian_diagonal _).sub hW

lemma laplacianMatrix_mulVec_const {W : Matrix V V ℝ} (c : ℝ) :
    laplacianMatrix W *ᵥ (fun _ ↦ c) = 0 := by
  ext i
  simp [laplacianMatrix, degreeMatrix, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]

lemma laplacianMatrix_quadForm_eq {W : Matrix V V ℝ} (hW : W.IsHermitian) (x : V → ℝ) :
    2 * (x ⬝ᵥ (laplacianMatrix W *ᵥ x)) = ∑ i : V, ∑ j : V, W i j * (x i - x j) ^ 2 := by
  have hsym : ∀ i j, W j i = W i j := fun i j ↦ by
    have := congrFun (congrFun hW i) j
    simpa using this
  have h1 : x ⬝ᵥ (laplacianMatrix W *ᵥ x) =
      ∑ i : V, ∑ j : V, W i j * x i ^ 2 - ∑ i : V, ∑ j : V, W i j * (x i * x j) := by
    simp only [laplacianMatrix, degreeMatrix, dotProduct, Matrix.mulVec, Matrix.sub_apply,
      Matrix.diagonal_apply, sub_mul, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib,
      ite_mul, mul_ite, mul_zero, zero_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : V, ∑ j : V, W i j * x j ^ 2 = ∑ i : V, ∑ j : V, W i j * x i ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hsym]
  have h3 : ∑ i : V, ∑ j : V, W i j * (x i - x j) ^ 2 =
      ∑ i : V, ∑ j : V, W i j * x i ^ 2 + ∑ i : V, ∑ j : V, W i j * x j ^ 2 -
        2 * ∑ i : V, ∑ j : V, W i j * (x i * x j) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

lemma laplacianMatrix_quadForm_nonneg {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hW_nn : ∀ i j, 0 ≤ W i j) (x : V → ℝ) :
    0 ≤ x ⬝ᵥ (laplacianMatrix W *ᵥ x) := by
  have h := laplacianMatrix_quadForm_eq hW x
  have hsum : 0 ≤ ∑ i : V, ∑ j : V, W i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hW_nn i j) (sq_nonneg _)
  linarith

/-- Smallest nontrivial eigenvalue `λ_c(Δ)` of the weighted Laplacian `Δ = D - W`, defined as the
second smallest eigenvalue of `Δ` when `2 ≤ Fintype.card V`. -/
noncomputable def algebraicConnectivity {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) : ℝ :=
  (laplacianMatrix_isHermitian hW).eigenvaluesInc ⟨1, by omega⟩

lemma algebraicConnectivity_def {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity hW hcard =
      (laplacianMatrix_isHermitian hW).eigenvaluesInc ⟨1, by omega⟩ := by rfl

/-- Courant–Fischer upper bound on `λ_c(Δ)` via any nonzero vector `v` orthogonal to the all-ones
vector `1`. -/
theorem algebraicConnectivity_le_rayleighQuotient {W : Matrix V V ℝ} (hW : W.IsHermitian)
    (hW_nn : ∀ i j, 0 ≤ W i j) (hcard : 2 ≤ Fintype.card V) {v : V → ℝ}
    (hv : v ≠ 0) (horth : ∑ i : V, v i = 0) :
    algebraicConnectivity hW hcard ≤ Matrix.rayleighQuotient (laplacianMatrix W) v := by
  classical
  let L := laplacianMatrix W
  have hL : L.IsHermitian := laplacianMatrix_isHermitian hW
  let oneVec : V → ℝ := fun _ ↦ 1
  let F : Submodule ℝ (V → ℝ) := Submodule.span ℝ ({oneVec, v} : Set (V → ℝ))
  have hlin : LinearIndependent ℝ ![oneVec, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 • oneVec + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hsum0 : g 0 * (Fintype.card V : ℝ) = 0 := by
      have h1 : ∑ i : V, (g 0 • oneVec + g 1 • v) i = 0 := by rw [h0]; simp
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, horth, mul_zero, add_zero, oneVec, mul_one, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul] at h1
      linarith
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast (by omega : Fintype.card V ≠ 0)
    have hg0 : g 0 = 0 := (mul_eq_zero.mp hsum0).resolve_right hn
    have hg1 : g 1 = 0 := by
      have : g 1 • v = 0 := by simpa [hg0] using h0
      exact (smul_eq_zero.mp this).resolve_right hv
    intro i; fin_cases i <;> assumption
  have hF_dim : Module.finrank ℝ F = 2 := by
    have hF_eq : F = Submodule.span ℝ (Set.range ![oneVec, v]) := by
      dsimp only [F]
      congr 1
      ext x
      simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
    rw [hF_eq, finrank_span_eq_card hlin]
    simp
  have hF_bound : ∀ u ∈ F, u ≠ 0 →
      Matrix.rayleighQuotient L u ≤ Matrix.rayleighQuotient L v := by
    intro u hu hu0
    rw [Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have hL1 : L *ᵥ oneVec = 0 := laplacianMatrix_mulVec_const 1
    have h1L : oneVec ⬝ᵥ (L *ᵥ v) = 0 := by
      have hLT : Lᵀ = L := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hL
      calc oneVec ⬝ᵥ (L *ᵥ v) = (oneVec ᵥ* L) ⬝ᵥ v := Matrix.dotProduct_mulVec oneVec L v
        _ = (Lᵀ *ᵥ oneVec) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
        _ = (L *ᵥ oneVec) ⬝ᵥ v := by rw [hLT]
        _ = 0 := by rw [hL1, zero_dotProduct]
    have hnum : (a • oneVec + b • v) ⬝ᵥ (L *ᵥ (a • oneVec + b • v)) =
        b ^ 2 * (v ⬝ᵥ (L *ᵥ v)) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hL1, smul_zero, zero_add,
        add_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_smul, h1L]
      simp [smul_eq_mul]
      ring
    have h1v : oneVec ⬝ᵥ v = 0 := by
      simpa [dotProduct, oneVec] using horth
    have h11 : oneVec ⬝ᵥ oneVec = (Fintype.card V : ℝ) := by
      simp [dotProduct, oneVec]
    have hden : (a • oneVec + b • v) ⬝ᵥ (a • oneVec + b • v) =
        a ^ 2 * (Fintype.card V : ℝ) + b ^ 2 * (v ⬝ᵥ v) := by
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        h11, h1v, dotProduct_comm v oneVec, smul_eq_mul]
      ring
    have hvv_pos : 0 < v ⬝ᵥ v := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)) fun h ↦
        hv (funext fun i ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp h.symm i
        (Finset.mem_univ i)
    have hquad_nn : 0 ≤ v ⬝ᵥ (L *ᵥ v) := laplacianMatrix_quadForm_nonneg hW hW_nn v
    have hden_pos : 0 < a ^ 2 * (Fintype.card V : ℝ) + b ^ 2 * (v ⬝ᵥ v) := by
      rw [← hden]
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) fun h ↦
        hu0 (funext fun i ↦ mul_self_eq_zero.mp ?_)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h.symm i
        (Finset.mem_univ i)
    rw [Matrix.rayleighQuotient_def, Matrix.rayleighQuotient_def, hnum, hden,
      div_le_div_iff₀ hden_pos hvv_pos]
    have ha2 : 0 ≤ a ^ 2 * (Fintype.card V : ℝ) := by positivity
    nlinarith [mul_nonneg ha2 hquad_nn]
  have hsup_le : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F ≤
      Matrix.rayleighQuotient L v := by
    rw [Matrix.subspaceSupNonZero_def]
    have hvF : v ∈ F := Submodule.subset_span (by simp)
    refine csSup_le ⟨Matrix.rayleighQuotient L v, v, hvF, hv, rfl⟩ ?_
    rintro r ⟨u, huF, hu0, rfl⟩
    exact hF_bound u huF hu0
  rw [algebraicConnectivity, hL.eigenvaluesInc_eq_minMaxFunctional ⟨1, by omega⟩,
    Matrix.minMaxFunctional_def]
  have hmem : Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) F ∈
      {r : ℝ | ∃ G : Submodule ℝ (V → ℝ),
        Module.finrank ℝ G = (⟨1, by omega⟩ : Fin (Fintype.card V)).1 + 1 ∧
        Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) G = r} :=
    ⟨F, hF_dim, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ G : Submodule ℝ (V → ℝ),
      Module.finrank ℝ G = (⟨1, by omega⟩ : Fin (Fintype.card V)).1 + 1 ∧
      Matrix.subspaceSupNonZero (Matrix.rayleighQuotient L) G = r} := by
    refine ⟨0, ?_⟩
    rintro r ⟨G, -, rfl⟩
    rw [Matrix.subspaceSupNonZero_def]
    by_cases hne : {s : ℝ | ∃ u ∈ G, u ≠ 0 ∧ Matrix.rayleighQuotient L u = s}.Nonempty
    · obtain ⟨s, u, huG, hu0, rfl⟩ := hne
      have hq : 0 ≤ Matrix.rayleighQuotient L u := by
        rw [Matrix.rayleighQuotient_def]
        exact div_nonneg (laplacianMatrix_quadForm_nonneg hW hW_nn u)
          (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i))
      exact le_csSup (hL.bddAbove_rayleighQuotient G) ⟨u, huG, hu0, rfl⟩ |>.trans' hq
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [hne]
  exact (csInf_le hbdd hmem).trans hsup_le

/-- Boundary infection rate `E(S, f) = ∑_{i ∈ S} ∑_{h ∈ E} ℐ_{ih} f(∑_{j ∈ Sᶜ} ℐ_{jh})`
(Definition 4). -/
noncomputable def boundaryInfectionRate (H : Hypergraph V) (f : ℝ → ℝ) (S : Finset V) : ℝ :=
  ∑ i ∈ S, ∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ j ∈ Sᶜ, incidenceMatrix H j h)

@[simp] theorem boundaryInfectionRate_apply (H : Hypergraph V) (f : ℝ → ℝ) (S : Finset V) :
    boundaryInfectionRate H f S =
      ∑ i ∈ S, ∑ h : H.edgeSet, incidenceMatrix H i h * f (∑ j ∈ Sᶜ, incidenceMatrix H j h) := by
  rfl

/-- Nonlinear isoperimetric / Cheeger functional `η(ℋ, m, f)` over nonempty node subsets of size
at most `m` (Definition 4). -/
noncomputable def cheegerFunctional (H : Hypergraph V) (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
    r = boundaryInfectionRate H f S / (S.card : ℝ)}

theorem cheegerFunctional_def (H : Hypergraph V) (m : ℕ) (f : ℝ → ℝ) :
    cheegerFunctional H m f = sInf {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
      r = boundaryInfectionRate H f S / (S.card : ℝ)} := by rfl

/-- Weighted Cheeger constant `η(ℋ, m) = η(ℋ, m, id)` of the co-occurrence graph `W = ℐ * ℐᵀ`
(Definition 4). -/
noncomputable def cheegerConstant (H : Hypergraph V) (m : ℕ) : ℝ :=
  cheegerFunctional H m id

theorem cheegerConstant_def (H : Hypergraph V) (m : ℕ) :
    cheegerConstant H m = cheegerFunctional H m id := by rfl

lemma boundaryInfectionRate_id_eq_cut (H : Hypergraph V) (S : Finset V) :
    boundaryInfectionRate H id S = ∑ i ∈ S, ∑ j ∈ Sᶜ, cooccurrenceMatrix H i j := by
  simp only [boundaryInfectionRate, id_eq, cooccurrenceMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]

lemma boundaryInfectionRate_nonneg (H : Hypergraph V) {f : ℝ → ℝ} (hf : ∀ x ≥ 0, 0 ≤ f x)
    (S : Finset V) :
    0 ≤ boundaryInfectionRate H f S := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun h _ ↦ ?_
  exact mul_nonneg (incidenceMatrix_nonneg H i h)
    (hf _ (Finset.sum_nonneg fun j _ ↦ incidenceMatrix_nonneg H j h))

lemma cheegerFunctional_bddBelow (H : Hypergraph V) (m : ℕ) {f : ℝ → ℝ}
    (hf : ∀ x ≥ 0, 0 ≤ f x) :
    BddBelow {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
      r = boundaryInfectionRate H f S / (S.card : ℝ)} := by
  refine ⟨0, ?_⟩
  rintro r ⟨S, -, -, rfl⟩
  exact div_nonneg (boundaryInfectionRate_nonneg H hf S) (by positivity)

/-- Discrete Cheeger inequality `λ_c(Δ) ≤ 2 η(ℋ, ⌊n/2⌋)` for the weighted graph Laplacian
`Δ = D - W` of `W = ℐ * ℐᵀ` (Section 8.2, line 1356). -/
theorem cheeger_inequality (H : Hypergraph V) (hcard : 2 ≤ Fintype.card V) :
    algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard ≤
      2 * cheegerConstant H (Fintype.card V / 2) := by
  let m := Fintype.card V / 2
  have hm1 : 1 ≤ m := Nat.div_pos hcard (by decide)
  have hne : {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
      r = boundaryInfectionRate H id S / (S.card : ℝ)}.Nonempty := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := 1) (by simp; omega)
    exact ⟨_, S, by omega, by omega, rfl⟩
  rw [cheegerConstant, cheegerFunctional]
  have hle_sInf : (1 / 2 : ℝ) *
      algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard ≤
      sInf {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
        r = boundaryInfectionRate H id S / (S.card : ℝ)} := by
    refine le_csInf hne ?_
    rintro r ⟨S, hS1, hSm, rfl⟩
    let n : ℝ := (Fintype.card V : ℝ)
    let s : ℝ := (S.card : ℝ)
    let sc : ℝ := (Sᶜ.card : ℝ)
    have hsc_eq : Sᶜ.card = Fintype.card V - S.card := by
      simp [Finset.card_compl]
    have hsc_pos : 0 < sc := by
      dsimp only [sc]
      exact_mod_cast (by omega : 0 < Sᶜ.card)
    have hs_pos : 0 < s := by
      dsimp only [s]
      exact_mod_cast hS1
    have hn_eq : s + sc = n := by
      dsimp only [s, sc, n]
      exact_mod_cast Finset.card_add_card_compl S
    let v : V → ℝ := fun i ↦ if i ∈ S then sc else -s
    have horth : ∑ i : V, v i = 0 := by
      have hsplit : ∑ i : V, v i = ∑ i ∈ S, v i + ∑ i ∈ Sᶜ, v i :=
        (Finset.sum_add_sum_compl S v).symm
      rw [hsplit]
      have h1 : ∑ i ∈ S, v i = s * sc := by
        have hcongr : ∑ i ∈ S, v i = ∑ _i ∈ S, sc :=
          Finset.sum_congr rfl fun i hi ↦ by simp [v, hi]
        rw [hcongr]
        simp [s]
      have h2 : ∑ i ∈ Sᶜ, v i = sc * (-s) := by
        have hcongr : ∑ i ∈ Sᶜ, v i = ∑ _i ∈ Sᶜ, (-s) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [v, Finset.mem_compl.mp hi]
        rw [hcongr]
        simp [sc]
      linarith
    have hv_ne : v ≠ 0 := by
      intro h
      obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have : v i = 0 := congrFun h i
      simp only [v, hi, ↓reduceIte] at this
      linarith
    have hvv : v ⬝ᵥ v = n * s * sc := by
      have hsplit : v ⬝ᵥ v = ∑ i ∈ S, v i * v i + ∑ i ∈ Sᶜ, v i * v i :=
        (Finset.sum_add_sum_compl S (fun i ↦ v i * v i)).symm
      rw [hsplit]
      have h1 : ∑ i ∈ S, v i * v i = s * (sc * sc) := by
        have hcongr : ∑ i ∈ S, v i * v i = ∑ _i ∈ S, (sc * sc) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [v, hi]
        rw [hcongr]
        simp [s]
      have h2 : ∑ i ∈ Sᶜ, v i * v i = sc * ((-s) * (-s)) := by
        have hcongr : ∑ i ∈ Sᶜ, v i * v i = ∑ _i ∈ Sᶜ, ((-s) * (-s)) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [v, Finset.mem_compl.mp hi]
        rw [hcongr]
        simp [sc]
      rw [h1, h2, ← hn_eq]
      ring
    have hquad : v ⬝ᵥ (laplacianMatrix (cooccurrenceMatrix H) *ᵥ v) =
        n ^ 2 * boundaryInfectionRate H id S := by
      have h2q := laplacianMatrix_quadForm_eq (cooccurrenceMatrix_isHermitian H) v
      have hsym : ∀ i j, cooccurrenceMatrix H j i = cooccurrenceMatrix H i j := fun i j ↦ by
        have := congrFun (congrFun (cooccurrenceMatrix_transpose H) i) j
        simpa using this
      have hsum_split : ∑ i : V, ∑ j : V, cooccurrenceMatrix H i j * (v i - v j) ^ 2 =
          2 * (n ^ 2 * boundaryInfectionRate H id S) := by
        rw [← Finset.sum_add_sum_compl S]
        have hS_part : ∑ i ∈ S, ∑ j : V, cooccurrenceMatrix H i j * (v i - v j) ^ 2 =
            n ^ 2 * boundaryInfectionRate H id S := by
          rw [boundaryInfectionRate_id_eq_cut, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [← Finset.sum_add_sum_compl S, Finset.mul_sum]
          have hSS : ∑ j ∈ S, cooccurrenceMatrix H i j * (v i - v j) ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [v, hi, hj]
          rw [hSS, zero_add]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjS : j ∉ S := Finset.mem_compl.mp hj
          simp only [v, hi, hjS, ↓reduceIte]
          have hdiff : sc - -s = n := by linarith
          rw [hdiff]
          ring
        have hSc_part : ∑ i ∈ Sᶜ, ∑ j : V, cooccurrenceMatrix H i j * (v i - v j) ^ 2 =
            n ^ 2 * boundaryInfectionRate H id S := by
          have hrhs : n ^ 2 * boundaryInfectionRate H id S =
              ∑ i ∈ Sᶜ, ∑ j ∈ S, n ^ 2 * cooccurrenceMatrix H j i := by
            rw [boundaryInfectionRate_id_eq_cut, Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
          rw [hrhs]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hiS : i ∉ S := Finset.mem_compl.mp hi
          rw [← Finset.sum_add_sum_compl S]
          have hScSc : ∑ j ∈ Sᶜ, cooccurrenceMatrix H i j * (v i - v j) ^ 2 = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hjS : j ∉ S := Finset.mem_compl.mp hj
              simp [v, hiS, hjS]
          rw [hScSc, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [v, hiS, hj, ↓reduceIte]
          rw [hsym i j]
          have hdiff : -s - sc = -n := by linarith
          rw [hdiff]
          ring
        linarith
      linarith
    have hray_bound := algebraicConnectivity_le_rayleighQuotient
      (cooccurrenceMatrix_isHermitian H) (cooccurrenceMatrix_nonneg H) hcard hv_ne horth
    rw [Matrix.rayleighQuotient_def, hquad, hvv] at hray_bound
    have h2sc : n ≤ 2 * sc := by
      dsimp only [n, sc]
      exact_mod_cast (by omega : Fintype.card V ≤ 2 * Sᶜ.card)
    have hcut_nn : 0 ≤ boundaryInfectionRate H id S :=
      boundaryInfectionRate_nonneg H (fun _ hx ↦ hx) S
    have hn_nn : 0 ≤ n := by positivity
    have hquot_le : (n ^ 2 * boundaryInfectionRate H id S) / (n * s * sc) ≤
        2 * (boundaryInfectionRate H id S / s) := by
      rw [div_le_iff₀ (by positivity)]
      have hsimp : 2 * (boundaryInfectionRate H id S / s) * (n * s * sc) =
          n * (2 * sc) * boundaryInfectionRate H id S := by
        field_simp [ne_of_gt hs_pos]
      rw [hsimp]
      nlinarith [mul_nonneg hn_nn hcut_nn]
    linarith
  linarith

/-- Lower bound comparing `η(ℋ, m, f)` with `η(ℋ, m)` for concave `f : ℝ_+ → ℝ_+`
(Lemma 8.6). -/
theorem concave_cheegerFunctional_ge (H : Hypergraph V) {m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m ≤ Fintype.card V) (hemax : 2 ≤ maxEdgeSize H) {f : ℝ → ℝ}
    (hconc : ConcaveOn ℝ (Set.Ici 0) f) (hf_nn : ∀ x ≥ 0, 0 ≤ f x) :
    (f ((maxEdgeSize H : ℝ) - 1) / ((maxEdgeSize H : ℝ) - 1)) * cheegerConstant H m ≤
      cheegerFunctional H m f := by
  let M : ℝ := (maxEdgeSize H : ℝ) - 1
  have hM_pos : 0 < M := by
    have : (2 : ℝ) ≤ (maxEdgeSize H : ℝ) := by exact_mod_cast hemax
    linarith
  have hf0 : 0 ≤ f 0 := hf_nn 0 le_rfl
  have hsecant : ∀ x ∈ Set.Icc (0 : ℝ) M, (f M / M) * x ≤ f x := by
    intro x ⟨hx0, hxM⟩
    let b : ℝ := x / M
    let a : ℝ := 1 - b
    have hb0 : 0 ≤ b := div_nonneg hx0 (le_of_lt hM_pos)
    have ha0 : 0 ≤ a := by
      dsimp only [a, b]
      rw [sub_nonneg, div_le_one hM_pos]
      exact hxM
    have hab : a + b = 1 := by dsimp only [a]; ring
    have hcomb : a • (0 : ℝ) + b • M = x := by
      dsimp only [a, b]
      simp [div_mul_cancel₀ _ (ne_of_gt hM_pos)]
    have h0_Ici : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := le_rfl
    have hM_Ici : M ∈ Set.Ici (0 : ℝ) := le_of_lt hM_pos
    have hcv := hconc.2 h0_Ici hM_Ici ha0 hb0 hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hcv
    have hmul : (f M / M) * x = b * f M := by
      dsimp only [b]; ring
    linarith [mul_nonneg ha0 hf0]
  have h1V : 1 ≤ (Finset.univ : Finset V).card := by
    rw [Finset.card_univ]
    exact hm1.trans hm2
  have hne_f : {r : ℝ | ∃ S : Finset V, 1 ≤ S.card ∧ S.card ≤ m ∧
      r = boundaryInfectionRate H f S / (S.card : ℝ)}.Nonempty := by
    obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
      (n := 1) h1V
    exact ⟨_, S, by omega, by omega, rfl⟩
  rw [cheegerFunctional, cheegerConstant, cheegerFunctional]
  refine le_csInf hne_f ?_
  rintro r ⟨S, hS1, hSm, rfl⟩
  have hE_le : (f M / M) * boundaryInfectionRate H id S ≤ boundaryInfectionRate H f S := by
    dsimp only [boundaryInfectionRate, id_eq]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ ↦ ?_
    by_cases hih : i ∈ (h : Set V)
    · have hih1 : incidenceMatrix H i h = 1 := by
        classical simp [incidenceMatrix_apply, hih]
      rw [hih1, one_mul, one_mul]
      have hx0 : 0 ≤ ∑ j ∈ Sᶜ, incidenceMatrix H j h :=
        Finset.sum_nonneg fun j _ ↦ incidenceMatrix_nonneg H j h
      have hxM : ∑ j ∈ Sᶜ, incidenceMatrix H j h ≤ M :=
        card_compl_inter_edge_le_maxEdgeSize_sub_one H S hi hih
      exact hsecant _ ⟨hx0, hxM⟩
    · have hih0 : incidenceMatrix H i h = 0 := by
        classical simp [incidenceMatrix_apply, hih]
      simp [hih0]
  have hdiv_le : (f M / M) * (boundaryInfectionRate H id S / (S.card : ℝ)) ≤
      boundaryInfectionRate H f S / (S.card : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hE_le (by positivity)
  have hc_nn : 0 ≤ f M / M := div_nonneg (hf_nn M (le_of_lt hM_pos)) (le_of_lt hM_pos)
  have hmem_id : boundaryInfectionRate H id S / (S.card : ℝ) ∈
      {s : ℝ | ∃ T : Finset V, 1 ≤ T.card ∧ T.card ≤ m ∧
        s = boundaryInfectionRate H id T / (T.card : ℝ)} :=
    ⟨S, hS1, hSm, rfl⟩
  exact (mul_le_mul_of_nonneg_left
    (csInf_le (cheegerFunctional_bddBelow H m (fun _ hx ↦ hx)) hmem_id) hc_nn).trans hdiv_le

/-- Positive algebraic connectivity `λ_c(Δ) > 0` implies the hypergraph contains at least one
hyperedge of size at least `2` (`e_max ≥ 2`). -/
theorem two_le_maxEdgeSize_of_algebraicConnectivity_pos (H : Hypergraph V)
    (hcard : 2 ≤ Fintype.card V)
    (hpos : 0 < algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard) :
    2 ≤ maxEdgeSize H := by
  classical
  by_contra hlt
  have hle1 : maxEdgeSize H ≤ 1 := by omega
  have hW_off : ∀ i j : V, i ≠ j → cooccurrenceMatrix H i j = 0 := by
    intro i j hij
    rw [cooccurrenceMatrix_apply]
    refine Finset.sum_eq_zero fun h _ ↦ ?_
    by_cases hi : i ∈ (h : Set V)
    · by_cases hj : j ∈ (h : Set V)
      · have hfin : (h : Set V).Finite := Set.toFinite _
        have hsub : ({i, j} : Finset V) ⊆ hfin.toFinset := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rw [Set.Finite.mem_toFinset]
          rcases hx with rfl | rfl <;> assumption
        have hcard2 : 2 ≤ (h : Set V).ncard := by
          rw [← Set.Finite.coe_toFinset hfin, Set.ncard_coe_finset]
          simpa [Finset.card_pair hij] using Finset.card_le_card hsub
        have hcard_le : (h : Set V).ncard ≤ maxEdgeSize H :=
          Finset.le_sup (f := fun e : H.edgeSet ↦ (e : Set V).ncard) (Finset.mem_univ h)
        omega
      · simp [incidenceMatrix_apply, hj]
    · simp [incidenceMatrix_apply, hi]
  let m := Fintype.card V / 2
  have hm1 : 1 ≤ m := Nat.div_pos hcard (by decide)
  obtain ⟨S, hS⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset V))
    (n := 1) (by simp; omega)
  have hcut0 : boundaryInfectionRate H id S = 0 := by
    rw [boundaryInfectionRate_id_eq_cut]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    exact hW_off i j (fun hij ↦ (Finset.mem_compl.mp hj) (hij ▸ hi))
  have hcheeger0 : cheegerConstant H m ≤ 0 := by
    rw [cheegerConstant_def, cheegerFunctional_def]
    have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ T : Finset V, 1 ≤ T.card ∧ T.card ≤ m ∧
        r = boundaryInfectionRate H id T / (T.card : ℝ)} :=
      ⟨S, by omega, by omega, by rw [hcut0, zero_div]⟩
    exact csInf_le (cheegerFunctional_bddBelow H m (fun _ hx ↦ hx)) hmem
  have hcheeger_eq := cheeger_inequality H hcard
  change algebraicConnectivity (cooccurrenceMatrix_isHermitian H) hcard ≤
    2 * cheegerConstant H m at hcheeger_eq
  linarith

end CheegerAndLaplacian

end Papers.arxiv_2103_07319
