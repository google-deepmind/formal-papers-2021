module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Papers.arxiv_2104_00394.KroneckerSpectrum

import PaperLib.LinearAlgebra.Matrix.BlockDeterminant
import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Delay-Partitioned Augmented Matrices, Block-Companion Spectra, and Nonnegative Delay Bounds

This module formalizes the delay-partitioned augmented matrix construction and spectral-radius
machinery for consensus-based distributed estimation under bounded, heterogeneous, time-invariant
link delays in `arXiv:2104.00394v2`:

1. **Delay partition and augmented consensus matrix**: `BoundedDelay`, `delaySplitMatrix`,
   `blockCompanion`, and `delayAugmentedMatrix`, proving entrywise nonnegativity, preservation of
   row-stochasticity, unit spectral radius `realSpectralRadius (delayAugmentedMatrix P τ τBar) = 1`,
   and convergence of powers `P ^ k` to the rank-one stationary consensus projection for irreducible
   self-damped row-stochastic matrices.
2. **Block-companion characteristic polynomial**: division-free determinant reduction over
   arbitrary commutative rings for a block companion matrix with a single nonzero top-row block
   (`charpoly_blockCompanion_single`).
3. **Augmented matrix stability and spectral-radius bounds**: exact characteristic polynomial,
   Schur stability, and spectral radius `ρ(A) ^ (1 / (r + 1))` under uniform link delays `r ≤ τBar`
   (`charpoly_delayAugmented_of_uniform`, `isSchurStable_delayAugmented_of_uniform`,
   `spectralRadius_delayAugmented_of_uniform`), together with the heterogeneous-delay spectral
   radius bound `realSpectralRadius (delayAugmentedMatrix A τ τBar) ≤
   realSpectralRadius A ^ (1 / (τBar + 1))` and Schur stability for entrywise nonnegative matrices
   (`perronRoot_delayAugmented_le_of_nonneg`, `isSchurStable_delayAugmented_of_nonneg`), plus a
   concrete `2 × 2` signed sharpness witness.

## Main declarations

* `Papers.arxiv_2104_00394.BoundedDelay`, `Papers.arxiv_2104_00394.delaySplitMatrix`,
  `Papers.arxiv_2104_00394.blockCompanion`, `Papers.arxiv_2104_00394.delayAugmentedMatrix`.
* `Papers.arxiv_2104_00394.delayAugmentedMatrix_isEntrywiseNonneg`,
  `Papers.arxiv_2104_00394.delayAugmentedMatrix_mem_rowStochastic`,
  `Papers.arxiv_2104_00394.perronRoot_delayAugmented_eq_one`,
  `Papers.arxiv_2104_00394.tendsto_pow_consensus_of_isIrreducible_selfDamped`.
* `Papers.arxiv_2104_00394.charpoly_blockCompanion_single`.
* `Papers.arxiv_2104_00394.charpoly_delayAugmented_of_uniform`,
  `Papers.arxiv_2104_00394.isSchurStable_delayAugmented_of_uniform`,
  `Papers.arxiv_2104_00394.spectralRadius_delayAugmented_of_uniform`,
  `Papers.arxiv_2104_00394.perronRoot_delayAugmented_le_of_nonneg`,
  `Papers.arxiv_2104_00394.isSchurStable_delayAugmented_of_nonneg`,
  `Papers.arxiv_2104_00394.exists_not_isSchurStable_delayAugmented_of_signed`.

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`):
* Section II.B: `tendsto_pow_consensus_of_isIrreducible_selfDamped`.
* Section II.C (`\label{sec_delay}`, Eq. `\eqref{eq_aug_W}`, Assumption `\label{ass_tau}`):
  `BoundedDelay`, `delaySplitMatrix`, `sum_delaySplitMatrix_eq`, `blockCompanion`,
  `delayAugmentedMatrix`, `delayAugmentedMatrix_isEntrywiseNonneg`,
  `delayAugmentedMatrix_mem_rowStochastic`, `perronRoot_delayAugmented_eq_one`.
* Appendix Lemma 4: `charpoly_blockCompanion_single`.
* Appendix Lemma 5: `charpoly_delayAugmented_of_uniform`,
  `isSchurStable_delayAugmented_of_uniform`, `spectralRadius_delayAugmented_of_uniform`,
  `perronRoot_delayAugmented_le_of_nonneg`, `isSchurStable_delayAugmented_of_nonneg`.

## Formalization notes

In `arXiv:2104.00394v2`, Appendix Lemma 5 states the spectral radius
bound `ρ(\overline{A}) ≤ ρ(A) ^ (1 / (\overline{τ} + 1)) < 1` for arbitrary matrices `A` with
`ρ(A) < 1` under heterogeneous delays `τ_{ij} ≤ \overline{τ}` after proving only the uniform-delay
cases `τ_{ij} = r`. For general signed matrices with heterogeneous delays, the bound can fail
(see `exists_not_isSchurStable_delayAugmented_of_signed`, where `A` has spectral radius `1 / √2`
yet `delayAugmentedMatrix A τ 1` has eigenvalue `-1`). The heterogeneous bound holds under
entrywise nonnegativity `A.IsEntrywiseNonneg` (`perronRoot_delayAugmented_le_of_nonneg`), while
the uniform-delay identity holds for arbitrary matrices
(`spectralRadius_delayAugmented_of_uniform`).
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Delay Partition and Augmented Consensus Matrix -/

section DelayPartition

/-- Heterogeneous time-invariant link delays `τ : Fin N → Fin N → ℕ` are bounded by `τBar`
with zero self-delay (`τ i i = 0` for all `i`). -/
def BoundedDelay {N : ℕ} (τ : Fin N → Fin N → ℕ) (τBar : ℕ) : Prop :=
  (∀ i j, τ i j ≤ τBar) ∧ (∀ i, τ i i = 0)

theorem boundedDelay_def {N : ℕ} (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    BoundedDelay τ τBar ↔ (∀ i j, τ i j ≤ τBar) ∧ (∀ i, τ i i = 0) :=
  Iff.rfl

@[simp, grind =]
theorem boundedDelay_iff {N : ℕ} (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    BoundedDelay τ τBar ↔ (∀ i j, τ i j ≤ τBar) ∧ (∀ i, τ i i = 0) :=
  Iff.rfl

/-- The `r`-delay component matrix associated with `P : Matrix (Fin N) (Fin N) ℝ` and link
delays `τ`, retaining `P i j` when `τ i j = r` and `0` otherwise. -/
def delaySplitMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (r : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if τ i j = r then P i j else 0

theorem delaySplitMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (r : ℕ) :
    delaySplitMatrix P τ r = Matrix.of fun i j ↦ if τ i j = r then P i j else 0 :=
  rfl

@[simp, grind =]
theorem delaySplitMatrix_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (r : ℕ) (i j : Fin N) :
    delaySplitMatrix P τ r i j = if τ i j = r then P i j else 0 :=
  rfl

/-- Each delay-split matrix `delaySplitMatrix P τ r` is entrywise nonnegative whenever `P` is. -/
theorem delaySplitMatrix_isEntrywiseNonneg {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsEntrywiseNonneg) (τ : Fin N → Fin N → ℕ) (r : ℕ) :
    (delaySplitMatrix P τ r).IsEntrywiseNonneg := by
  intro i j
  rw [delaySplitMatrix_apply]
  split_ifs
  · exact hP i j
  · exact le_rfl

/-- Summing `delaySplitMatrix P τ r` over `0 ≤ r ≤ τBar` recovers `P` whenever `τ i j ≤ τBar`
for all `i, j`. -/
theorem sum_delaySplitMatrix_eq {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j ≤ τBar) :
    ∑ r ∈ Finset.range (τBar + 1), delaySplitMatrix P τ r = P := by
  ext i j
  rw [Matrix.sum_apply]
  simp [Nat.lt_succ_of_le (hτ i j)]

/-- Block companion matrix of size `(m + 1) |α| × (m + 1) |α|` with top block row
`blocks 0, blocks 1, ..., blocks m` and identity matrices `(1 : Matrix α α R)` on the first
block subdiagonal (`b₁.val = b₂.val + 1`). -/
def blockCompanion {m : ℕ} {α R : Type*} [Zero R] [One R] [DecidableEq α]
    (blocks : Fin (m + 1) → Matrix α α R) :
    Matrix (Fin (m + 1) × α) (Fin (m + 1) × α) R :=
  Matrix.of fun p q ↦
    if p.1.val = 0 then blocks q.1 p.2 q.2
    else if p.1.val = q.1.val + 1 then (1 : Matrix α α R) p.2 q.2
    else 0

theorem blockCompanion_def {m : ℕ} {α R : Type*} [Zero R] [One R] [DecidableEq α]
    (blocks : Fin (m + 1) → Matrix α α R) :
    blockCompanion blocks =
      Matrix.of fun p q ↦
        if p.1.val = 0 then blocks q.1 p.2 q.2
        else if p.1.val = q.1.val + 1 then (1 : Matrix α α R) p.2 q.2
        else 0 :=
  rfl

@[simp, grind =]
theorem blockCompanion_apply_zero {m : ℕ} {α R : Type*} [Zero R] [One R] [DecidableEq α]
    (blocks : Fin (m + 1) → Matrix α α R) (b₂ : Fin (m + 1)) (i j : α) :
    blockCompanion blocks (0, i) (b₂, j) = blocks b₂ i j := by
  simp [blockCompanion]

@[simp, grind =]
theorem blockCompanion_apply_succ_of_eq {m : ℕ} {α R : Type*} [Zero R] [One R] [DecidableEq α]
    (blocks : Fin (m + 1) → Matrix α α R) {b₁ b₂ : Fin (m + 1)} (h : b₁.val = b₂.val + 1)
    (i j : α) :
    blockCompanion blocks (b₁, i) (b₂, j) = (1 : Matrix α α R) i j := by
  rw [blockCompanion, Matrix.of_apply]
  dsimp only
  split_ifs with h1
  · omega
  · rfl

@[simp, grind =]
theorem blockCompanion_apply_of_ne {m : ℕ} {α R : Type*} [Zero R] [One R] [DecidableEq α]
    (blocks : Fin (m + 1) → Matrix α α R) {b₁ b₂ : Fin (m + 1)} (h0 : b₁.val ≠ 0)
    (hsucc : b₁.val ≠ b₂.val + 1) (i j : α) :
    blockCompanion blocks (b₁, i) (b₂, j) = 0 := by
  rw [blockCompanion, Matrix.of_apply]
  dsimp only
  split_ifs with h1
  · exact absurd h1 h0
  · rfl

/-- Augmented consensus matrix of size `((τBar + 1) * N) × ((τBar + 1) * N)` built as the block
companion matrix of the delay-split matrices `delaySplitMatrix P τ r` (`\eqref{eq_aug_W}`). -/
def delayAugmentedMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    Matrix (Fin (τBar + 1) × Fin N) (Fin (τBar + 1) × Fin N) ℝ :=
  blockCompanion fun r ↦ delaySplitMatrix P τ r.val

theorem delayAugmentedMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    delayAugmentedMatrix P τ τBar = blockCompanion fun r ↦ delaySplitMatrix P τ r.val :=
  rfl

@[simp, grind =]
theorem delayAugmentedMatrix_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℝ)
    (τ : Fin N → Fin N → ℕ) (τBar : ℕ) (p q : Fin (τBar + 1) × Fin N) :
    delayAugmentedMatrix P τ τBar p q =
      blockCompanion (fun r ↦ delaySplitMatrix P τ r.val) p q :=
  rfl

/-- The augmented matrix `delayAugmentedMatrix P τ τBar` is entrywise nonnegative whenever `P`
is entrywise nonnegative. -/
theorem delayAugmentedMatrix_isEntrywiseNonneg {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsEntrywiseNonneg) (τ : Fin N → Fin N → ℕ) (τBar : ℕ) :
    (delayAugmentedMatrix P τ τBar).IsEntrywiseNonneg := by
  rintro ⟨b₁, i⟩ ⟨b₂, j⟩
  rw [delayAugmentedMatrix_def, blockCompanion_def, Matrix.of_apply]
  split_ifs
  · exact delaySplitMatrix_isEntrywiseNonneg hP τ b₂.val i j
  · by_cases hij : i = j
    · simp [Matrix.one_apply, hij]
    · simp [hij]
  · exact le_rfl

/-- If `P` is row-stochastic and all link delays satisfy `τ i j ≤ τBar`, then
`delayAugmentedMatrix P τ τBar` is row-stochastic. -/
theorem delayAugmentedMatrix_mem_rowStochastic {N : ℕ} {P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ (Fin N)) {τ : Fin N → Fin N → ℕ} {τBar : ℕ}
    (hτ : ∀ i j, τ i j ≤ τBar) :
    delayAugmentedMatrix P τ τBar ∈ Matrix.rowStochastic ℝ (Fin (τBar + 1) × Fin N) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨delayAugmentedMatrix_isEntrywiseNonneg
    (fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hP) τ τBar, ?_⟩
  rintro ⟨b₁, i⟩
  rw [Fintype.sum_prod_type]
  by_cases hb₁ : b₁ = 0
  · subst hb₁
    simp_rw [delayAugmentedMatrix_def, blockCompanion_apply_zero]
    rw [Finset.sum_comm]
    have hrow : ∀ j : Fin N, ∑ b₂ : Fin (τBar + 1), delaySplitMatrix P τ b₂.val i j = P i j := by
      intro j
      rw [Fin.sum_univ_eq_sum_range (fun r ↦ delaySplitMatrix P τ r i j)]
      have hsum := congrFun (congrFun (sum_delaySplitMatrix_eq P hτ) i) j
      simpa only [Matrix.sum_apply] using hsum
    simp_rw [hrow]
    exact Matrix.sum_row_of_mem_rowStochastic hP i
  · have hb₁_pos : 0 < b₁.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb₁)
    let b₀ : Fin (τBar + 1) := ⟨b₁.val - 1, by omega⟩
    have hsplit : ∀ b₂ : Fin (τBar + 1),
        (∑ j : Fin N, delayAugmentedMatrix P τ τBar (b₁, i) (b₂, j)) =
          if b₂ = b₀ then 1 else 0 := by
      intro b₂
      simp_rw [delayAugmentedMatrix_def]
      by_cases hb₂ : b₂ = b₀
      · subst hb₂
        have hsucc : b₁.val = b₀.val + 1 := by
          dsimp [b₀]
          omega
        simp [blockCompanion_apply_succ_of_eq _ hsucc, Matrix.one_apply]
      · have hne_succ : b₁.val ≠ b₂.val + 1 := by
          intro heq
          apply hb₂
          ext
          dsimp [b₀]
          omega
        simp [blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb₁) hne_succ, hb₂]
    simp_rw [hsplit]
    simp

/-- For `0 < N`, any row-stochastic matrix `P` and bounded delays `τ i j ≤ τBar` yield an
augmented matrix with real spectral radius equal to `1`. -/
theorem perronRoot_delayAugmented_eq_one {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j ≤ τBar) :
    realSpectralRadius (delayAugmentedMatrix P τ τBar) = 1 := by
  have _ : Nonempty (Fin (τBar + 1) × Fin N) := ⟨(0, ⟨0, hN⟩)⟩
  exact realSpectralRadius_eq_one_of_mem_rowStochastic
    (delayAugmentedMatrix_mem_rowStochastic hP hτ)

/-- For an irreducible row-stochastic matrix `P` on `Fin N` (`0 < N`) with at least one positive
diagonal entry (`∃ i, 0 < P i i`), there exists a unique strictly positive stationary probability
vector `π`, and `P ^ k` converges entrywise as `k → ∞` to `Matrix.vecMulVec (fun _ ↦ 1) π`. -/
theorem tendsto_pow_consensus_of_isIrreducible_selfDamped {N : ℕ} (hN : 0 < N)
    {P : Matrix (Fin N) (Fin N) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin N))
    (hirr : P.IsIrreducible) (hdiag : ∃ i, 0 < P i i) :
    ∃! π : Fin N → ℝ, (∀ i, 0 < π i) ∧ (∑ i, π i = 1) ∧ π ᵥ* P = π ∧
      Tendsto (fun k : ℕ ↦ P ^ k) atTop (𝓝 (Matrix.vecMulVec (fun _ ↦ (1 : ℝ)) π)) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨π, ⟨hπ_pos, hπ_sum, hπP⟩, hπ_uniq⟩ :=
    existsUnique_stationaryVec_of_isIrreducible_rowStochastic' hP hirr
  have hper : Matrix.matrixPeriod P = 1 :=
    matrixPeriod_eq_one_of_pos_diag' hirr hdiag
  have hlim := tendsto_pow_of_isIrreducible_rowStochastic_of_matrixPeriod_eq_one'
    hP hirr hper hπ_pos hπ_sum hπP
  exact ⟨π, ⟨hπ_pos, hπ_sum, hπP, hlim⟩, fun π' ⟨h1, h2, h3, _⟩ ↦ hπ_uniq π' ⟨h1, h2, h3⟩⟩

end DelayPartition

/-! ### 2. Characteristic Polynomial of Single-Block Companion Matrices -/

section BlockCompanionCharpoly

private def uniqueProdEquiv (u α : Type*) [Unique u] : α ≃ u × α where
  toFun a := (default, a)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

private lemma sum_mul_one_apply {β S : Type*} [Fintype β] [DecidableEq β] [NonAssocSemiring S]
    (f : β → S) (j : β) :
    (∑ l : β, f l * (1 : Matrix β β S) l j) = f j := by
  simp [Matrix.one_apply]

private lemma sum_fin_eq_add {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → M)
    {a b : Fin n} (hab : a ≠ b) (h : ∀ x : Fin n, x ≠ a → x ≠ b → f x = 0) :
    (∑ x : Fin n, f x) = f a + f b := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))
    (fun x _ hx ↦ h x (fun hxa ↦ hx (by simp [hxa])) (fun hxb ↦ hx (by simp [hxb]))),
    Finset.sum_pair hab]

variable {α R : Type*} [DecidableEq α] [CommRing R]

private lemma charpoly_comp_eq_det [Fintype α] (A₀ : Matrix α α R) (p : R[X]) :
    A₀.charpoly.comp p = (Matrix.scalar α p - A₀.map Polynomial.C).det := by
  rw [Matrix.charpoly, ← Polynomial.coe_compRingHom_apply, RingHom.map_det]
  congr 1
  ext i j : 2
  by_cases hij : i = j
  · subst hij
    simp [Matrix.charmatrix]
  · simp [Matrix.charmatrix, hij]

private noncomputable def nMat (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X]) :
    Matrix (Fin (k + 1) × α) (Fin (k + 1) × α) R[X] :=
  Matrix.of fun p q ↦
    if p.1 = Fin.last k ∧ q.1 = Fin.last k then
      (Y - if p.1.val = 0 then A₀.map Polynomial.C else 0) p.2 q.2
    else if p.1 = q.1 then
      ((Polynomial.X : R[X]) • (1 : Matrix α α R[X])) p.2 q.2
    else if p.1.val = 0 ∧ q.1 = Fin.last k then
      -(A₀.map Polynomial.C) p.2 q.2
    else if p.1.val = q.1.val + 1 then
      -(1 : Matrix α α R[X]) p.2 q.2
    else 0

private lemma nMat_apply_last_last (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X]) (i j : α) :
    nMat k A₀ Y (Fin.last k, i) (Fin.last k, j) =
      (Y - if k = 0 then A₀.map Polynomial.C else 0) i j := by
  rw [nMat, Matrix.of_apply]
  simp

private lemma nMat_apply_last_of_ne (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X])
    {b₂ : Fin (k + 1)} (hb₂ : b₂ ≠ Fin.last k) (i j : α) :
    nMat k A₀ Y (Fin.last k, i) (b₂, j) =
      if (Fin.last k).val = b₂.val + 1 then -(1 : Matrix α α R[X]) i j else 0 := by
  rw [nMat, Matrix.of_apply]
  simp [hb₂, Ne.symm hb₂]

private lemma nMat_apply_of_ne_last_last (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X])
    {b₁ : Fin (k + 1)} (hb₁ : b₁ ≠ Fin.last k) (i j : α) :
    nMat k A₀ Y (b₁, i) (Fin.last k, j) =
      if b₁.val = 0 then -(A₀.map Polynomial.C) i j else 0 := by
  have hlt : b₁.val < k := Fin.val_lt_last hb₁
  have hsucc : b₁.val ≠ k + 1 := by omega
  rw [nMat, Matrix.of_apply]
  simp [hb₁, hsucc]

private lemma nMat_apply_of_ne_last_of_ne_last (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X])
    {b₁ b₂ : Fin (k + 1)} (hb₁ : b₁ ≠ Fin.last k) (hb₂ : b₂ ≠ Fin.last k) (i j : α) :
    nMat k A₀ Y (b₁, i) (b₂, j) =
      if b₁ = b₂ then ((Polynomial.X : R[X]) • (1 : Matrix α α R[X])) i j
      else if b₁.val = b₂.val + 1 then -(1 : Matrix α α R[X]) i j
      else 0 := by
  rw [nMat, Matrix.of_apply]
  simp [hb₁, hb₂]

private lemma nMat_X_smul_one [Fintype α] (k : ℕ) (A₀ : Matrix α α R) :
    nMat k A₀ ((Polynomial.X : R[X]) • (1 : Matrix α α R[X])) =
      (blockCompanion (Pi.single (Fin.last k) A₀)).charmatrix := by
  refine Matrix.ext fun ⟨b₁, i⟩ ⟨b₂, j⟩ ↦ ?_
  rw [Matrix.charmatrix_apply]
  by_cases hb₁ : b₁ = Fin.last k
  · subst hb₁
    by_cases hb₂ : b₂ = Fin.last k
    · subst hb₂
      rw [nMat_apply_last_last]
      by_cases hk : k = 0
      · subst hk
        have h0 : Fin.last 0 = (0 : Fin 1) := rfl
        rw [h0, blockCompanion_apply_zero, Pi.single_eq_same]
        by_cases hij : i = j
        · simp [hij]
        · simp [hij]
      · have h0 : (Fin.last k).val ≠ 0 := by simp [hk]
        have hsucc : (Fin.last k).val ≠ (Fin.last k).val + 1 := by omega
        rw [blockCompanion_apply_of_ne _ h0 hsucc]
        by_cases hij : i = j
        · simp [hk, hij]
        · simp [hk, hij]
    · rw [nMat_apply_last_of_ne _ _ _ hb₂]
      have hpair : (Fin.last k, i) ≠ (b₂, j) := fun h ↦ hb₂ (Prod.mk.inj h).1.symm
      rw [Matrix.diagonal_apply_ne _ hpair, zero_sub]
      have h0 : (Fin.last k).val ≠ 0 := by
        have hlt : b₂.val < k := Fin.val_lt_last hb₂
        simp
        omega
      split_ifs with hsucc
      · rw [blockCompanion_apply_succ_of_eq _ hsucc]
        by_cases hij : i = j
        · simp [Matrix.one_apply, hij]
        · simp [hij]
      · rw [blockCompanion_apply_of_ne _ h0 hsucc]
        simp
  · by_cases hb₂ : b₂ = Fin.last k
    · subst hb₂
      rw [nMat_apply_of_ne_last_last _ _ _ hb₁]
      have hpair : (b₁, i) ≠ (Fin.last k, j) := fun h ↦ hb₁ (Prod.mk.inj h).1
      rw [Matrix.diagonal_apply_ne _ hpair, zero_sub]
      split_ifs with h0
      · have hb₁0 : b₁ = 0 := Fin.ext h0
        subst hb₁0
        rw [blockCompanion_apply_zero, Pi.single_eq_same]
        simp
      · have hlt : b₁.val < k := Fin.val_lt_last hb₁
        have hsucc : b₁.val ≠ (Fin.last k).val + 1 := by
          simp
          omega
        rw [blockCompanion_apply_of_ne _ h0 hsucc]
        simp
    · rw [nMat_apply_of_ne_last_of_ne_last _ _ _ hb₁ hb₂]
      split_ifs with h12 hsucc
      · subst h12
        by_cases h0 : b₁.val = 0
        · have hb₁0 : b₁ = 0 := Fin.ext h0
          subst hb₁0
          rw [blockCompanion_apply_zero, Pi.single_eq_of_ne hb₁]
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]
        · have hsucc' : b₁.val ≠ b₁.val + 1 := by omega
          rw [blockCompanion_apply_of_ne _ h0 hsucc']
          by_cases hij : i = j
          · simp [hij]
          · simp [hij]
      · have hpair : (b₁, i) ≠ (b₂, j) := fun h ↦ h12 (Prod.mk.inj h).1
        rw [Matrix.diagonal_apply_ne _ hpair, zero_sub,
          blockCompanion_apply_succ_of_eq _ hsucc]
        by_cases hij : i = j
        · simp [Matrix.one_apply, hij]
        · simp [hij]
      · have hpair : (b₁, i) ≠ (b₂, j) := fun h ↦ h12 (Prod.mk.inj h).1
        rw [Matrix.diagonal_apply_ne _ hpair, zero_sub]
        by_cases h0 : b₁.val = 0
        · have hb₁0 : b₁ = 0 := Fin.ext h0
          subst hb₁0
          rw [blockCompanion_apply_zero, Pi.single_eq_of_ne hb₂]
          simp
        · rw [blockCompanion_apply_of_ne _ h0 hsucc]
          simp

private lemma det_nMat_zero [Fintype α] (A₀ : Matrix α α R) (Y : Matrix α α R[X]) :
    (nMat 0 A₀ Y).det = (Y - A₀.map Polynomial.C).det := by
  let e₀ : α ≃ Fin 1 × α := uniqueProdEquiv (Fin 1) α
  have hsub : (nMat 0 A₀ Y).submatrix e₀ e₀ = Y - A₀.map Polynomial.C := by
    refine Matrix.ext fun i j ↦ ?_
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    change nMat 0 A₀ Y (0, i) (0, j) = _
    rw [h0, nMat_apply_last_last]
    simp
  rw [← Matrix.det_reindex_self e₀.symm (nMat 0 A₀ Y), Matrix.reindex_apply,
    Equiv.symm_symm, hsub]

private noncomputable def colSwapAdd (k : ℕ) (Y : Matrix α α R[X]) :
    Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X] :=
  let bPrev : Fin (k + 2) := (Fin.last k).castSucc
  let bLast : Fin (k + 2) := Fin.last (k + 1)
  Matrix.of fun p q ↦
    if p.1 = bPrev ∧ q.1 = bPrev then Y p.2 q.2
    else if p.1 = bPrev ∧ q.1 = bLast then (1 : Matrix α α R[X]) p.2 q.2
    else if p.1 = bLast ∧ q.1 = bPrev then (1 : Matrix α α R[X]) p.2 q.2
    else if p.1 = bLast ∧ q.1 = bLast then 0
    else if p.1 = q.1 then (1 : Matrix α α R[X]) p.2 q.2
    else 0

private lemma colSwapAdd_apply_other (k : ℕ) (Y : Matrix α α R[X])
    {c : Fin (k + 1)} (hc : c ≠ Fin.last k) (b : Fin (k + 2)) (l j : α) :
    colSwapAdd k Y (b, l) (c.castSucc, j) =
      if b = c.castSucc then (1 : Matrix α α R[X]) l j else 0 := by
  have hc1 : c.castSucc ≠ (Fin.last k).castSucc := fun h ↦ hc (Fin.castSucc_inj.mp h)
  have hc2 : c.castSucc ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  rw [colSwapAdd, Matrix.of_apply]
  simp [hc1, hc2]

private lemma colSwapAdd_apply_prev (k : ℕ) (Y : Matrix α α R[X])
    (b : Fin (k + 2)) (l j : α) :
    colSwapAdd k Y (b, l) ((Fin.last k).castSucc, j) =
      if b = (Fin.last k).castSucc then Y l j
      else if b = Fin.last (k + 1) then (1 : Matrix α α R[X]) l j else 0 := by
  have hne : (Fin.last k).castSucc ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  by_cases hb1 : b = (Fin.last k).castSucc
  · subst hb1
    rw [colSwapAdd, Matrix.of_apply]
    simp
  · by_cases hb2 : b = Fin.last (k + 1)
    · subst hb2
      rw [colSwapAdd, Matrix.of_apply]
      simp [hne.symm]
    · rw [colSwapAdd, Matrix.of_apply]
      simp [hb1, hb2]

private lemma colSwapAdd_apply_last (k : ℕ) (Y : Matrix α α R[X])
    (b : Fin (k + 2)) (l j : α) :
    colSwapAdd k Y (b, l) (Fin.last (k + 1), j) =
      if b = (Fin.last k).castSucc then (1 : Matrix α α R[X]) l j else 0 := by
  have hne : (Fin.last k).castSucc ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  by_cases hb1 : b = (Fin.last k).castSucc
  · subst hb1
    rw [colSwapAdd, Matrix.of_apply]
    simp [hne.symm]
  · by_cases hb2 : b = Fin.last (k + 1)
    · subst hb2
      rw [colSwapAdd, Matrix.of_apply]
      simp [hne.symm]
    · rw [colSwapAdd, Matrix.of_apply]
      simp [hb1, hb2]

variable [Fintype α]

private lemma mul_colSwapAdd_other (k : ℕ)
    (N : Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X])
    (Y : Matrix α α R[X]) {c₂ : Fin (k + 1)} (hc₂ : c₂ ≠ Fin.last k)
    (b₁ : Fin (k + 2)) (i j : α) :
    (N * colSwapAdd k Y) (b₁, i) (c₂.castSucc, j) = N (b₁, i) (c₂.castSucc, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [colSwapAdd_apply_other k Y hc₂, mul_ite, sum_mul_one_apply]

private lemma mul_colSwapAdd_prev (k : ℕ)
    (N : Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X])
    (Y : Matrix α α R[X]) (b₁ : Fin (k + 2)) (i j : α) :
    (N * colSwapAdd k Y) (b₁, i) ((Fin.last k).castSucc, j) =
      ((Matrix.of fun r s ↦ N (b₁, r) ((Fin.last k).castSucc, s)) * Y) i j +
        N (b₁, i) (Fin.last (k + 1), j) := by
  have hne : (Fin.last k).castSucc ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [colSwapAdd_apply_prev k Y]
  have hsum : ∀ l : α,
      (∑ b : Fin (k + 2), N (b₁, i) (b, l) *
        (if b = (Fin.last k).castSucc then Y l j
          else if b = Fin.last (k + 1) then (1 : Matrix α α R[X]) l j else 0)) =
        N (b₁, i) ((Fin.last k).castSucc, l) * Y l j +
          N (b₁, i) (Fin.last (k + 1), l) * (1 : Matrix α α R[X]) l j := by
    intro l
    rw [sum_fin_eq_add _ hne]
    · simp [hne.symm]
    · intro b hb1 hb2
      simp [hb1, hb2]
  simp_rw [hsum, Finset.sum_add_distrib]
  rw [sum_mul_one_apply (fun l ↦ N (b₁, i) (Fin.last (k + 1), l)) j]
  rfl

private lemma mul_colSwapAdd_last (k : ℕ)
    (N : Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X])
    (Y : Matrix α α R[X]) (b₁ : Fin (k + 2)) (i j : α) :
    (N * colSwapAdd k Y) (b₁, i) (Fin.last (k + 1), j) =
      N (b₁, i) ((Fin.last k).castSucc, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp [colSwapAdd_apply_last k Y, mul_ite, sum_mul_one_apply]

private lemma det_colSwapAdd (k : ℕ) (Y : Matrix α α R[X]) :
    (colSwapAdd k Y).det = (-1 : R[X]) ^ Fintype.card α := by
  let e₂ : (Fin k × α) ⊕ (Fin 2 × α) ≃ Fin (k + 2) × α :=
    (Equiv.sumProdDistrib (Fin k) (Fin 2) α).symm.trans
      ((finSumFinEquiv (m := k) (n := 2)).prodCongr (Equiv.refl α))
  let e₁₁ : α ⊕ α ≃ Fin 2 × α :=
    ((uniqueProdEquiv (Fin 1) α).sumCongr (uniqueProdEquiv (Fin 1) α)).trans
      ((Equiv.sumProdDistrib (Fin 1) (Fin 1) α).symm.trans
        ((finSumFinEquiv (m := 1) (n := 1)).prodCongr (Equiv.refl α)))
  let B₂ : Matrix (Fin 2 × α) (Fin 2 × α) R[X] :=
    (Matrix.fromBlocks Y (1 : Matrix α α R[X]) (1 : Matrix α α R[X]) 0).submatrix
      e₁₁.symm e₁₁.symm
  have hB₂_eq : B₂.submatrix e₁₁ e₁₁ =
      Matrix.fromBlocks Y (1 : Matrix α α R[X]) (1 : Matrix α α R[X]) 0 := by
    refine Matrix.ext fun p q ↦ ?_
    rcases p with i | i
    · rcases q with j | j
      · simp [B₂]
      · simp [B₂]
    · rcases q with j | j
      · simp [B₂]
      · simp [B₂]
  have hp0 : finSumFinEquiv (Sum.inr ⟨0, by decide⟩ : Fin k ⊕ Fin 2) =
      (Fin.last k).castSucc := by
    ext
    simp
  have hp1 : finSumFinEquiv (Sum.inr ⟨1, by decide⟩ : Fin k ⊕ Fin 2) =
      Fin.last (k + 1) := by
    ext
    simp
  have hne_prev_last : (Fin.last k).castSucc ≠ Fin.last (k + 1) := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have hcast_eq : ∀ c : Fin k, finSumFinEquiv (Sum.inl c : Fin k ⊕ Fin 2) =
      (Fin.castAdd 1 c).castSucc := by
    intro c
    ext
    rfl
  have hcast_ne_last : ∀ c : Fin k, (Fin.castAdd 1 c : Fin (k + 1)) ≠ Fin.last k := by
    intro c h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hinl_ne_prev : ∀ c : Fin k, finSumFinEquiv (Sum.inl c : Fin k ⊕ Fin 2) ≠
      (Fin.last k).castSucc := by
    intro c h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hinl_ne_last : ∀ c : Fin k, finSumFinEquiv (Sum.inl c : Fin k ⊕ Fin 2) ≠
      Fin.last (k + 1) := by
    intro c h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  have hsub : (colSwapAdd k Y).submatrix e₂ e₂ =
      Matrix.fromBlocks (1 : Matrix (Fin k × α) (Fin k × α) R[X]) 0 0 B₂ := by
    refine Matrix.ext fun p q ↦ ?_
    rcases p with ⟨c₁, i⟩ | ⟨d₁, i⟩
    · rcases q with ⟨c₂, j⟩ | ⟨d₂, j⟩
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
        change colSwapAdd k Y (finSumFinEquiv (Sum.inl c₁), i)
          (finSumFinEquiv (Sum.inl c₂), j) = _
        rw [hcast_eq c₂, colSwapAdd_apply_other k Y (hcast_ne_last c₂)]
        have hfin : (Fin.castAdd 2 c₁ = (Fin.castAdd 1 c₂).castSucc) ↔ c₁ = c₂ := by
          refine ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ ?_⟩
          subst h
          ext
          simp
        by_cases hc : c₁ = c₂
        · subst hc
          by_cases hij : i = j
          · simp [hfin, Matrix.one_apply, hij]
          · simp [hfin, hij]
        · by_cases hij : i = j
          · simp [hfin, hc, hij]
          · simp [hfin, hc, hij]
      · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        change colSwapAdd k Y (finSumFinEquiv (Sum.inl c₁), i)
          (finSumFinEquiv (Sum.inr d₂), j) = 0
        fin_cases d₂
        · dsimp only
          rw [hp0, colSwapAdd_apply_prev]
          split_ifs with h1 h2
          · exact absurd h1 (hinl_ne_prev c₁)
          · exact absurd h2 (hinl_ne_last c₁)
          · rfl
        · dsimp only
          rw [hp1, colSwapAdd_apply_last]
          split_ifs with h1
          · exact absurd h1 (hinl_ne_prev c₁)
          · rfl
    · rcases q with ⟨c₂, j⟩ | ⟨d₂, j⟩
      · have hne : finSumFinEquiv (Sum.inr d₁ : Fin k ⊕ Fin 2) ≠
            (Fin.castAdd 1 c₂).castSucc := by
          intro h
          have hv := congrArg Fin.val h
          simp at hv
          omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        change colSwapAdd k Y (finSumFinEquiv (Sum.inr d₁), i)
          (finSumFinEquiv (Sum.inl c₂), j) = 0
        rw [hcast_eq c₂, colSwapAdd_apply_other k Y (hcast_ne_last c₂)]
        split_ifs with h1
        · exact absurd h1 hne
        · rfl
      · have he_u0 : ∀ x : α, e₁₁.symm (0, x) = Sum.inl x := by
          intro x
          apply e₁₁.injective
          rw [e₁₁.apply_symm_apply]
          ext
          · rfl
          · rfl
        have he_u1 : ∀ x : α, e₁₁.symm (1, x) = Sum.inr x := by
          intro x
          apply e₁₁.injective
          rw [e₁₁.apply_symm_apply]
          ext
          · rfl
          · rfl
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂]
        change colSwapAdd k Y (finSumFinEquiv (Sum.inr d₁), i)
          (finSumFinEquiv (Sum.inr d₂), j) = B₂ (d₁, i) (d₂, j)
        fin_cases d₁
        · fin_cases d₂
          · dsimp only
            rw [hp0, colSwapAdd_apply_prev]
            simp [B₂, he_u0]
          · dsimp only
            rw [hp0, hp1, colSwapAdd_apply_last]
            simp [B₂, he_u0, he_u1]
        · fin_cases d₂
          · dsimp only
            rw [hp1, hp0, colSwapAdd_apply_prev]
            simp [hne_prev_last.symm, B₂, he_u0, he_u1]
          · dsimp only
            rw [hp1, colSwapAdd_apply_last]
            simp [hne_prev_last.symm, B₂, he_u1]
  rw [← Matrix.det_reindex_self e₂.symm (colSwapAdd k Y), Matrix.reindex_apply, Equiv.symm_symm,
    hsub, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul,
    ← Matrix.det_reindex_self e₁₁.symm B₂, Matrix.reindex_apply, Equiv.symm_symm, hB₂_eq,
    Matrix.det_fromBlocks_of_commute_bottom (Commute.one_left 0)]
  simp [Matrix.det_neg]

private lemma det_nMat_succ (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X]) :
    (nMat (k + 1) A₀ Y).det = (nMat k A₀ ((Polynomial.X : R[X]) • Y)).det := by
  let bPrev : Fin (k + 2) := (Fin.last k).castSucc
  let bLast : Fin (k + 2) := Fin.last (k + 1)
  have hprev_ne_last : bPrev ≠ bLast := by
    intro h
    have hv := congrArg Fin.val h
    simp [bPrev, bLast] at hv
  have hcast_ne_last : ∀ c : Fin (k + 1), c.castSucc ≠ bLast := by
    intro c h
    have hv := congrArg Fin.val h
    simp [bLast] at hv
    omega
  let M : Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X] := nMat (k + 1) A₀ Y
  let C : Matrix (Fin (k + 2) × α) (Fin (k + 2) × α) R[X] := colSwapAdd k Y
  let e₁ : (Fin (k + 1) × α) ⊕ (Fin 1 × α) ≃ Fin (k + 2) × α :=
    (Equiv.sumProdDistrib (Fin (k + 1)) (Fin 1) α).symm.trans
      ((finSumFinEquiv (m := k + 1) (n := 1)).prodCongr (Equiv.refl α))
  have he_inl : ∀ (c : Fin (k + 1)) (i : α), e₁ (Sum.inl (c, i)) = (c.castSucc, i) := by
    intro c i
    ext
    · simp [e₁, finSumFinEquiv]
    · simp [e₁, finSumFinEquiv]
  have he_inr : ∀ (z : Fin 1) (i : α), e₁ (Sum.inr (z, i)) = (bLast, i) := by
    intro z i
    ext
    · simp [e₁, bLast, finSumFinEquiv, Subsingleton.elim z 0]
    · simp [e₁, finSumFinEquiv, Subsingleton.elim z 0]
  let eUnit : α ≃ Fin 1 × α := uniqueProdEquiv (Fin 1) α
  let D_br : Matrix (Fin 1 × α) (Fin 1 × α) R[X] :=
    (-(1 : Matrix α α R[X])).submatrix eUnit.symm eUnit.symm
  let B_ur : Matrix (Fin (k + 1) × α) (Fin 1 × α) R[X] :=
    (M * C).submatrix (fun p ↦ e₁ (Sum.inl p)) (fun q ↦ e₁ (Sum.inr q))
  have hD_br : D_br.submatrix eUnit eUnit = -(1 : Matrix α α R[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    simp [D_br]
  have hprod : (M * C).submatrix e₁ e₁ =
      Matrix.fromBlocks (nMat k A₀ ((Polynomial.X : R[X]) • Y)) B_ur 0 D_br := by
    refine Matrix.ext fun p q ↦ ?_
    rcases p with ⟨c₁, i⟩ | ⟨z₁, i⟩
    · rcases q with ⟨c₂, j⟩ | ⟨z₂, j⟩
      · simp only [Matrix.submatrix_apply, he_inl, Matrix.fromBlocks_apply₁₁]
        by_cases hc₂ : c₂ = Fin.last k
        · subst hc₂
          rw [mul_colSwapAdd_prev k M Y c₁.castSucc i j]
          by_cases hc₁ : c₁ = Fin.last k
          · subst hc₁
            have hblk1 : (Matrix.of fun r s ↦
                M ((Fin.last k).castSucc, r) ((Fin.last k).castSucc, s)) =
                (Polynomial.X : R[X]) • (1 : Matrix α α R[X]) := by
              refine Matrix.ext fun r s ↦ ?_
              change nMat (k + 1) A₀ Y (bPrev, r) (bPrev, s) = _
              rw [nMat_apply_of_ne_last_of_ne_last _ _ _ hprev_ne_last hprev_ne_last]
              dsimp only [bPrev]
              simp
            rw [hblk1, Matrix.smul_mul, Matrix.one_mul, nMat_apply_last_last]
            change ((Polynomial.X : R[X]) • Y) i j +
              nMat (k + 1) A₀ Y (bPrev, i) (bLast, j) = _
            rw [nMat_apply_of_ne_last_last _ _ _ hprev_ne_last]
            by_cases hk : k = 0
            · subst hk
              simp [bPrev, Matrix.sub_apply, sub_eq_add_neg]
            · have h0 : bPrev.val ≠ 0 := by simp [bPrev, hk]
              simp [h0, hk]
          · have hc₁_lt : c₁.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c₁.isLt)
              (Fin.val_ne_of_ne hc₁)
            have hblk1 : (Matrix.of fun r s ↦
                M (c₁.castSucc, r) ((Fin.last k).castSucc, s)) = 0 := by
              refine Matrix.ext fun r s ↦ ?_
              change nMat (k + 1) A₀ Y (c₁.castSucc, r) (bPrev, s) = 0
              rw [nMat_apply_of_ne_last_of_ne_last _ _ _ (hcast_ne_last c₁) hprev_ne_last]
              simp only [bPrev, Fin.castSucc_inj, hc₁, ↓reduceIte, Fin.val_castSucc, Fin.val_last]
              have hne_s : c₁.val ≠ k + 1 := by omega
              simp [hne_s]
            rw [hblk1, Matrix.zero_mul, Matrix.zero_apply, zero_add]
            change nMat (k + 1) A₀ Y (c₁.castSucc, i) (bLast, j) = _
            rw [nMat_apply_of_ne_last_last _ _ _ (hcast_ne_last c₁),
              nMat_apply_of_ne_last_last _ _ _ hc₁]
            rfl
        · rw [mul_colSwapAdd_other k M Y hc₂ c₁.castSucc i j]
          by_cases hc₁ : c₁ = Fin.last k
          · subst hc₁
            change nMat (k + 1) A₀ Y (bPrev, i) (c₂.castSucc, j) = _
            rw [nMat_apply_of_ne_last_of_ne_last _ _ _ hprev_ne_last (hcast_ne_last c₂),
              nMat_apply_last_of_ne _ _ _ hc₂]
            simp [bPrev, Ne.symm hc₂]
          · change nMat (k + 1) A₀ Y (c₁.castSucc, i) (c₂.castSucc, j) = _
            rw [nMat_apply_of_ne_last_of_ne_last _ _ _ (hcast_ne_last c₁) (hcast_ne_last c₂),
              nMat_apply_of_ne_last_of_ne_last _ _ _ hc₁ hc₂]
            by_cases h12 : c₁ = c₂
            · subst h12
              simp
            · by_cases hsucc : c₁.val = c₂.val + 1
              · simp [h12, hsucc]
              · simp [h12, hsucc]
      · rfl
    · rcases q with ⟨c₂, j⟩ | ⟨z₂, j⟩
      · simp only [Matrix.submatrix_apply, he_inr, he_inl, Matrix.fromBlocks_apply₂₁,
          Matrix.zero_apply]
        by_cases hc₂ : c₂ = Fin.last k
        · subst hc₂
          rw [mul_colSwapAdd_prev k M Y bLast i j]
          have hblk1 : (Matrix.of fun r s ↦ M (bLast, r) ((Fin.last k).castSucc, s)) =
              -(1 : Matrix α α R[X]) := by
            refine Matrix.ext fun r s ↦ ?_
            change nMat (k + 1) A₀ Y (bLast, r) (bPrev, s) = _
            rw [nMat_apply_last_of_ne _ _ _ hprev_ne_last]
            dsimp only [bPrev, bLast]
            split_ifs with h1
            · rfl
            · exfalso
              apply h1
              simp
          rw [hblk1, Matrix.neg_mul, Matrix.one_mul, Matrix.neg_apply]
          change -Y i j + nMat (k + 1) A₀ Y (bLast, i) (bLast, j) = 0
          rw [nMat_apply_last_last]
          simp
        · rw [mul_colSwapAdd_other k M Y hc₂ bLast i j]
          have hc₂_lt : c₂.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c₂.isLt)
            (Fin.val_ne_of_ne hc₂)
          change nMat (k + 1) A₀ Y (bLast, i) (c₂.castSucc, j) = 0
          rw [nMat_apply_last_of_ne _ _ _ (hcast_ne_last c₂)]
          split_ifs with h1
          · exfalso
            simp at h1
            omega
          · rfl
      · have hu1 : eUnit.symm (z₁, i) = i := rfl
        have hu2 : eUnit.symm (z₂, j) = j := rfl
        simp only [Matrix.submatrix_apply, he_inr, Matrix.fromBlocks_apply₂₂]
        rw [mul_colSwapAdd_last k M Y bLast i j]
        change nMat (k + 1) A₀ Y (bLast, i) (bPrev, j) = _
        rw [nMat_apply_last_of_ne _ _ _ hprev_ne_last]
        simp [bPrev, D_br, hu1, hu2]
  have hdet_prod : (M * C).det =
      (nMat k A₀ ((Polynomial.X : R[X]) • Y)).det * (-1 : R[X]) ^ Fintype.card α := by
    rw [← Matrix.det_reindex_self e₁.symm (M * C), Matrix.reindex_apply, Equiv.symm_symm,
      hprod, Matrix.det_fromBlocks_zero₂₁,
      ← Matrix.det_reindex_self eUnit.symm D_br, Matrix.reindex_apply, Equiv.symm_symm, hD_br]
    simp [Matrix.det_neg]
  rw [Matrix.det_mul, det_colSwapAdd k Y] at hdet_prod
  have hunit : ((-1 : R[X]) ^ Fintype.card α) * ((-1 : R[X]) ^ Fintype.card α) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  change M.det = (nMat k A₀ ((Polynomial.X : R[X]) • Y)).det
  rw [← mul_one M.det, ← hunit, ← mul_assoc, hdet_prod, mul_assoc, hunit, mul_one]

private lemma det_nMat (k : ℕ) (A₀ : Matrix α α R) (Y : Matrix α α R[X]) :
    (nMat k A₀ Y).det = ((Polynomial.X : R[X]) ^ k • Y - A₀.map Polynomial.C).det := by
  induction k generalizing Y with
  | zero => rw [det_nMat_zero, pow_zero, one_smul]
  | succ k ih => rw [det_nMat_succ, ih, smul_smul, ← pow_succ]

private lemma charpoly_blockCompanion_single_last (k : ℕ) (A₀ : Matrix α α R) :
    (blockCompanion (Pi.single (Fin.last k) A₀)).charpoly =
      A₀.charpoly.comp ((Polynomial.X : R[X]) ^ (k + 1)) := by
  rw [Matrix.charpoly, ← nMat_X_smul_one, det_nMat, smul_smul, ← pow_succ,
    charpoly_comp_eq_det]
  congr 1
  ext i j : 2
  by_cases hij : i = j
  · simp [Matrix.scalar_apply, hij]
  · simp [Matrix.scalar_apply, hij]

/-- **Characteristic polynomial of a single-block companion matrix**:
for any commutative ring `R`, index `idx : Fin (m + 1)`, and `A₀ : Matrix α α R`, the
characteristic polynomial of `blockCompanion (Pi.single idx A₀)` equals
`X ^ (|α| * (m - idx.val)) * A₀.charpoly.comp (X ^ (idx.val + 1))`. -/
theorem charpoly_blockCompanion_single {m : ℕ} (idx : Fin (m + 1)) (A₀ : Matrix α α R) :
    (blockCompanion (Pi.single idx A₀)).charpoly =
      (Polynomial.X : R[X]) ^ (Fintype.card α * (m - idx.val)) *
        A₀.charpoly.comp ((Polynomial.X : R[X]) ^ (idx.val + 1)) := by
  induction m with
  | zero =>
    have hidx : idx = Fin.last 0 := Fin.ext (by omega)
    rw [hidx, charpoly_blockCompanion_single_last]
    simp
  | succ m ih =>
    by_cases hlast : idx = Fin.last (m + 1)
    · subst hlast
      simp [charpoly_blockCompanion_single_last]
    · have hlt : idx.val < m + 1 := Fin.val_lt_last hlast
      obtain ⟨idx', hidx_eq⟩ : ∃ idx' : Fin (m + 1), idx = idx'.castSucc := by
        refine ⟨⟨idx.val, hlt⟩, ?_⟩
        ext
        rfl
      subst hidx_eq
      let e₁ : (Fin (m + 1) × α) ⊕ (Fin 1 × α) ≃ Fin (m + 2) × α :=
        (Equiv.sumProdDistrib (Fin (m + 1)) (Fin 1) α).symm.trans
          ((finSumFinEquiv (m := m + 1) (n := 1)).prodCongr (Equiv.refl α))
      let B_bl : Matrix (Fin 1 × α) (Fin (m + 1) × α) R :=
        (blockCompanion (Pi.single idx'.castSucc A₀)).submatrix
          (fun p ↦ e₁ (Sum.inr p)) (fun q ↦ e₁ (Sum.inl q))
      have he_inl : ∀ (c : Fin (m + 1)) (i : α), e₁ (Sum.inl (c, i)) = (c.castSucc, i) := by
        intro c i
        ext
        · simp [e₁, finSumFinEquiv]
        · simp [e₁, finSumFinEquiv]
      have he_inr : ∀ (z : Fin 1) (i : α), e₁ (Sum.inr (z, i)) = (Fin.last (m + 1), i) := by
        intro z i
        ext
        · simp [e₁, finSumFinEquiv, Subsingleton.elim z 0]
        · simp [e₁, finSumFinEquiv, Subsingleton.elim z 0]
      have hsub :
          (blockCompanion (Pi.single idx'.castSucc A₀)).submatrix e₁ e₁ =
            Matrix.fromBlocks (blockCompanion (Pi.single idx' A₀)) 0 B_bl 0 := by
        ext p q
        rcases p with ⟨c₁, i⟩ | ⟨z₁, i⟩
        · rcases q with ⟨c₂, j⟩ | ⟨z₂, j⟩
          · simp only [Matrix.submatrix_apply, he_inl, Matrix.fromBlocks_apply₁₁]
            by_cases hc0 : c₁.val = 0
            · have hc1 : c₁ = 0 := Fin.ext hc0
              subst hc1
              simp only [Fin.castSucc_zero, blockCompanion_apply_zero]
              by_cases hc2 : c₂ = idx'
              · subst hc2
                simp
              · have hc2' : c₂.castSucc ≠ idx'.castSucc :=
                  fun h ↦ hc2 (Fin.castSucc_inj.mp h)
                simp [hc2, hc2']
            · by_cases hsucc : c₁.val = c₂.val + 1
              · have hsucc' : c₁.castSucc.val = c₂.castSucc.val + 1 := hsucc
                simp [blockCompanion_apply_succ_of_eq _ hsucc,
                  blockCompanion_apply_succ_of_eq _ hsucc']
              · have hc0' : c₁.castSucc.val ≠ 0 := hc0
                have hsucc' : c₁.castSucc.val ≠ c₂.castSucc.val + 1 := hsucc
                simp [blockCompanion_apply_of_ne _ hc0 hsucc,
                  blockCompanion_apply_of_ne _ hc0' hsucc']
          · simp only [Matrix.submatrix_apply, he_inl, he_inr, Matrix.fromBlocks_apply₁₂]
            by_cases hc0 : c₁.val = 0
            · have hc1 : c₁ = 0 := Fin.ext hc0
              subst hc1
              have hne : Fin.last (m + 1) ≠ idx'.castSucc := by
                intro h
                have hv := congrArg Fin.val h
                simp at hv
                omega
              simp [hne]
            · have hc0' : c₁.castSucc.val ≠ 0 := hc0
              have hsucc' : c₁.castSucc.val ≠ (Fin.last (m + 1)).val + 1 := by
                simp
                omega
              exact blockCompanion_apply_of_ne _ hc0' hsucc' i j
        · rcases q with ⟨c₂, j⟩ | ⟨z₂, j⟩
          · rfl
          · simp only [Matrix.submatrix_apply, he_inr, Matrix.fromBlocks_apply₂₂,
              Matrix.zero_apply]
            have h0 : (Fin.last (m + 1)).val ≠ 0 := by simp
            have hsucc : (Fin.last (m + 1)).val ≠ (Fin.last (m + 1)).val + 1 := by omega
            exact blockCompanion_apply_of_ne _ h0 hsucc i j
      have hreindex :
          (blockCompanion (Pi.single idx'.castSucc A₀)).charpoly =
            ((blockCompanion (Pi.single idx'.castSucc A₀)).submatrix e₁ e₁).charpoly := by
        simpa [Matrix.reindex_apply] using
          (Matrix.charpoly_reindex e₁.symm (blockCompanion (Pi.single idx'.castSucc A₀))).symm
      rw [hreindex, hsub, Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_zero, ih idx']
      have hcard : Fintype.card (Fin 1 × α) = Fintype.card α := by simp
      have hexp : Fintype.card α * (m - idx'.val) + Fintype.card α =
          Fintype.card α * (m + 1 - idx'.castSucc.val) := by
        have hle : idx'.val ≤ m := Nat.lt_succ_iff.mp idx'.isLt
        have hsub_eq : m + 1 - idx'.val = (m - idx'.val) + 1 := by omega
        simp [hsub_eq, Nat.mul_add]
      rw [hcard, mul_right_comm, ← pow_add, hexp]
      rfl

end BlockCompanionCharpoly

/-! ### 3. Stability and Spectral Radius of Delay-Augmented Matrices -/

section AugmentedStability

private lemma exists_mem_spectrum_complex_aug {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (M : Matrix ι ι ℂ) : (spectrum ℂ M).Nonempty := by
  have hdeg : M.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (Matrix.charpoly_monic M).ne_zero,
      Matrix.charpoly_natDegree_eq_dim]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root M.charpoly hdeg
  exact ⟨μ, Matrix.mem_spectrum_iff_isRoot_charpoly.mpr hμ⟩

private lemma le_spectralRadius_of_mem_complex_aug {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} {μ : ℂ} (hμ : μ ∈ spectrum ℂ M) :
    (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
  rw [spectralRadius_eq_of_unital]
  exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ M) ↦ (‖z‖₊ : ℝ≥0∞)) μ hμ

/-- Under uniform link delays `τ i j = r` with `r ≤ τBar`, the characteristic polynomial of
`delayAugmentedMatrix A τ τBar` factors as
`X ^ (N * (τBar - r)) * A.charpoly.comp (X ^ (r + 1))`. -/
theorem charpoly_delayAugmented_of_uniform {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {τ : Fin N → Fin N → ℕ} {r τBar : ℕ} (hτ : ∀ i j, τ i j = r) (hr : r ≤ τBar) :
    (delayAugmentedMatrix A τ τBar).charpoly =
      (Polynomial.X : ℝ[X]) ^ (N * (τBar - r)) *
        A.charpoly.comp ((Polynomial.X : ℝ[X]) ^ (r + 1)) := by
  let idx : Fin (τBar + 1) := ⟨r, Nat.lt_succ_of_le hr⟩
  have hblocks : (fun s : Fin (τBar + 1) ↦ delaySplitMatrix A τ s.val) = Pi.single idx A := by
    ext s i j
    by_cases hs : s = idx
    · subst hs
      simp [idx, hτ i j]
    · have hne : s.val ≠ r := fun h ↦ hs (Fin.ext h)
      simp [hs, hτ i j, hne.symm]
  rw [delayAugmentedMatrix_def, hblocks, charpoly_blockCompanion_single]
  simp [idx]

private lemma mem_spectrum_delayAugmented_of_uniform_iff {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    {τ : Fin N → Fin N → ℕ} {r τBar : ℕ} (hτ : ∀ i j, τ i j = r) (hr : r ≤ τBar) (μ : ℂ) :
    μ ∈ spectrum ℂ ((delayAugmentedMatrix A τ τBar).map Complex.ofRealHom) ↔
      (N * (τBar - r) ≠ 0 ∧ μ = 0) ∨ μ ^ (r + 1) ∈ spectrum ℂ (A.map Complex.ofRealHom) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.mem_spectrum_iff_isRoot_charpoly,
    Polynomial.IsRoot, Polynomial.IsRoot, Matrix.charpoly_map, Matrix.charpoly_map,
    charpoly_delayAugmented_of_uniform A hτ hr, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_comp, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_comp,
    Polynomial.eval_pow, Polynomial.eval_X, mul_eq_zero, pow_eq_zero_iff']
  tauto

/-- Under uniform link delays `τ i j = r` with `r ≤ τBar`, `delayAugmentedMatrix A τ τBar` is
Schur stable whenever `A` is Schur stable. -/
theorem isSchurStable_delayAugmented_of_uniform {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {τ : Fin N → Fin N → ℕ} {r τBar : ℕ} (hτ : ∀ i j, τ i j = r) (hr : r ≤ τBar)
    (hA : A.IsSchurStable) :
    (delayAugmentedMatrix A τ τBar).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hA ⊢
  intro μ hμ
  rcases (mem_spectrum_delayAugmented_of_uniform_iff A hτ hr μ).mp hμ with ⟨_, rfl⟩ | hpow
  · simp
  · have hlt : ‖μ ^ (r + 1)‖ < 1 := hA (μ ^ (r + 1)) hpow
    rw [norm_pow] at hlt
    by_contra! hge
    exact hlt.not_ge (one_le_pow₀ hge)

/-- Under uniform link delays `τ i j = r` with `r ≤ τBar` and `0 < N`, the real spectral radius
of `delayAugmentedMatrix A τ τBar` equals `ρ(A) ^ (1 / (r + 1))`. -/
theorem spectralRadius_delayAugmented_of_uniform {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) {τ : Fin N → Fin N → ℕ} {r τBar : ℕ}
    (hτ : ∀ i j, τ i j = r) (hr : r ≤ τBar) :
    (spectralRadius ℂ ((delayAugmentedMatrix A τ τBar).map Complex.ofRealHom)).toReal =
      (spectralRadius ℂ (A.map Complex.ofRealHom)).toReal ^ ((1 : ℝ) / ((r : ℝ) + 1)) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let _ : NormedRing (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin N) (Fin N) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedRing (Matrix (Fin (τBar + 1) × Fin N) (Fin (τBar + 1) × Fin N) ℂ) :=
    Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix (Fin (τBar + 1) × Fin N) (Fin (τBar + 1) × Fin N) ℂ) :=
    Matrix.linftyOpNormedAlgebra
  let Aℂ : Matrix (Fin N) (Fin N) ℂ := A.map Complex.ofRealHom
  let Abarℂ : Matrix (Fin (τBar + 1) × Fin N) (Fin (τBar + 1) × Fin N) ℂ :=
    (delayAugmentedMatrix A τ τBar).map Complex.ofRealHom
  let exp : ℝ := (1 : ℝ) / ((r : ℝ) + 1)
  have hexp_pos : 0 < exp := by
    dsimp [exp]
    positivity
  have hr1_ne : ((r : ℝ) + 1) ≠ 0 := by positivity
  obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex_aug Abarℂ)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty
    (exists_mem_spectrum_complex_aug Aℂ)
  have hρA_eq : (spectralRadius ℂ Aℂ).toReal = ‖lam‖ := by
    rw [← hlam_eq, ENNReal.coe_toReal, coe_nnNorm]
  have hρBar_eq : (spectralRadius ℂ Abarℂ).toReal = ‖μ‖ := by
    rw [← hμ_eq, ENNReal.coe_toReal, coe_nnNorm]
  have hcancel : ∀ x : ℝ, 0 ≤ x → (x ^ (r + 1)) ^ exp = x := fun x hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    have hmul : ((r + 1 : ℕ) : ℝ) * exp = 1 := by
      dsimp [exp]
      push_cast
      field_simp [hr1_ne]
    rw [hmul, Real.rpow_one]
  refine le_antisymm ?_ ?_
  · rcases (mem_spectrum_delayAugmented_of_uniform_iff A hτ hr μ).mp hμ_mem with
      ⟨_, rfl⟩ | hpow
    · rw [hρBar_eq, norm_zero]
      exact Real.rpow_nonneg ENNReal.toReal_nonneg exp
    · have hle_lam : ‖μ ^ (r + 1)‖ ≤ ‖lam‖ := by
        have h1 : (‖μ ^ (r + 1)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Aℂ :=
          le_spectralRadius_of_mem_complex_aug hpow
        rwa [← hlam_eq, ENNReal.coe_le_coe] at h1
      rw [norm_pow] at hle_lam
      rw [hρBar_eq, hρA_eq, ← hcancel ‖μ‖ (norm_nonneg μ)]
      exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg μ) _) hle_lam hexp_pos.le
  · obtain ⟨ξ, hξ_pow⟩ := IsAlgClosed.exists_pow_nat_eq lam (Nat.succ_pos r)
    have hξ_mem : ξ ∈ spectrum ℂ Abarℂ :=
      (mem_spectrum_delayAugmented_of_uniform_iff A hτ hr ξ).mpr (Or.inr (hξ_pow ▸ hlam_mem))
    have hle_μ : ‖ξ‖ ≤ ‖μ‖ := by
      have h1 : (‖ξ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ Abarℂ :=
        le_spectralRadius_of_mem_complex_aug hξ_mem
      rwa [← hμ_eq, ENNReal.coe_le_coe] at h1
    have hlam_le : ‖lam‖ ≤ ‖μ‖ ^ (r + 1) := by
      rw [← hξ_pow, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg ξ) hle_μ (r + 1)
    rw [hρA_eq, hρBar_eq, ← hcancel ‖μ‖ (norm_nonneg μ)]
    exact Real.rpow_le_rpow (norm_nonneg lam) hlam_le hexp_pos.le

private lemma perronRoot_delayAugmented_le_rpow_of_gt {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsEntrywiseNonneg)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j ≤ τBar)
    {γ : ℝ} (hγ_gt : realSpectralRadius A < γ) (hγ_le : γ ≤ 1) :
    realSpectralRadius (delayAugmentedMatrix A τ τBar) ≤
      γ ^ ((1 : ℝ) / ((τBar : ℝ) + 1)) := by
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let Abar := delayAugmentedMatrix A τ τBar
  have hAbar_nn : Abar.IsEntrywiseNonneg := delayAugmentedMatrix_isEntrywiseNonneg hA τ τBar
  have hγ_pos : 0 < γ := lt_of_le_of_lt (realSpectralRadius_nonneg A) hγ_gt
  let exp : ℝ := (1 : ℝ) / ((τBar : ℝ) + 1)
  have hexp_pos : 0 < exp := by
    dsimp [exp]
    positivity
  let δ : ℝ := γ ^ exp
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hγ_pos exp
  have hδ_le_one : δ ≤ 1 := Real.rpow_le_one hγ_pos.le hγ_le hexp_pos.le
  obtain ⟨v, hv_pos, hAv_lt⟩ :=
    exists_pos_mulVec_lt_of_realSpectralRadius_lt (fun i j ↦ hA i j) hγ_gt
  let w : Fin (τBar + 1) × Fin N → ℝ := fun p ↦ δ ^ (-(p.1.val : ℝ)) * v p.2
  have hw_pos : ∀ p, 0 < w p := fun p ↦ mul_pos (Real.rpow_pos_of_pos hδ_pos _) (hv_pos p.2)
  have hAbar_w : Abar *ᵥ w ≤ δ • w := by
    rintro ⟨b, i⟩
    rw [Pi.smul_apply, smul_eq_mul]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
    by_cases hb : b = 0
    · subst hb
      simp_rw [Abar, delayAugmentedMatrix_apply, blockCompanion_apply_zero]
      have hsum_le :
          (∑ r : Fin (τBar + 1), ∑ j : Fin N, delaySplitMatrix A τ r.val i j * w (r, j)) ≤
            δ ^ (-(τBar : ℝ)) * (A *ᵥ v) i := by
        have hterm : ∀ (r : Fin (τBar + 1)) (j : Fin N),
            delaySplitMatrix A τ r.val i j * w (r, j) ≤
              δ ^ (-(τBar : ℝ)) * (delaySplitMatrix A τ r.val i j * v j) := by
          intro r j
          have hr_le : -(τBar : ℝ) ≤ -(r.val : ℝ) := by
            have hr_cast : (r.val : ℝ) ≤ (τBar : ℝ) :=
              Nat.cast_le.mpr (Nat.lt_succ_iff.mp r.isLt)
            linarith
          have hpow_le := Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one hr_le
          have hnn := mul_nonneg (delaySplitMatrix_isEntrywiseNonneg hA τ r.val i j) (hv_pos j).le
          calc delaySplitMatrix A τ r.val i j * (δ ^ (-(r.val : ℝ)) * v j)
              = δ ^ (-(r.val : ℝ)) * (delaySplitMatrix A τ r.val i j * v j) := by ring
            _ ≤ δ ^ (-(τBar : ℝ)) * (delaySplitMatrix A τ r.val i j * v j) :=
                mul_le_mul_of_nonneg_right hpow_le hnn
        calc (∑ r : Fin (τBar + 1), ∑ j : Fin N, delaySplitMatrix A τ r.val i j * w (r, j))
            ≤ ∑ r : Fin (τBar + 1), ∑ j : Fin N,
                δ ^ (-(τBar : ℝ)) * (delaySplitMatrix A τ r.val i j * v j) :=
              Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun j _ ↦ hterm r j
          _ = δ ^ (-(τBar : ℝ)) *
                ∑ j : Fin N, (∑ r : Fin (τBar + 1), delaySplitMatrix A τ r.val i j) * v j := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = δ ^ (-(τBar : ℝ)) * (A *ᵥ v) i := by
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Fin.sum_univ_eq_sum_range (fun r ↦ delaySplitMatrix A τ r i j)]
              have hsum := congrFun (congrFun (sum_delaySplitMatrix_eq A hτ) i) j
              simp only [Matrix.sum_apply] at hsum
              rw [hsum]
      have hδ_pow : δ ^ (-(τBar : ℝ)) * γ = δ := by
        have hγ_eq : γ = δ ^ ((τBar : ℝ) + 1) := by
          dsimp [δ]
          rw [← Real.rpow_mul hγ_pos.le]
          have h1 : exp * ((τBar : ℝ) + 1) = 1 := by
            dsimp [exp]
            field_simp [(by positivity : (τBar : ℝ) + 1 ≠ 0)]
          rw [h1, Real.rpow_one]
        rw [hγ_eq, ← Real.rpow_add hδ_pos]
        ring_nf
        exact Real.rpow_one δ
      have hw0 : w (0, i) = v i := by simp [w]
      calc (∑ r : Fin (τBar + 1), ∑ j : Fin N, delaySplitMatrix A τ r.val i j * w (r, j))
          ≤ δ ^ (-(τBar : ℝ)) * (A *ᵥ v) i := hsum_le
        _ ≤ δ ^ (-(τBar : ℝ)) * (γ * v i) :=
            mul_le_mul_of_nonneg_left (hAv_lt i).le (Real.rpow_pos_of_pos hδ_pos _).le
        _ = (δ ^ (-(τBar : ℝ)) * γ) * v i := by ring
        _ = δ * w (0, i) := by rw [hδ_pow, hw0]
    · have hb_pos : 0 < b.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hb)
      let b₀ : Fin (τBar + 1) := ⟨b.val - 1, by omega⟩
      have hb_succ : b.val = b₀.val + 1 := by
        dsimp [b₀]
        omega
      have hsum_b : ∀ j : Fin N,
          (∑ b₂ : Fin (τBar + 1), Abar (b, i) (b₂, j) * w (b₂, j)) =
            (1 : Matrix (Fin N) (Fin N) ℝ) i j * w (b₀, j) := by
        intro j
        rw [Finset.sum_eq_single b₀]
        · simp [Abar, blockCompanion_apply_succ_of_eq _ hb_succ]
        · intro b₂ _ hb₂
          have hne_succ : b.val ≠ b₂.val + 1 := by
            intro heq
            apply hb₂
            ext
            dsimp [b₀]
            omega
          simp [Abar, blockCompanion_apply_of_ne _ (Fin.val_ne_of_ne hb) hne_succ]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      have hrow : (∑ b₂ : Fin (τBar + 1), ∑ j : Fin N, Abar (b, i) (b₂, j) * w (b₂, j)) =
          w (b₀, i) := by
        rw [Finset.sum_comm]
        simp_rw [hsum_b]
        simp [Matrix.one_apply]
      rw [hrow]
      have hδ_step : δ ^ (-(b₀.val : ℝ)) = δ * δ ^ (-(b.val : ℝ)) := by
        have hb_cast : (b.val : ℝ) = (b₀.val : ℝ) + 1 := by exact_mod_cast hb_succ
        have hexp_eq : -(b₀.val : ℝ) = (1 : ℝ) + (-(b.val : ℝ)) := by
          rw [hb_cast]
          ring
        rw [hexp_eq, Real.rpow_add hδ_pos, Real.rpow_one]
      dsimp [w]
      rw [hδ_step, mul_assoc]
  have _ : Nonempty (Fin (τBar + 1) × Fin N) := ⟨(0, ⟨0, hN⟩)⟩
  obtain ⟨r, hr0, hspec, u, hu0, hune, hAbar_u⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (fun p q ↦ hAbar_nn p q)
  have hr_eq : realSpectralRadius Abar = r := by
    have hmap : Abar.map Complex.ofRealHom = Abar.map Complex.ofReal := rfl
    rw [realSpectralRadius_def, hmap, hspec, ENNReal.toReal_ofReal hr0]
  rw [hr_eq]
  exact Matrix.le_of_smul_le_mulVec (fun p q ↦ hAbar_nn p q) hw_pos hAbar_w hu0 hune hAbar_u.ge

/-- **Heterogeneous-delay spectral radius bound for nonnegative matrices**:
for `0 < N`, an entrywise nonnegative matrix `A` with `realSpectralRadius A < 1`, and heterogeneous
bounded delays `∀ i j, τ i j ≤ τBar`, `realSpectralRadius (delayAugmentedMatrix A τ τBar) ≤
realSpectralRadius A ^ (1 / (τBar + 1))`. -/
theorem perronRoot_delayAugmented_le_of_nonneg {N : ℕ} (hN : 0 < N)
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsEntrywiseNonneg)
    {τ : Fin N → Fin N → ℕ} {τBar : ℕ} (hτ : ∀ i j, τ i j ≤ τBar)
    (hρ : realSpectralRadius A < 1) :
    realSpectralRadius (delayAugmentedMatrix A τ τBar) ≤
      realSpectralRadius A ^ ((1 : ℝ) / ((τBar : ℝ) + 1)) := by
  let ρ₀ := realSpectralRadius A
  let exp : ℝ := (1 : ℝ) / ((τBar : ℝ) + 1)
  have hexp_pos : 0 < exp := by
    dsimp [exp]
    positivity
  let γ : ℕ → ℝ := fun n ↦ ρ₀ + (1 - ρ₀) / ((n : ℝ) + 2)
  have hγ_bounds : ∀ n : ℕ, ρ₀ < γ n ∧ γ n ≤ 1 := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_pos : 0 < (1 - ρ₀) / ((n : ℝ) + 2) := div_pos (by linarith) (by linarith)
    have hdiv_le : (1 - ρ₀) / ((n : ℝ) + 2) ≤ 1 - ρ₀ := div_le_self (by linarith) (by linarith)
    refine ⟨?_, ?_⟩
    · dsimp [γ]
      linarith
    · dsimp [γ]
      linarith
  have hγ_tendsto : Tendsto γ atTop (𝓝 ρ₀) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 - ρ₀) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [γ] using tendsto_const_nhds.add h0
  have hrpow_tendsto : Tendsto (fun n : ℕ ↦ (γ n) ^ exp) atTop (𝓝 (ρ₀ ^ exp)) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr hexp_pos.le).tendsto ρ₀ |>.comp hγ_tendsto
  exact ge_of_tendsto' hrpow_tendsto fun n ↦
    perronRoot_delayAugmented_le_rpow_of_gt hN hA hτ (hγ_bounds n).1 (hγ_bounds n).2

/-- **Heterogeneous-delay Schur stability for nonnegative matrices**: if
`A` is entrywise nonnegative and Schur stable, then `delayAugmentedMatrix A τ τBar` is Schur stable
for any heterogeneous bounded delays `∀ i j, τ i j ≤ τBar`. -/
theorem isSchurStable_delayAugmented_of_nonneg {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsEntrywiseNonneg) {τ : Fin N → Fin N → ℕ} {τBar : ℕ}
    (hτ : ∀ i j, τ i j ≤ τBar) (hstab : A.IsSchurStable) :
    (delayAugmentedMatrix A τ τBar).IsSchurStable := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Matrix.isSchurStable_of_isEmpty _
  · have hρ : realSpectralRadius A < 1 := (isSchurStable_iff_realSpectralRadius_lt_one A).mp hstab
    have hle := perronRoot_delayAugmented_le_of_nonneg hN hA hτ hρ
    have hexp_pos : 0 < (1 : ℝ) / ((τBar : ℝ) + 1) := by positivity
    have hlt : realSpectralRadius (delayAugmentedMatrix A τ τBar) < 1 :=
      hle.trans_lt (Real.rpow_lt_one (realSpectralRadius_nonneg A) hρ hexp_pos)
    exact (isSchurStable_iff_realSpectralRadius_lt_one _).mpr hlt

/-- **Signed sharpness witness**: there exist a Schur-stable real `2 × 2`
matrix `A` (with negative off-diagonal entry) and delays `τ` satisfying `BoundedDelay τ 1` such
that `delayAugmentedMatrix A τ 1` has eigenvalue `-1` and is not Schur stable. -/
theorem exists_not_isSchurStable_delayAugmented_of_signed :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (τ : Fin 2 → Fin 2 → ℕ),
      BoundedDelay τ 1 ∧ A.IsSchurStable ∧
        ¬ (delayAugmentedMatrix A τ 1).IsSchurStable := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then -(1 / 2) else 1 / 2) else -(1 / 2)
  let τ : Fin 2 → Fin 2 → ℕ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hτ : BoundedDelay τ 1 := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · fin_cases j
        · simp [τ]
        · simp [τ]
      · fin_cases j
        · simp [τ]
        · simp [τ]
    · fin_cases i
      · simp [τ]
      · simp [τ]
  have hA_stab : A.IsSchurStable := by
    rw [Matrix.isSchurStable_iff_exists_posDef_steinLinearMap]
    refine ⟨1, (1 / 2 : ℝ) • 1, Matrix.PosDef.one,
      Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2), ?_⟩
    ext i j
    fin_cases i
    · fin_cases j
      · norm_num [Matrix.steinLinearMap_apply, A, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply]
      · norm_num [Matrix.steinLinearMap_apply, A, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply]
    · fin_cases j
      · norm_num [Matrix.steinLinearMap_apply, A, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply]
      · norm_num [Matrix.steinLinearMap_apply, A, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.one_apply]
  have hAbar_not_stab : ¬ (delayAugmentedMatrix A τ 1).IsSchurStable := by
    intro hstab
    rw [Matrix.isSchurStable_iff_forall_mem_spectrum_norm_lt_one] at hstab
    let w : Fin 2 × Fin 2 → ℂ := fun p ↦ if p.1 = 0 then 1 else -1
    have hw0 : w ≠ 0 := by
      intro h
      have h0 := congrFun h (0, 0)
      simp [w] at h0
    have heig : ((delayAugmentedMatrix A τ 1).map Complex.ofRealHom) *ᵥ w = (-1 : ℂ) • w := by
      simp_rw [delayAugmentedMatrix_def, blockCompanion_def, delaySplitMatrix_def]
      ext ⟨b, i⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
        Matrix.map_apply, Matrix.of_apply, Complex.ofRealHom_eq_coe, Pi.smul_apply, smul_eq_mul]
      fin_cases b
      · fin_cases i
        · simp [A, τ, w]
          norm_num
        · simp [A, τ, w]
          norm_num
      · fin_cases i
        · simp [w, Matrix.one_apply]
        · simp [w, Matrix.one_apply]
    have hmem : (-1 : ℂ) ∈ spectrum ℂ ((delayAugmentedMatrix A τ 1).map Complex.ofRealHom) :=
      Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨w, hw0, heig⟩
    have hlt := hstab (-1) hmem
    simp at hlt
  exact ⟨A, τ, hτ, hA_stab, hAbar_not_stab⟩

end AugmentedStability

end Papers.arxiv_2104_00394
