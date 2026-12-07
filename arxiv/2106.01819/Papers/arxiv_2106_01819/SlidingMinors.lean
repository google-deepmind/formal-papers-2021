/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819,
   https://arxiv.org/abs/2106.01819, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.PentadiagonalLines

/-!
# Sliding-Minor Reconstruction of Banded Real Symmetric Matrices

This module formalizes the general `(2d + 1)`-diagonal sliding-minor theory of Maciążek–Smilansky
(`arXiv:2106.01819v3`, Section 4, through Subsection 4.2; the pentadiagonal specialization in
Subsection 4.3 is formalized in `SlidingPentadiagonal.lean`):

1. **Parameter count `N_D`, subspace dimension, and sliding-minor determination**:
   `bandedParamCount N d = (2 * N - d) * (d + 1) / 2`, upper-triangular band enumeration
   `upperBandPairs N d`, additive decomposition `d * (d + 1) / 2 + (d + 1) * (N - d)`, explicit
   linear equivalence `bandedSymmSubmoduleLinearEquiv` proving
   `Module.finrank ℝ (bandedSymmSubmodule N d) = bandedParamCount N d`, and determination of any
   `(d, d)`-banded matrix by its `(d + 1) × (d + 1)` sliding principal minors.
2. **Inverse method with minimal spectral input**:
   canonical sliding-minor sign family `slidingMinimalSignIndicators` of cardinality
   `d * (d + 1) / 2 + d * (N - (d + 1))`, constructive recursive reconstruction
   `reconstructSlidingMinimal`, exact recovery `eq_reconstructSlidingMinimal`, and uniqueness
   `sliding_minimal_unique` under `IsSlidingMinorRegular A (d + 1)`.
3. **Repaired inverse method with optimal spectral input**:
   redundant spectral parameter count identity
   `(d + 1) * (d + 2) / 2 + (d + 2) * (N - d - 1) = bandedParamCount N d + (N - d - 1)`,
   vanishing first coordinate `slidingBorderVec A k (d + 1) hk 0 = 0`, membership in
   `stepAlgSolutions d`, constructive recursive reconstruction `reconstructSlidingOptimal`, exact
   recovery `eq_reconstructSlidingOptimal`, and repaired uniqueness
   `sliding_optimal_repaired_unique` using only `d * (d + 1) / 2` initial signs and `N - d - 1`
   outermost band signs `signInd (A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩)`.

## Main declarations

* `bandedParamCount`, `bandedParamCount_def`, `two_mul_bandedParamCount`,
  `bandedParamCount_eq_add`, `upperBandPairs`, `card_upperBandPairs_eq_bandedParamCount`,
  `bandedSymmSubmoduleLinearEquiv`, `finrank_bandedSymmSubmodule`
* `eq_of_isBanded_of_slidingPrincipalSubmatrix_eq`, `assembleBandedFromSliding`
* `SlidingMinimalSignIdx`, `card_slidingMinimalSignIdx`, `slidingMinimalSignIndicators`,
  `reconstructSlidingMinimal`, `eq_reconstructSlidingMinimal`, `sliding_minimal_unique`
* `optimal_spectral_param_count_eq`, `optimal_sign_count_eq`,
  `slidingBorderVec_zero_eq_zero`, `slidingBorderVec_mem_stepAlgSolutions`,
  `reconstructSlidingOptimal`, `eq_reconstructSlidingOptimal`,
  `sliding_optimal_repaired_unique`, `symTridiag_sliding_optimal_witness`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819v3`), Section 4
  (`\label{sec:optimal}`, lines 650–724):
  - Eq (653) and line 658 (`N_D`): `bandedParamCount`, `bandedParamCount_eq_add`,
    `card_upperBandPairs_eq_bandedParamCount`, `finrank_bandedSymmSubmodule`.
  - `\label{frames}` (Eq 663) and Subsection 4.1 (lines 657–695):
    `eq_of_isBanded_of_slidingPrincipalSubmatrix_eq`, `slidingMinimalSignIndicators`,
    `reconstructSlidingMinimal`, `eq_reconstructSlidingMinimal`, `sliding_minimal_unique`.
  - `\label{bigframes}` (Eq 699) and Subsection 4.2 (lines 696–723):
    `optimal_spectral_param_count_eq`, `slidingBorderVec_mem_stepAlgSolutions`,
    `reconstructSlidingOptimal`, `eq_reconstructSlidingOptimal`,
    `sliding_optimal_repaired_unique`.

## Formalization notes

* Subsection 4.2 (`Inversion.tex`, lines 716–720,
  `arXiv:2106.01819v3`): step (1) requires `σ(A^{(1)})` through `σ(A^{(d+1)})` (matching the
  total spectral count `N_D + (N - d - 1)`), step (k) disambiguates the antipodal pair via the
  outermost in-band entry `A_{k+2, k+d+2}` (0-based `A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩`) rather than
  the fixed entry `A_{1, d+1}`, and step (4) reconstructs `M_2^{(d+2)}` (generally
  `M_{k+1}^{(d+2)}`) from `M_2^{(d+1)}` (`M_{k+1}^{(d+1)}`).
-/

public section

open scoped BigOperators
open Finset

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Banded Parameter Count, Subspace Dimension, and Sliding-Minor Determination -/

section BandedParameterCount

/-- Number of independent upper-triangular entries `(2 * N - d) * (d + 1) / 2` of a real symmetric
`(d, d)`-banded `N × N` matrix. -/
@[expose] def bandedParamCount (N d : ℕ) : ℕ :=
  (2 * N - d) * (d + 1) / 2

theorem bandedParamCount_def (N d : ℕ) :
    bandedParamCount N d = (2 * N - d) * (d + 1) / 2 := rfl

/-- Twice `bandedParamCount N d` equals `(2 * N - d) * (d + 1)` without remainder. -/
theorem two_mul_bandedParamCount (N d : ℕ) :
    2 * bandedParamCount N d = (2 * N - d) * (d + 1) := by
  rw [bandedParamCount_def]
  have heven : 2 ∣ (2 * N - d) * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨(N - k) * (2 * k + 1), ?_⟩
      rcases le_or_gt k N with hk | hk
      · rw [show 2 * N - (k + k) = 2 * (N - k) by omega]; ring
      · have h1 : N - k = 0 := Nat.sub_eq_zero_of_le hk.le
        have h2 : 2 * N - (k + k) = 0 := Nat.sub_eq_zero_of_le (by omega)
        rw [h1, h2]; ring
    · refine ⟨(2 * N - (2 * k + 1)) * (k + 1), ?_⟩; ring
  exact Nat.mul_div_cancel' heven

/-- Decomposition of `bandedParamCount N d` into the `d * (d + 1) / 2` initial minor parameters
and `(d + 1) * (N - d)` sliding `(d + 1) × (d + 1)` minor parameters when `d ≤ N`. -/
theorem bandedParamCount_eq_add {N d : ℕ} (hd : d ≤ N) :
    bandedParamCount N d = d * (d + 1) / 2 + (d + 1) * (N - d) := by
  have hd_even : 2 ∣ d * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h1 := two_mul_bandedParamCount N d
  have h2 : 2 * (d * (d + 1) / 2) = d * (d + 1) := Nat.mul_div_cancel' hd_even
  have hsplit : (2 * N - d) * (d + 1) = d * (d + 1) + 2 * ((d + 1) * (N - d)) := by
    have hsub : 2 * N - d = d + 2 * (N - d) := by omega
    rw [hsub]; ring
  omega

/-- Finite set of upper-triangular in-band index pairs `(i, j)` (`i ≤ j ≤ i + d`) in
`Fin N × Fin N`. -/
@[expose] def upperBandPairs (N d : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 + d

theorem upperBandPairs_def (N d : ℕ) :
    upperBandPairs N d =
      Finset.univ.filter fun p : Fin N × Fin N ↦ p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 + d := rfl

@[simp, grind =]
theorem mem_upperBandPairs_iff {N d : ℕ} {p : Fin N × Fin N} :
    p ∈ upperBandPairs N d ↔ p.1.1 ≤ p.2.1 ∧ p.2.1 ≤ p.1.1 + d := by
  simp [upperBandPairs_def]

private lemma card_upperBandPairs_succ_of_le {N d : ℕ} (hd : d ≤ N) :
    (upperBandPairs (N + 1) d).card = (upperBandPairs N d).card + (d + 1) := by
  have hpart := (Finset.card_filter_add_card_filter_not
    (s := upperBandPairs (N + 1) d)
    (p := fun p : Fin (N + 1) × Fin (N + 1) ↦ p.2 ≠ Fin.last N)).symm
  have hinit : ((upperBandPairs (N + 1) d).filter
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ p.2 ≠ Fin.last N)).card =
      (upperBandPairs N d).card := by
    refine Finset.card_bij
      (fun p hp ↦
        have hp' := Finset.mem_filter.mp hp
        have hj : p.2.1 < N := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.2.isLt)
          (fun h ↦ hp'.2 (Fin.ext h))
        have hi : p.1.1 < N := Nat.lt_of_le_of_lt (mem_upperBandPairs_iff.mp hp'.1).1 hj
        (⟨p.1.1, hi⟩, ⟨p.2.1, hj⟩))
      (fun p hp ↦ by
        have hp' := mem_upperBandPairs_iff.mp (Finset.mem_filter.mp hp).1
        exact mem_upperBandPairs_iff.mpr ⟨hp'.1, hp'.2⟩)
      (fun a ha b hb hab ↦ by
        have ha1 := congrArg (fun q : Fin N × Fin N ↦ q.1.1) hab
        have ha2 := congrArg (fun q : Fin N × Fin N ↦ q.2.1) hab
        exact Prod.ext (Fin.ext ha1) (Fin.ext ha2))
      (fun q hq ↦ by
        have hq' := mem_upperBandPairs_iff.mp hq
        refine ⟨(q.1.castSucc, q.2.castSucc), Finset.mem_filter.mpr
          ⟨mem_upperBandPairs_iff.mpr ⟨hq'.1, hq'.2⟩, (Fin.castSucc_lt_last q.2).ne⟩, ?_⟩
        ext <;> simp)
  have hlast : ((upperBandPairs (N + 1) d).filter
      (fun p : Fin (N + 1) × Fin (N + 1) ↦ ¬ p.2 ≠ Fin.last N)).card = d + 1 := by
    rw [← Fintype.card_fin (d + 1), ← Finset.card_univ]
    refine Finset.card_bij
      (fun p hp ↦
        have hp' := mem_upperBandPairs_iff.mp (Finset.mem_filter.mp hp).1
        have hp2 : p.2 = Fin.last N := not_not.mp (Finset.mem_filter.mp hp).2
        ⟨p.1.1 - (N - d), by have : p.2.1 = N := congrArg Fin.val hp2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        have ha2 : a.2 = Fin.last N := not_not.mp ha'.2
        have hb2 : b.2 = Fin.last N := not_not.mp hb'.2
        have ha_mem := mem_upperBandPairs_iff.mp ha'.1
        have hb_mem := mem_upperBandPairs_iff.mp hb'.1
        have hval := congrArg Fin.val hab
        dsimp only at hval
        have haN : a.2.1 = N := congrArg Fin.val ha2
        have hbN : b.2.1 = N := congrArg Fin.val hb2
        exact Prod.ext (Fin.ext (by omega)) (ha2.trans hb2.symm))
      (fun t _ ↦ by
        refine ⟨(⟨N - d + t.1, by omega⟩, Fin.last N), Finset.mem_filter.mpr
          ⟨mem_upperBandPairs_iff.mpr ⟨by simp; omega, by simp; omega⟩, not_not.mpr rfl⟩, ?_⟩
        ext; dsimp; omega)
  rw [hpart, hinit, hlast]

private lemma two_mul_card_upperBandPairs_diag (d : ℕ) :
    2 * (upperBandPairs d d).card = d * (d + 1) := by
  induction d with
  | zero => simp [upperBandPairs_def]
  | succ m ih =>
    have hsub : upperBandPairs (m + 1) (m + 1) =
        Finset.univ.filter (fun p : Fin (m + 1) × Fin (m + 1) ↦ p.1.1 ≤ p.2.1) := by
      ext p; simp only [mem_upperBandPairs_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    have hprev : upperBandPairs m m =
        Finset.univ.filter (fun p : Fin m × Fin m ↦ p.1.1 ≤ p.2.1) := by
      ext p; simp only [mem_upperBandPairs_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩
    have hstep : (upperBandPairs (m + 1) (m + 1)).card =
        (upperBandPairs m m).card + (m + 1) := by
      have h := card_upperBandPairs_succ_of_le (N := m) (d := m) le_rfl
      have heq : upperBandPairs (m + 1) (m + 1) = upperBandPairs (m + 1) m := by
        rw [hsub]; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          mem_upperBandPairs_iff]
        exact ⟨fun h1 ↦ ⟨h1, by omega⟩, fun h1 ↦ h1.1⟩
      rw [heq, h]
    linarith

/-- For `d ≤ N`, twice the number of upper-triangular in-band index pairs equals
`(2 * N - d) * (d + 1)`, so `(upperBandPairs N d).card = bandedParamCount N d`. -/
theorem card_upperBandPairs_eq_bandedParamCount {N d : ℕ} (hd : d ≤ N) :
    2 * (upperBandPairs N d).card = (2 * N - d) * (d + 1) ∧
      (upperBandPairs N d).card = bandedParamCount N d := by
  obtain ⟨k, rfl⟩ : ∃ k, N = d + k := ⟨N - d, by omega⟩
  have htwo : 2 * (upperBandPairs (d + k) d).card = (2 * (d + k) - d) * (d + 1) := by
    induction k with
    | zero =>
      simpa [show 2 * d - d = d by omega] using two_mul_card_upperBandPairs_diag d
    | succ m ih =>
      have hih := ih (by omega)
      rw [show d + (m + 1) = (d + m) + 1 by omega,
        card_upperBandPairs_succ_of_le (by omega : d ≤ d + m), mul_add, hih]
      have hsub : 2 * ((d + m) + 1) - d = (2 * (d + m) - d) + 2 := by omega
      rw [hsub, add_mul]
  exact ⟨htwo, by linarith [two_mul_bandedParamCount (d + k) d]⟩

/-- Explicit `ℝ`-linear equivalence between `bandedSymmSubmodule N d` and functions on the
upper-triangular in-band index set `upperBandPairs N d`, reading upper-band entries and
symmetrizing. -/
def bandedSymmSubmoduleLinearEquiv (N d : ℕ) :
    bandedSymmSubmodule N d ≃ₗ[ℝ] (↥(upperBandPairs N d) → ℝ) where
  toFun w p :=
    ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) :
      Matrix (Fin N) (Fin N) ℝ) p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
      if h1 : i.1 ≤ j.1 then
        if h2 : j.1 ≤ i.1 + d then f ⟨(i, j), mem_upperBandPairs_iff.mpr ⟨h1, h2⟩⟩ else 0
      else
        if h2 : i.1 ≤ j.1 + d then
          f ⟨(j, i), mem_upperBandPairs_iff.mpr ⟨Nat.le_of_lt (lt_of_not_ge h1), h2⟩⟩
        else 0
    have hsymm : M.IsHermitian := by
      ext i j
      simp only [conjTranspose_apply, star_trivial, M, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij; simp
      · by_cases hle : j.1 ≤ i.1
        · have hlt : j.1 < i.1 := lt_of_le_of_ne hle fun hv ↦ hij (Fin.ext hv.symm)
          have hnle : ¬ (i.1 ≤ j.1) := not_le.mpr hlt
          simp [hle, hnle]
        · have hle' : i.1 ≤ j.1 := le_of_not_ge hle
          simp [hle, hle']
    have hband : M.IsBanded d d := by
      rw [isBanded_def]; intro i j hgt
      simp only [M, Matrix.of_apply]
      split_ifs with h1 h2 h3 <;> [omega; rfl; omega; rfl]
    ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp hsymm⟩, hband⟩
  left_inv w := by
    ext i j
    let A : Matrix (Fin N) (Fin N) ℝ :=
      (w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ))
    have hsymm : A.IsSymm :=
      isHermitian_iff_isSymm.mp (Matrix.isHermitian_iff_isSelfAdjoint.mpr w.1.2)
    have hband : A.IsBanded d d := w.2
    change (if h1 : i.1 ≤ j.1 then
        if h2 : j.1 ≤ i.1 + d then A i j else 0
      else
        if h2 : i.1 ≤ j.1 + d then A j i else 0) = A i j
    split_ifs with h1 h2 h3
    · rfl
    · exact (hband i j (Or.inr (by omega))).symm
    · exact (hsymm.apply j i).symm
    · exact (hband i j (Or.inl (by omega))).symm
  right_inv f := by
    ext ⟨⟨i, j⟩, hp⟩
    obtain ⟨h1, h2⟩ := mem_upperBandPairs_iff.mp hp
    change (if h1' : i.1 ≤ j.1 then
        if h2' : j.1 ≤ i.1 + d then f ⟨(i, j), mem_upperBandPairs_iff.mpr ⟨h1', h2'⟩⟩ else 0
      else _) = f ⟨(i, j), hp⟩
    simp [h1, h2]

/-- The real vector space dimension of `bandedSymmSubmodule N d` equals `(upperBandPairs N d).card`
for all `N, d`, and equals `bandedParamCount N d` whenever `d ≤ N`. -/
theorem finrank_bandedSymmSubmodule {N d : ℕ} (hd : d ≤ N) :
    Module.finrank ℝ (bandedSymmSubmodule N d) = (upperBandPairs N d).card ∧
      Module.finrank ℝ (bandedSymmSubmodule N d) = bandedParamCount N d := by
  have hcard : Module.finrank ℝ (bandedSymmSubmodule N d) = (upperBandPairs N d).card := by
    rw [(bandedSymmSubmoduleLinearEquiv N d).finrank_eq, Module.finrank_pi, Fintype.card_coe]
  exact ⟨hcard, hcard.trans (card_upperBandPairs_eq_bandedParamCount hd).2⟩

/-- Any `(d, d)`-banded `N × N` matrix (`d + 1 ≤ N`) is uniquely determined by its
`(d + 1) × (d + 1)` sliding principal submatrices. -/
theorem eq_of_isBanded_of_slidingPrincipalSubmatrix_eq {N d : ℕ} {R : Type*} [Zero R]
    (hd1 : d + 1 ≤ N) {A B : Matrix (Fin N) (Fin N) R}
    (hA : A.IsBanded d d) (hB : B.IsBanded d d)
    (hminors : ∀ (k : ℕ) (hk : k + (d + 1) ≤ N),
      slidingPrincipalSubmatrix A k (d + 1) hk = slidingPrincipalSubmatrix B k (d + 1) hk) :
    A = B := by
  ext i j
  by_cases hband : i.1 ≤ j.1 + d ∧ j.1 ≤ i.1 + d
  · let k : ℕ := min (min i.1 j.1) (N - (d + 1))
    have hk : k + (d + 1) ≤ N := by omega
    have hi_ge : k ≤ i.1 := le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
    have hj_ge : k ≤ j.1 := le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
    have hi_lt : i.1 - k < d + 1 := by omega
    have hj_lt : j.1 - k < d + 1 := by omega
    let i' : Fin (d + 1) := ⟨i.1 - k, hi_lt⟩
    let j' : Fin (d + 1) := ⟨j.1 - k, hj_lt⟩
    have hEq := congrFun (congrFun (hminors k hk) i') j'
    simp only [slidingPrincipalSubmatrix_apply, i', j'] at hEq
    have hi_idx : (⟨k + (i.1 - k), by omega⟩ : Fin N) = i := Fin.ext (by dsimp; omega)
    have hj_idx : (⟨k + (j.1 - k), by omega⟩ : Fin N) = j := Fin.ext (by dsimp; omega)
    rwa [hi_idx, hj_idx] at hEq
  · have hout : ((i.1 : ℤ) - (j.1 : ℤ) > d) ∨ ((j.1 : ℤ) - (i.1 : ℤ) > d) := by omega
    rw [hA i j hout, hB i j hout]

/-- Assemble an `N × N` `(d, d)`-banded matrix from a family of `(d + 1) × (d + 1)` sliding blocks
`M k hk` (`k + (d + 1) ≤ N`), setting out-of-band entries to `0`. -/
@[expose] def assembleBandedFromSliding {N d : ℕ} {R : Type*} [Zero R] (hd1 : d + 1 ≤ N)
    (M : ∀ (k : ℕ), k + (d + 1) ≤ N → Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    Matrix (Fin N) (Fin N) R :=
  Matrix.of fun i j ↦
    if hband : i.1 ≤ j.1 + d ∧ j.1 ≤ i.1 + d then
      let k : ℕ := min (min i.1 j.1) (N - (d + 1))
      M k (by omega) ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
    else 0

theorem assembleBandedFromSliding_def {N d : ℕ} {R : Type*} [Zero R] (hd1 : d + 1 ≤ N)
    (M : ∀ (k : ℕ), k + (d + 1) ≤ N → Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    assembleBandedFromSliding hd1 M = Matrix.of fun i j ↦
      if hband : i.1 ≤ j.1 + d ∧ j.1 ≤ i.1 + d then
        let k : ℕ := min (min i.1 j.1) (N - (d + 1))
        M k (by omega) ⟨i.1 - k, by omega⟩ ⟨j.1 - k, by omega⟩
      else 0 := rfl

theorem assembleBandedFromSliding_isBanded {N d : ℕ} {R : Type*} [Zero R] (hd1 : d + 1 ≤ N)
    (M : ∀ (k : ℕ), k + (d + 1) ≤ N → Matrix (Fin (d + 1)) (Fin (d + 1)) R) :
    (assembleBandedFromSliding hd1 M).IsBanded d d := by
  rw [isBanded_def]; intro i j hgt
  simp only [assembleBandedFromSliding_def, Matrix.of_apply]
  split_ifs with h
  · omega
  · rfl

theorem eq_assembleBandedFromSliding_of_sliding_eq {N d : ℕ} {R : Type*} [Zero R]
    (hd1 : d + 1 ≤ N) {A : Matrix (Fin N) (Fin N) R} (hA : A.IsBanded d d)
    {M : ∀ (k : ℕ), k + (d + 1) ≤ N → Matrix (Fin (d + 1)) (Fin (d + 1)) R}
    (hM : ∀ (k : ℕ) (hk : k + (d + 1) ≤ N), M k hk = slidingPrincipalSubmatrix A k (d + 1) hk) :
    A = assembleBandedFromSliding hd1 M := by
  ext i j
  simp only [assembleBandedFromSliding_def, Matrix.of_apply]
  split_ifs with hband
  · let k : ℕ := min (min i.1 j.1) (N - (d + 1))
    rw [hM k (by omega), slidingPrincipalSubmatrix_apply]
    congr 1 <;> exact Fin.ext (by dsimp [k]; omega)
  · exact hA i j (not_and_or.mp hband |>.elim (fun h ↦ Or.inl (by omega))
      (fun h ↦ Or.inr (by omega)))

end BandedParameterCount

/-! ### 2. Inverse Method with Minimal Spectral Input -/

section MinimalSpectralInput

/-- Finite index type for the canonical sign indicators of the minimal sliding-minor method:
`d * (d + 1) / 2` initial signs for `A^{(1..d+1)}` together with `d * (N - (d + 1))` signs across
the `N - (d + 1)` subsequent `(d + 1) × (d + 1)` sliding steps. -/
abbrev SlidingMinimalSignIdx (N d : ℕ) : Type :=
  (Σ i : Fin (d + 1), Fin i.1) ⊕ (Fin (N - (d + 1)) × Fin d)

/-- Total sign count of the minimal sliding-minor method:
`Fintype.card (SlidingMinimalSignIdx N d) = d * (d + 1) / 2 + d * (N - (d + 1))`. -/
theorem card_slidingMinimalSignIdx (N d : ℕ) :
    Fintype.card (SlidingMinimalSignIdx N d) = d * (d + 1) / 2 + d * (N - (d + 1)) := by
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hsum : (∑ i : Fin (d + 1), Fintype.card (Fin i.1)) = d * (d + 1) / 2 := by
    simp_rw [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) (d + 1), Finset.sum_range_id,
      Nat.add_sub_cancel, mul_comm]
  rw [hsum, mul_comm (N - (d + 1)) d]

/-- Canonical `{+1, -1}` sign indicators required by the minimal sliding-minor method when
`IsSlidingMinorRegular A (d + 1)` holds (`d + 1 ≤ N`). -/
@[expose] noncomputable def slidingMinimalSignIndicators {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd1 : d + 1 ≤ N) (hreg : IsSlidingMinorRegular A (d + 1)) :
    SlidingMinimalSignIdx N d → ℝ
  | Sum.inl ⟨i, r⟩ =>
    leadingSignIndicators (hreg.2 0 (by omega)) (Nat.succ_le_of_lt i.isLt) r
  | Sum.inr (j, r) =>
    leadingSignIndicators (hreg.2 (j.1 + 1) (by omega)) (le_rfl : d + 1 ≤ d + 1) r

theorem slidingMinimalSignIndicators_def {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd1 : d + 1 ≤ N) (hreg : IsSlidingMinorRegular A (d + 1)) :
    slidingMinimalSignIndicators hd1 hreg = fun idx ↦ match idx with
      | Sum.inl ⟨i, r⟩ =>
        leadingSignIndicators (hreg.2 0 (by omega)) (Nat.succ_le_of_lt i.isLt) r
      | Sum.inr (j, r) =>
        leadingSignIndicators (hreg.2 (j.1 + 1) (by omega)) (le_rfl : d + 1 ≤ d + 1) r := rfl

theorem slidingMinimalSignIndicators_sq {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd1 : d + 1 ≤ N) (hreg : IsSlidingMinorRegular A (d + 1))
    (idx : SlidingMinimalSignIdx N d) :
    slidingMinimalSignIndicators hd1 hreg idx ^ 2 = 1 := by
  rcases idx with ⟨i, r⟩ | ⟨j, r⟩ <;> exact leadingSignIndicators_sq _ _ r

/-- Canonical positive-last-coordinate orthonormal eigenbasis of a symmetric matrix `B` when
`B.IsLeadingRegular` holds (with total fallback `hB.eigenvectorBasisInc` otherwise). -/
noncomputable def symmPosLastBasis {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ}
    (hB : B.IsHermitian) : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) := by
  classical
  exact if hreg : B.IsLeadingRegular then leadingEigenbasisPosLast hreg m le_rfl
    else hB.eigenvectorBasisInc

theorem symmPosLastBasis_eq_of_isLeadingRegular {N m : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hm : m ≤ N)
    (hB : (A.leadingPrincipalSubmatrix hm).IsHermitian) :
    symmPosLastBasis hB = leadingEigenbasisPosLast hreg m hm := by
  classical
  have hregB : (A.leadingPrincipalSubmatrix hm).IsLeadingRegular :=
    hreg.leadingPrincipalSubmatrix hm
  have hif : symmPosLastBasis hB = leadingEigenbasisPosLast hregB m le_rfl := by
    simp [symmPosLastBasis, hregB]
  rw [hif]
  cases m with
  | zero =>
    apply DFunLike.coe_injective; funext i; exact Fin.elim0 i
  | succ k =>
    refine leadingEigenbasisPosLast_unique hreg hm _ (fun i ↦ ?_)
      (fun i ↦ leadingEigenbasisPosLast_last_pos hregB le_rfl i)
    have hcast : (A.leadingPrincipalSubmatrix hm).leadingPrincipalSubmatrix le_rfl =
        A.leadingPrincipalSubmatrix hm := rfl
    have heig := leadingEigenbasisPosLast_mulVec hregB le_rfl i
    rw [IsHermitian.eigenvaluesInc_congr hcast (hregB.isHermitian.leadingPrincipalSubmatrix le_rfl)
      (hreg.isHermitian.leadingPrincipalSubmatrix hm)] at heig
    exact heig

private noncomputable def reconstructLeadingTotal {M : ℕ}
    (σ : ∀ (n : ℕ), n ≤ M → Fin n → ℝ)
    (s : ∀ (n : ℕ), n + 1 ≤ M → Fin n → ℝ) :
    (n : ℕ) → n ≤ M → { B : Matrix (Fin n) (Fin n) ℝ // B.IsHermitian }
  | 0, _ => ⟨0, isHermitian_zero⟩
  | m + 1, hm =>
    let prev := reconstructLeadingTotal σ s m (Nat.le_of_succ_le hm)
    let b := symmPosLastBasis prev.2
    let lam : Fin m → ℝ :=
      fun r ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)
    let mu := σ (m + 1) hm
    ⟨symBorderMatrix prev.1 (borderedOffDiag b lam mu (s m hm)) (borderedDiag lam mu),
      (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr prev.2⟩

private lemma eq_reconstructLeadingTotal {M : ℕ} {B : Matrix (Fin M) (Fin M) ℝ}
    (hreg : B.IsLeadingRegular)
    {σ : ∀ (n : ℕ), n ≤ M → Fin n → ℝ}
    (hσ : ∀ (n : ℕ) (hn : n ≤ M) (k : Fin n),
      σ n hn k = (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm k))
    {s : ∀ (n : ℕ), n + 1 ≤ M → Fin n → ℝ}
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ M), s n hn = leadingSignIndicators hreg hn) :
    ∀ (n : ℕ) (hn : n ≤ M),
      (reconstructLeadingTotal σ s n hn).1 = B.leadingPrincipalSubmatrix hn := by
  intro n
  induction n with
  | zero => intro _; exact Subsingleton.elim _ _
  | succ m ih =>
    intro hm
    have hm0 : m ≤ M := Nat.le_of_succ_le hm
    have hprev := ih hm0
    let prev := reconstructLeadingTotal σ s m hm0
    have hprev' : prev.1 = B.leadingPrincipalSubmatrix hm0 := hprev
    have hb_eq : symmPosLastBasis prev.2 = leadingEigenbasisPosLast hreg m hm0 := by
      have : ∀ (C : Matrix (Fin m) (Fin m) ℝ) (hC : C.IsHermitian),
          C = B.leadingPrincipalSubmatrix hm0 →
          symmPosLastBasis hC = leadingEigenbasisPosLast hreg m hm0 := by
        rintro _ hC rfl; exact symmPosLastBasis_eq_of_isLeadingRegular hreg hm0 hC
      exact this prev.1 prev.2 hprev'
    let hBm := hreg.isHermitian.leadingPrincipalSubmatrix hm0
    let hBm1 := hreg.isHermitian.leadingPrincipalSubmatrix hm
    let lamB : Fin m → ℝ := fun r ↦ hBm.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)
    have hlam_eq : (fun r : Fin m ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm r)) =
        lamB := by
      ext r; exact congrFun (IsHermitian.eigenvaluesInc_congr hprev' prev.2 hBm) _
    have hmu_eq : σ (m + 1) hm = fun j : Fin (m + 1) ↦
        hBm1.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm j) := by
      ext j; exact hσ (m + 1) hm j
    have hborder :=
      isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.isHermitian hm
    have hdisj : ∀ j r, σ (m + 1) hm j ≠ lamB r := fun j r heq ↦ by
      rw [hmu_eq] at heq
      exact hreg.ne_eigenvaluesInc hreg.isHermitian hm
        (Fin.cast (Fintype.card_fin m).symm r)
        (Fin.cast (Fintype.card_fin (m + 1)).symm j) heq.symm
    have heigB : ∀ j : Fin (Fintype.card (Fin (m + 1))),
        (hborder ▸ hBm1).eigenvaluesInc j =
          σ (m + 1) hm (Fin.cast (Fintype.card_fin (m + 1)) j) := fun j ↦ by
      rw [← IsHermitian.eigenvaluesInc_congr hborder hBm1 (hborder ▸ hBm1), hmu_eq]; rfl
    have heq := eq_symBorderMatrix_of_eigenvaluesInc_eq hBm
      (leadingEigenbasisPosLast_mulVec hreg hm0)
      (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hm0).injective
      (hmu_eq ▸ (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hm).injective)
      hdisj (hs m hm ▸ leadingSignIndicators_sq hreg hm)
      (hborder ▸ hBm1) heigB
      (hs m hm ▸ leadingSignIndicators_mul_dotProduct_nonneg hreg hm)
    change symBorderMatrix prev.1 (borderedOffDiag (symmPosLastBasis prev.2) _ (σ (m +
      1) hm) (s m hm))
        (borderedDiag _ (σ (m + 1) hm)) = B.leadingPrincipalSubmatrix hm
    rw [hb_eq, hlam_eq, hprev', ← heq.2.2, ← hborder]

private noncomputable def reconstructSlidingMinimalMinorAux {N d : ℕ} (hd1 : d + 1 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d → Fin n → ℝ)
    (σSlide : ∀ (k : ℕ), k + (d + 1) ≤ N → Fin (d + 1) → ℝ)
    (s : SlidingMinimalSignIdx N d → ℝ) :
    (k : ℕ) → k + (d + 1) ≤ N → { M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ // M.IsHermitian }
  | 0, _ =>
    let σ₀ : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ := fun n _ i ↦
      if hnd : n ≤ d then σInit n hnd i else σSlide 0 (by omega) ⟨i.1, by omega⟩
    let s₀ : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ := fun n hn r ↦
      s (Sum.inl ⟨⟨n, by omega⟩, r⟩)
    reconstructLeadingTotal σ₀ s₀ (d + 1) le_rfl
  | k + 1, hk =>
    let prev := reconstructSlidingMinimalMinorAux hd1 σInit σSlide s k (by omega)
    let B : Matrix (Fin d) (Fin d) ℝ := prev.1.submatrix Fin.succ Fin.succ
    have hB : B.IsHermitian :=
      isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp prev.2).submatrix Fin.succ)
    let b := symmPosLastBasis hB
    let lam : Fin d → ℝ := fun r ↦ hB.eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm r)
    let mu := σSlide (k + 1) hk
    let sk : Fin d → ℝ := fun r ↦ s (Sum.inr (⟨k, by omega⟩, r))
    ⟨symBorderMatrix B (borderedOffDiag b lam mu sk) (borderedDiag lam mu),
      (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hB⟩

/-- Constructive recursive sliding-minor reconstruction with minimal spectral input: recovers a
`(d, d)`-banded `N × N` matrix (`d + 1 ≤ N`) from the initial leading spectra `σInit` (`n ≤ d`),
the `(d + 1) × (d + 1)` sliding spectra `σSlide` (`k + (d + 1) ≤ N`), and the sign family `s`. -/
noncomputable def reconstructSlidingMinimal {N d : ℕ} (hd1 : d + 1 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d → Fin n → ℝ)
    (σSlide : ∀ (k : ℕ), k + (d + 1) ≤ N → Fin (d + 1) → ℝ)
    (s : SlidingMinimalSignIdx N d → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  assembleBandedFromSliding hd1
    fun k hk ↦ (reconstructSlidingMinimalMinorAux hd1 σInit σSlide s k hk).1

theorem reconstructSlidingMinimal_isBanded {N d : ℕ} (hd1 : d + 1 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d → Fin n → ℝ)
    (σSlide : ∀ (k : ℕ), k + (d + 1) ≤ N → Fin (d + 1) → ℝ)
    (s : SlidingMinimalSignIdx N d → ℝ) :
    (reconstructSlidingMinimal hd1 σInit σSlide s).IsBanded d d :=
  assembleBandedFromSliding_isBanded hd1 _

/-- Exact recovery for the minimal sliding-minor method: any `(d, d)`-banded matrix `A` satisfying
`IsSlidingMinorRegular A (d + 1)` (`d + 1 ≤ N`) equals `reconstructSlidingMinimal` applied to its
initial spectra `A^{(1..d)}`, its `(d + 1) × (d + 1)` sliding spectra, and
`slidingMinimalSignIndicators hd1 hreg`. -/
theorem eq_reconstructSlidingMinimal {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd1 : d + 1 ≤ N) (hAb : A.IsBanded d d) (hreg : IsSlidingMinorRegular A (d + 1)) :
    let σInit : ∀ (n : ℕ), n ≤ d → Fin n → ℝ := fun n hn i ↦
      (hreg.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i)
    let σSlide : ∀ (k : ℕ), k + (d + 1) ≤ N → Fin (d + 1) → ℝ := fun _ hk i ↦
      (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (d + 1)).symm i)
    A = reconstructSlidingMinimal hd1 σInit σSlide (slidingMinimalSignIndicators hd1 hreg) := by
  dsimp only
  let σInit : ∀ (n : ℕ), n ≤ d → Fin n → ℝ := fun n hn i ↦
    (hreg.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc
      (Fin.cast (Fintype.card_fin n).symm i)
  let σSlide : ∀ (k : ℕ), k + (d + 1) ≤ N → Fin (d + 1) → ℝ := fun _ hk i ↦
    (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
      (Fin.cast (Fintype.card_fin (d + 1)).symm i)
  let s := slidingMinimalSignIndicators hd1 hreg
  refine eq_assembleBandedFromSliding_of_sliding_eq hd1 hAb fun k ↦ ?_
  induction k with
  | zero =>
    intro hk0
    have hreg0 : (slidingPrincipalSubmatrix A 0 (d + 1) hk0).IsLeadingRegular := hreg.2 0 hk0
    have htop := eq_reconstructLeadingTotal hreg0
      (σ := fun n _ i ↦
        if hnd : n ≤ d then σInit n hnd i else σSlide 0 (by omega) ⟨i.1, by omega⟩)
      (fun n hn i ↦ by
        split_ifs with hnd
        · have hsub : (slidingPrincipalSubmatrix A 0 (d + 1) hk0).leadingPrincipalSubmatrix hn =
              A.leadingPrincipalSubmatrix (hnd.trans (Nat.le_of_succ_le hd1)) := by
            ext a b
            simp only [leadingPrincipalSubmatrix_apply, slidingPrincipalSubmatrix_apply]
            congr 1 <;> exact Fin.ext (by simp)
          exact (congrFun (IsHermitian.eigenvaluesInc_congr hsub
            (hreg0.isHermitian.leadingPrincipalSubmatrix hn)
            (hreg.1.leadingPrincipalSubmatrix (hnd.trans (Nat.le_of_succ_le hd1)))) _).symm
        · have hne : n = d + 1 := by omega
          subst hne
          have hsub : (slidingPrincipalSubmatrix A 0 (d + 1) hk0).leadingPrincipalSubmatrix hn =
              slidingPrincipalSubmatrix A 0 (d + 1) (by omega) :=
            leadingPrincipalSubmatrix_self _ hn
          exact (congrFun (IsHermitian.eigenvaluesInc_congr hsub
            (hreg0.isHermitian.leadingPrincipalSubmatrix hn)
            (isHermitian_slidingPrincipalSubmatrix hreg.1 _)) _).symm)
      (s := fun n hn r ↦ s (Sum.inl ⟨⟨n, by omega⟩, r⟩))
      (fun n hn ↦ rfl) (d + 1) le_rfl
    rwa [leadingPrincipalSubmatrix_self] at htop
  | succ k ih =>
    intro hk
    have hk_prev : k + (d + 1) ≤ N := by omega
    let prev := reconstructSlidingMinimalMinorAux hd1 σInit σSlide s k hk_prev
    have hprev_eq : prev.1 = slidingPrincipalSubmatrix A k (d + 1) hk_prev := ih hk_prev
    have hB_eq : prev.1.submatrix Fin.succ Fin.succ =
        slidingPrincipalSubmatrix A (k + 1) d (by omega) := by
      rw [hprev_eq, slidingPrincipalSubmatrix_trailing_eq]
    have hreg1 : (slidingPrincipalSubmatrix A (k + 1) (d + 1) hk).IsLeadingRegular :=
      hreg.2 (k + 1) hk
    let M1 := slidingPrincipalSubmatrix A (k + 1) (d + 1) hk
    have hM1_lead : M1.leadingPrincipalSubmatrix (Nat.le_succ d) =
        slidingPrincipalSubmatrix A (k + 1) d (by omega) := rfl
    let B := prev.1.submatrix Fin.succ Fin.succ
    have hB : B.IsHermitian :=
      isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp prev.2).submatrix Fin.succ)
    have hBM1 : B = M1.leadingPrincipalSubmatrix (Nat.le_succ d) := hB_eq.trans hM1_lead.symm
    have hb_eq : symmPosLastBasis hB = leadingEigenbasisPosLast hreg1 d (Nat.le_succ d) := by
      have : ∀ (C : Matrix (Fin d) (Fin d) ℝ) (hC : C.IsHermitian),
          C = M1.leadingPrincipalSubmatrix (Nat.le_succ d) →
          symmPosLastBasis hC = leadingEigenbasisPosLast hreg1 d (Nat.le_succ d) := by
        rintro _ hC rfl; exact symmPosLastBasis_eq_of_isLeadingRegular hreg1 (Nat.le_succ d) hC
      exact this B hB hBM1
    let hM1d := hreg1.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ d)
    have hlam_eq : (fun r : Fin d ↦ hB.eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm r)) =
        (fun r : Fin d ↦ hM1d.eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm r)) := by
      ext r; exact congrFun (IsHermitian.eigenvaluesInc_congr hBM1 hB hM1d) _
    have hborder : M1 = symBorderMatrix (M1.leadingPrincipalSubmatrix (Nat.le_succ d))
        (slidingBorderVec A (k + 1) d hk) (A ⟨k + 1 + d, by omega⟩ ⟨k + 1 + d, by omega⟩) :=
      isHermitian_slidingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.1 hk
    have hmu_eq : σSlide (k + 1) hk = fun j : Fin (d + 1) ↦
        (hreg1.isHermitian.leadingPrincipalSubmatrix le_rfl).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (d + 1)).symm j) := by
      ext j
      exact (congrFun (IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self M1 le_rfl)
        (hreg1.isHermitian.leadingPrincipalSubmatrix le_rfl) hreg1.isHermitian) _).symm
    have hdisj : ∀ j r, σSlide (k + 1) hk j ≠
        hM1d.eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm r) := fun j r heq ↦ by
      rw [hmu_eq] at heq
      exact hreg1.ne_eigenvaluesInc hreg1.isHermitian le_rfl
        (Fin.cast (Fintype.card_fin d).symm r)
        (Fin.cast (Fintype.card_fin (d + 1)).symm j) heq.symm
    have hM1_herm : M1.IsHermitian := hreg1.isHermitian
    have heigM1 : ∀ j : Fin (Fintype.card (Fin (d + 1))),
        (hborder ▸ hM1_herm).eigenvaluesInc j =
          σSlide (k + 1) hk (Fin.cast (Fintype.card_fin (d + 1)) j) := fun j ↦ by
      rw [← IsHermitian.eigenvaluesInc_congr hborder hM1_herm (hborder ▸ hM1_herm)]; rfl
    have hvec_eq : slidingBorderVec A (k + 1) d hk = leadingBorderVec M1 le_rfl := rfl
    have heq := eq_symBorderMatrix_of_eigenvaluesInc_eq hM1d
      (leadingEigenbasisPosLast_mulVec hreg1 (Nat.le_succ d))
      (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg1 (Nat.le_succ d)).injective
      (hmu_eq ▸ (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg1 le_rfl).injective)
      hdisj (leadingSignIndicators_sq hreg1 le_rfl)
      (hborder ▸ hM1_herm) heigM1
      (hvec_eq ▸ leadingSignIndicators_mul_dotProduct_nonneg hreg1 le_rfl)
    change symBorderMatrix B
        (borderedOffDiag (symmPosLastBasis hB) _ (σSlide (k + 1) hk)
          (fun r ↦ s (Sum.inr (⟨k, by omega⟩, r))))
        (borderedDiag _ (σSlide (k + 1) hk)) = M1
    have hsk : (fun r : Fin d ↦ s (Sum.inr (⟨k, by omega⟩, r))) =
        leadingSignIndicators hreg1 le_rfl := rfl
    rw [hb_eq, hlam_eq, hBM1, hsk, ← heq.2.2, ← hborder]

/-- Uniqueness for the minimal sliding-minor method: two `(d, d)`-banded matrices (`d + 1 ≤ N`)
satisfying `IsSlidingMinorRegular · (d + 1)` with identical initial spectra `A^{(1..d)}`,
identical `(d + 1) × (d + 1)` sliding spectra, and identical `slidingMinimalSignIndicators`
are equal. -/
theorem sliding_minimal_unique {N d : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hd1 : d + 1 ≤ N) (hAb : A.IsBanded d d) (hBb : B.IsBanded d d)
    (hregA : IsSlidingMinorRegular A (d + 1)) (hregB : IsSlidingMinorRegular B (d + 1))
    (hspec_init : ∀ (n : ℕ) (hn : n ≤ d),
      (hregA.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc =
        (hregB.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc)
    (hspec_slide : ∀ (k : ℕ) (hk : k + (d + 1) ≤ N),
      (isHermitian_slidingPrincipalSubmatrix hregA.1 hk).eigenvaluesInc =
        (isHermitian_slidingPrincipalSubmatrix hregB.1 hk).eigenvaluesInc)
    (hsgn : slidingMinimalSignIndicators hd1 hregA = slidingMinimalSignIndicators hd1 hregB) :
    A = B := by
  have hA := eq_reconstructSlidingMinimal hd1 hAb hregA
  have hB := eq_reconstructSlidingMinimal hd1 hBb hregB
  dsimp only at hA hB
  have h1 : (fun (n : ℕ) (hn : n ≤ d) (i : Fin n) ↦
      (hregA.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i)) =
      fun n hn i ↦
      (hregB.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd1))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i) := by
    funext n hn i; rw [hspec_init n hn]
  have h2 : (fun (k : ℕ) (hk : k + (d + 1) ≤ N) (i : Fin (d + 1)) ↦
      (isHermitian_slidingPrincipalSubmatrix hregA.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (d + 1)).symm i)) =
      fun _ hk i ↦
      (isHermitian_slidingPrincipalSubmatrix hregB.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (d + 1)).symm i) := by
    funext k hk i; rw [hspec_slide k hk]
  rw [hA, hB, h1, h2, hsgn]

end MinimalSpectralInput

/-! ### 3. Repaired Inverse Method with Optimal Spectral Input -/

section OptimalSpectralInput

/-- Spectral parameter count identity for the `(d + 2) × (d + 2)` optimal sliding-minor method:
for `d + 1 ≤ N`, the `(d + 1) * (d + 2) / 2` initial eigenvalues of `A^{(1..d+1)}` plus the
`(d + 2) * (N - d - 1)` eigenvalues of `{M_{k+1}^{(d+2)}}_{k=0}^{N-d-2}` equal
`bandedParamCount N d + (N - d - 1)`. -/
theorem optimal_spectral_param_count_eq {N d : ℕ} (hd1 : d + 1 ≤ N) :
    (d + 1) * (d + 2) / 2 + (d + 2) * (N - d - 1) = bandedParamCount N d + (N - d - 1) := by
  rw [bandedParamCount_eq_add (Nat.le_of_succ_le hd1)]
  have hd_even : 2 ∣ d * (d + 1) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have hd1_even : 2 ∣ (d + 1) * (d + 2) := by
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
    · exact ⟨(k + 1) * (2 * k + 3), by ring⟩
  have h1 := Nat.mul_div_cancel' hd_even
  have h2 := Nat.mul_div_cancel' hd1_even
  have htri : (d + 1) * (d + 2) = d * (d + 1) + 2 * (d + 1) := by ring
  have hhalf : (d + 1) * (d + 2) / 2 = d * (d + 1) / 2 + (d + 1) := by omega
  have hsub : N - d = (N - d - 1) + 1 := by omega
  rw [hhalf, hsub, Nat.add_sub_cancel]
  have hmul1 : (d + 2) * (N - d - 1) = (d + 1) * (N - d - 1) + (N - d - 1) := by ring
  have hmul2 : (d + 1) * ((N - d - 1) + 1) = (d + 1) * (N - d - 1) + (d + 1) := by ring
  linarith

/-- Sign count reduction identity comparing the minimal `(d + 1)` and optimal `(d + 2)` methods:
for `1 ≤ d` and `d + 1 ≤ N`, `d * (d + 1) / 2 + d * (N - (d + 1))` equals
`(d * (d + 1) / 2 + (N - (d + 1))) + (d - 1) * (N - (d + 1))`. -/
theorem optimal_sign_count_eq {N d : ℕ} (hd : 1 ≤ d) :
    d * (d + 1) / 2 + d * (N - (d + 1)) =
      (d * (d + 1) / 2 + (N - (d + 1))) + (d - 1) * (N - (d + 1)) := by
  have hmul : d * (N - (d + 1)) = (N - (d + 1)) + (d - 1) * (N - (d + 1)) := by
    nth_rw 1 [show d = 1 + (d - 1) by omega]
    ring
  linarith

/-- For any `(d, d)`-banded `N × N` matrix `A` and `k + (d + 2) ≤ N`, the first coordinate
`slidingBorderVec A k (d + 1) hk 0` vanishes. -/
theorem slidingBorderVec_zero_eq_zero {N k d : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin N) (Fin N) R} (hAb : A.IsBanded d d) (hk : k + (d + 2) ≤ N) :
    slidingBorderVec A k (d + 1) hk 0 = 0 :=
  isBanded_slidingBorderVec_eq_zero hAb hk (by simp)

/-- At each `(d + 2) × (d + 2)` sliding step `k` (`k + (d + 2) ≤ N`) of a `(d, d)`-banded matrix
`A` satisfying `IsSlidingMinorRegular A (d + 2)`, `slidingBorderVec A k (d + 1) hk` vanishes at
index `0` and belongs to `stepAlgSolutions d b_k xi_k Rsq_k 0` (which has cardinality at most
`2 ^ (d + 1)`). -/
theorem slidingBorderVec_mem_stepAlgSolutions {N k d : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hAb : A.IsBanded d d)
    (hreg : IsSlidingMinorRegular A (d + 2)) (hk : k + (d + 2) ≤ N) :
    let hMk := hreg.2 k hk
    let b_k := leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))
    let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
    let lam_k : Fin (d + 1) → ℝ :=
      fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
    let mu_k : Fin (d + 2) → ℝ :=
      fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
    let xi_k : Fin (d + 1) → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
    let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
    let v_k := slidingBorderVec A k (d + 1) hk
    v_k 0 = 0 ∧
      v_k ∈ stepAlgSolutions d b_k xi_k Rsq_k 0 ∧
      (stepAlgSolutions d b_k xi_k Rsq_k 0).card ≤ 2 ^ (d + 1) ∧
      A ⟨k + (d + 1), by omega⟩ ⟨k + (d + 1), by omega⟩ = borderedDiag lam_k mu_k := by
  dsimp only
  let hMk := hreg.2 k hk
  let Mk := slidingPrincipalSubmatrix A k (d + 2) hk
  let Bk := Mk.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
  have hBk_eq : Bk = slidingPrincipalSubmatrix A k (d + 1) (by omega) := rfl
  let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
  let b_k := leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))
  let lam_k : Fin (d + 1) → ℝ :=
    fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
  let mu_k : Fin (d + 2) → ℝ :=
    fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
  let xi_k : Fin (d + 1) → ℝ :=
    fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
  let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
  let v_k := slidingBorderVec A k (d + 1) hk
  have hborder : Mk =
    symBorderMatrix Bk v_k (A ⟨k + (d + 1), by omega⟩ ⟨k + (d + 1), by omega⟩) :=
    isHermitian_slidingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.1 hk
  have hMk_band : Mk.IsBanded d d := isBanded_slidingPrincipalSubmatrix hAb hk
  have hBk_band : Bk.IsBanded d d := isBanded_leadingPrincipalSubmatrix hMk_band _
  have hcongr_self := IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self Mk le_rfl)
    (hMk.isHermitian.leadingPrincipalSubmatrix le_rfl) hMk.isHermitian
  have hmu_mono : StrictMono mu_k := by
    have hm := isLeadingRegular_strictMono_eigenvaluesInc_fin hMk le_rfl
    intro a b hab
    have hca := congrFun hcongr_self (Fin.cast (Fintype.card_fin (d + 2)).symm a)
    have hcb := congrFun hcongr_self (Fin.cast (Fintype.card_fin (d + 2)).symm b)
    simpa [mu_k, hca, hcb] using hm hab
  have hinter : ∀ i : Fin (d + 1), mu_k i.castSucc < lam_k i ∧ lam_k i < mu_k i.succ := fun i ↦ by
    have hi := isLeadingRegular_leadingEigenvalues_strictInterlacing hMk (le_rfl : d + 2 ≤ d + 2) i
    have hc1 := congrFun hcongr_self (Fin.cast (Fintype.card_fin (d + 2)).symm i.castSucc)
    have hc2 := congrFun hcongr_self (Fin.cast (Fintype.card_fin (d + 2)).symm i.succ)
    change hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm i.castSucc) <
        lam_k i ∧ lam_k i <
        hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm i.succ)
    rw [← hc1, ← hc2]; exact hi
  have hiff := stepAlgSolutions_iff_symBorderMatrix_isBanded hBk hBk_band b_k
    (leadingEigenbasisPosLast_mulVec hMk (Nat.le_succ (d + 1)))
    (isLeadingRegular_strictMono_eigenvaluesInc_fin hMk (Nat.le_succ (d + 1)))
    hmu_mono hinter (fun _ ↦ rfl) rfl v_k (A ⟨k + (d + 1), by omega⟩ ⟨k + (d + 1), by omega⟩)
  have hlhs : (symBorderMatrix Bk v_k
      (A ⟨k + (d + 1), by omega⟩ ⟨k + (d + 1), by omega⟩)).IsBanded d d ∧
      ∃ hM : (symBorderMatrix Bk v_k
        (A ⟨k + (d + 1), by omega⟩ ⟨k + (d + 1), by omega⟩)).IsHermitian,
        ∀ j : Fin (Fintype.card (Fin (d + 2))),
          hM.eigenvaluesInc j = mu_k (Fin.cast (Fintype.card_fin (d + 2)) j) := by
    refine ⟨hborder ▸ hMk_band, hborder ▸ hMk.isHermitian, fun j ↦ ?_⟩
    rw [← IsHermitian.eigenvaluesInc_congr hborder hMk.isHermitian (hborder ▸ hMk.isHermitian)]
    rfl
  obtain ⟨hdiag, hv_mem⟩ := hiff.mp hlhs
  exact ⟨slidingBorderVec_zero_eq_zero hAb hk, hv_mem, card_stepAlgSolutions_le d b_k xi_k Rsq_k 0,
    hdiag⟩

private noncomputable def reconstructSlidingOptimalMinorAux {N d : ℕ}
    (hd : 1 ≤ d) (hd2 : d + 2 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ)
    (σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ)
    (sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ)
    (sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ) :
    (k : ℕ) → k + (d + 1) ≤ N → { B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ // B.IsHermitian }
  | 0, _ => reconstructLeadingTotal σInit sInit (d + 1) le_rfl
  | k + 1, hk => by
    classical
    let hk2 : k + (d + 2) ≤ N := by omega
    let prev := reconstructSlidingOptimalMinorAux hd hd2 σInit σOpt sInit sCol k (by omega)
    let b_k := symmPosLastBasis prev.2
    let lam_k : Fin (d + 1) → ℝ :=
      fun r ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
    let mu_k := σOpt k hk2
    let xi_k : Fin (d + 1) → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
    let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
    let S_k := (stepAlgSolutions d b_k xi_k Rsq_k 0).filter
      fun v ↦ signInd (v ⟨1, by omega⟩) = sCol k hk2
    let v_k : Fin (d + 1) → ℝ := if hne : S_k.Nonempty then Classical.choose hne else 0
    let M_k := symBorderMatrix prev.1 v_k (borderedDiag lam_k mu_k)
    have hMk : M_k.IsHermitian :=
      (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr prev.2
    exact ⟨M_k.submatrix Fin.succ Fin.succ,
      isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp hMk).submatrix Fin.succ)⟩

private lemma reconstructSlidingOptimalMinorAux_succ {N d : ℕ}
    (hd : 1 ≤ d) (hd2 : d + 2 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ)
    (σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ)
    (sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ)
    (sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ)
    (k : ℕ) (hk : (k + 1) + (d + 1) ≤ N) :
    let hk2 : k + (d + 2) ≤ N := by omega
    let prev := reconstructSlidingOptimalMinorAux hd hd2 σInit σOpt sInit sCol k (by omega)
    let b_k := symmPosLastBasis prev.2
    let lam_k : Fin (d + 1) → ℝ :=
      fun r ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
    let mu_k := σOpt k hk2
    let xi_k : Fin (d + 1) → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
    let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
    let S_k := (stepAlgSolutions d b_k xi_k Rsq_k 0).filter
      fun v ↦ signInd (v ⟨1, by omega⟩) = sCol k hk2
    let v_k : Fin (d + 1) → ℝ := if hne : S_k.Nonempty then Classical.choose hne else 0
    (reconstructSlidingOptimalMinorAux hd hd2 σInit σOpt sInit sCol (k + 1) hk).1 =
      (symBorderMatrix prev.1 v_k (borderedDiag lam_k mu_k)).submatrix Fin.succ Fin.succ := rfl

/-- Constructive recursive reconstruction for the repaired `(d + 2) × (d + 2)` optimal
sliding-minor method (`1 ≤ d`, `d + 2 ≤ N`), taking `σ(A^{(1..d+1)})`,
`{σ(M_{k+1}^{(d+2)})}_{k=0}^{N-d-2}`, the `d * (d + 1) / 2` initial signs `sInit`, and only the
`N - d - 1` outermost band signs `sCol`. -/
noncomputable def reconstructSlidingOptimal {N d : ℕ} (hd : 1 ≤ d) (hd2 : d + 2 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ)
    (σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ)
    (sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ)
    (sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  assembleBandedFromSliding (Nat.le_of_succ_le hd2) fun k hk ↦
    (reconstructSlidingOptimalMinorAux hd hd2 σInit σOpt sInit sCol k hk).1

theorem reconstructSlidingOptimal_isBanded {N d : ℕ} (hd : 1 ≤ d) (hd2 : d + 2 ≤ N)
    (σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ)
    (σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ)
    (sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ)
    (sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ) :
    (reconstructSlidingOptimal hd hd2 σInit σOpt sInit sCol).IsBanded d d :=
  assembleBandedFromSliding_isBanded (Nat.le_of_succ_le hd2) _

/-- Exact recovery for the repaired `(d + 2) × (d + 2)` optimal sliding-minor method: if `1 ≤ d`,
`d + 2 ≤ N`, `A.IsBanded d d`, `IsSlidingMinorRegular A (d + 2)`, and at every sliding step `k`
(`k + (d + 2) ≤ N`) `stepAlgSolutions` has antipodal uniqueness `{v_k, -v_k}` and
`A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩ ≠ 0`, then `A` equals `reconstructSlidingOptimal` applied to its
spectral data, initial signs, and `N - d - 1` outermost band signs. -/
theorem eq_reconstructSlidingOptimal {N d : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hd : 1 ≤ d) (hd2 : d + 2 ≤ N) (hAb : A.IsBanded d d)
    (hreg : IsSlidingMinorRegular A (d + 2))
    (hantipodal : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      let hMk := hreg.2 k hk
      let b_k := leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))
      let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
      let lam_k : Fin (d + 1) → ℝ :=
        fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
      let mu_k : Fin (d + 2) → ℝ :=
        fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
      let xi_k : Fin (d + 1) → ℝ :=
        fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
      let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
      let v_k := slidingBorderVec A k (d + 1) hk
      (stepAlgSolutions d b_k xi_k Rsq_k 0 : Set (Fin (d + 1) → ℝ)) = {v_k, -v_k})
    (hne : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩ ≠ 0) :
    let hregInit : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hd2)).IsLeadingRegular :=
      (slidingPrincipalSubmatrix_zero_eq_leading A (Nat.le_of_succ_le hd2)) ▸
        (hreg.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
    let σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ := fun n hn i ↦
      (hreg.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i)
    let σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ := fun k hk j ↦
      (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (d + 2)).symm j)
    let sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ := fun _ hn ↦
      leadingSignIndicators hregInit hn
    let sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ := fun k hk ↦
      signInd (A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩)
    A = reconstructSlidingOptimal hd hd2 σInit σOpt sInit sCol := by
  classical
  dsimp only
  have hregInit : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hd2)).IsLeadingRegular :=
    (slidingPrincipalSubmatrix_zero_eq_leading A (Nat.le_of_succ_le hd2)) ▸
      (hreg.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
  let σInit : ∀ (n : ℕ), n ≤ d + 1 → Fin n → ℝ := fun n hn i ↦
    (hreg.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2))).eigenvaluesInc
      (Fin.cast (Fintype.card_fin n).symm i)
  let σOpt : ∀ (k : ℕ), k + (d + 2) ≤ N → Fin (d + 2) → ℝ := fun k hk j ↦
    (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
      (Fin.cast (Fintype.card_fin (d + 2)).symm j)
  let sInit : ∀ (n : ℕ), n + 1 ≤ d + 1 → Fin n → ℝ := fun _ hn ↦
    leadingSignIndicators hregInit hn
  let sCol : ∀ (k : ℕ), k + (d + 2) ≤ N → ℝ := fun k hk ↦
    signInd (A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩)
  refine eq_assembleBandedFromSliding_of_sliding_eq (Nat.le_of_succ_le hd2) hAb fun k ↦ ?_
  induction k with
  | zero =>
    intro hk0
    have htop := eq_reconstructLeadingTotal hregInit
      (σ := σInit)
      (fun n hn i ↦ by
        have hsub :
            (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hd2)).leadingPrincipalSubmatrix hn =
              A.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2)) := rfl
        exact (congrFun (IsHermitian.eigenvaluesInc_congr hsub
          (hregInit.isHermitian.leadingPrincipalSubmatrix hn)
          (hreg.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2)))) _).symm)
      (s := sInit) (fun _ _ ↦ rfl) (d + 1) le_rfl
    rw [leadingPrincipalSubmatrix_self] at htop
    exact htop.trans (slidingPrincipalSubmatrix_zero_eq_leading A (Nat.le_of_succ_le hd2)).symm
  | succ k ih =>
    intro hk
    have hk2 : k + (d + 2) ≤ N := by omega
    let prev := reconstructSlidingOptimalMinorAux hd hd2 σInit σOpt sInit sCol k (by omega)
    have hprev_eq : prev.1 = slidingPrincipalSubmatrix A k (d + 1) (by omega) := ih (by omega)
    let hMk := hreg.2 k hk2
    let Mk := slidingPrincipalSubmatrix A k (d + 2) hk2
    have hprev_lead : prev.1 = Mk.leadingPrincipalSubmatrix (Nat.le_succ (d + 1)) := hprev_eq
    have hb_eq : symmPosLastBasis prev.2 =
        leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1)) := by
      have : ∀ (C : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (hC : C.IsHermitian),
          C = Mk.leadingPrincipalSubmatrix (Nat.le_succ (d + 1)) →
          symmPosLastBasis hC = leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1)) := by
        rintro _ hC rfl; exact symmPosLastBasis_eq_of_isLeadingRegular hMk (Nat.le_succ (d + 1)) hC
      exact this prev.1 prev.2 hprev_lead
    let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
    let lam_k : Fin (d + 1) → ℝ :=
      fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
    have hlam_eq :
        (fun r : Fin (d + 1) ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)) =
          lam_k := by
      ext r; exact congrFun (IsHermitian.eigenvaluesInc_congr hprev_lead prev.2 hBk) _
    let mu_k : Fin (d + 2) → ℝ :=
      fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
    have hmu_eq : σOpt k hk2 = mu_k := rfl
    let xi_k : Fin (d + 1) → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
    let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
    let v_true := slidingBorderVec A k (d + 1) hk2
    have hstep := slidingBorderVec_mem_stepAlgSolutions hAb hreg hk2
    dsimp only at hstep
    have hset : (stepAlgSolutions d
        (leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))) xi_k Rsq_k 0 :
        Set (Fin (d + 1) → ℝ)) = {v_true, -v_true} := hantipodal k hk2
    let S_k := (stepAlgSolutions d
      (leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))) xi_k Rsq_k 0).filter
      fun v ↦ signInd (v ⟨1, by omega⟩) = sCol k hk2
    have hv_entry : v_true ⟨1, by omega⟩ = A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩ := by
      dsimp only [v_true]; rw [slidingBorderVec_apply]; congr 1
    have hv_mem_S : v_true ∈ S_k :=
      Finset.mem_filter.mpr ⟨hstep.2.1, by rw [hv_entry]⟩
    have hS_unique : ∀ v ∈ S_k, v = v_true := fun v hv ↦ by
      obtain ⟨hv_sol, hv_sgn⟩ := Finset.mem_filter.mp hv
      have hv_or : v = v_true ∨ v = -v_true := by
        rw [← Finset.mem_coe, hset] at hv_sol; simpa using hv_sol
      rcases hv_or with rfl | rfl
      · rfl
      · exfalso
        simp only [Pi.neg_apply, hv_entry, sCol] at hv_sgn
        rcases lt_trichotomy (A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩) 0 with hlt | heq | hgt
        · rw [signInd_neg_of_neg hlt, signInd_pos_of_nonneg (by linarith)] at hv_sgn
          norm_num at hv_sgn
        · exact hne k hk2 heq
        · rw [signInd_pos_of_nonneg hgt.le, signInd_neg_of_neg (by linarith)] at hv_sgn
          norm_num at hv_sgn
    have hborder_Mk : Mk = symBorderMatrix prev.1 v_true (borderedDiag lam_k mu_k) := by
      rw [hprev_lead, ← hstep.2.2.2]
      exact isHermitian_slidingPrincipalSubmatrix_succ_eq_symBorderMatrix hreg.1 hk2
    let b₀ := symmPosLastBasis prev.2
    let lam₀ : Fin (d + 1) → ℝ :=
      fun r ↦ prev.2.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
    let xi₀ : Fin (d + 1) → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd (σOpt k hk2) (lam₀ r) / nodalEraseProd lam₀ r (lam₀ r)))
    let Rsq₀ := ∑ r : Fin (d + 1), xi₀ r ^ 2
    let S₀ := (stepAlgSolutions d b₀ xi₀ Rsq₀ 0).filter
      fun v ↦ signInd (v ⟨1, by omega⟩) = sCol k hk2
    have hlam₀_eq : lam₀ = lam_k := hlam_eq
    have hb₀_eq : b₀ = leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1)) := hb_eq
    have hS_eq : S₀ = S_k := by
      dsimp only [S₀, S_k, Rsq₀, Rsq_k, xi₀, xi_k]
      rw [hb₀_eq, hlam₀_eq, hmu_eq]
    have hv_aux_eq :
        (if hne : S₀.Nonempty then Classical.choose hne else 0) = v_true := by
      split_ifs with hne
      · exact hS_unique _ (hS_eq ▸ Classical.choose_spec hne)
      · exact absurd (hS_eq.symm ▸ ⟨v_true, hv_mem_S⟩) hne
    rw [reconstructSlidingOptimalMinorAux_succ hd hd2 σInit σOpt sInit sCol k hk]
    change (symBorderMatrix prev.1 (if hne : S₀.Nonempty then Classical.choose hne else 0)
        (borderedDiag lam₀ (σOpt k hk2))).submatrix Fin.succ Fin.succ = _
    rw [hv_aux_eq, hlam₀_eq, hmu_eq, ← hborder_Mk]
    exact slidingPrincipalSubmatrix_trailing_eq A hk2

/-- Repaired uniqueness for the `(d + 2) × (d + 2)` optimal sliding-minor method: under antipodal
uniqueness of `stepAlgSolutions` and nonzero superdiagonal band entries
`A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩ ≠ 0` (`1 ≤ d`, `d + 2 ≤ N`), two `(d, d)`-banded matrices sharing
`σ(A^{(1..d+1)})`, `{σ(M_{k+1}^{(d+2)})}_{k=0}^{N-d-2}`, the `d * (d + 1) / 2` initial signs, and
the `N - d - 1` signs `signInd (A ⟨k + 1, _⟩ ⟨k + d + 1, _⟩)` are equal. -/
theorem sliding_optimal_repaired_unique {N d : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ}
    (hd : 1 ≤ d) (hd2 : d + 2 ≤ N) (hAb : A.IsBanded d d) (hBb : B.IsBanded d d)
    (hregA : IsSlidingMinorRegular A (d + 2)) (hregB : IsSlidingMinorRegular B (d + 2))
    (hantipodalA : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      let hMk := hregA.2 k hk
      let b_k := leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))
      let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
      let lam_k : Fin (d + 1) → ℝ :=
        fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
      let mu_k : Fin (d + 2) → ℝ :=
        fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
      let xi_k : Fin (d + 1) → ℝ :=
        fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
      let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
      (stepAlgSolutions d b_k xi_k Rsq_k 0 : Set (Fin (d + 1) → ℝ)) =
        {slidingBorderVec A k (d + 1) hk, -slidingBorderVec A k (d + 1) hk})
    (hantipodalB : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      let hMk := hregB.2 k hk
      let b_k := leadingEigenbasisPosLast hMk (d + 1) (Nat.le_succ (d + 1))
      let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
      let lam_k : Fin (d + 1) → ℝ :=
        fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 1)).symm r)
      let mu_k : Fin (d + 2) → ℝ :=
        fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin (d + 2)).symm j)
      let xi_k : Fin (d + 1) → ℝ :=
        fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
      let Rsq_k := ∑ r : Fin (d + 1), xi_k r ^ 2
      (stepAlgSolutions d b_k xi_k Rsq_k 0 : Set (Fin (d + 1) → ℝ)) =
        {slidingBorderVec B k (d + 1) hk, -slidingBorderVec B k (d + 1) hk})
    (hneA : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩ ≠ 0)
    (hneB : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      B ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩ ≠ 0)
    (hspec_init : ∀ (n : ℕ) (hn : n ≤ d + 1),
      (hregA.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2))).eigenvaluesInc =
        (hregB.1.leadingPrincipalSubmatrix (hn.trans (Nat.le_of_succ_le hd2))).eigenvaluesInc)
    (hspec_opt : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      (isHermitian_slidingPrincipalSubmatrix hregA.1 hk).eigenvaluesInc =
        (isHermitian_slidingPrincipalSubmatrix hregB.1 hk).eigenvaluesInc)
    (hsgn_init :
      let hregInitA : (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hd2)).IsLeadingRegular :=
        (slidingPrincipalSubmatrix_zero_eq_leading A (Nat.le_of_succ_le hd2)) ▸
          (hregA.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
      let hregInitB : (B.leadingPrincipalSubmatrix (Nat.le_of_succ_le hd2)).IsLeadingRegular :=
        (slidingPrincipalSubmatrix_zero_eq_leading B (Nat.le_of_succ_le hd2)) ▸
          (hregB.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ (d + 1))
      ∀ (n : ℕ) (hn : n + 1 ≤ d + 1),
        leadingSignIndicators hregInitA hn = leadingSignIndicators hregInitB hn)
    (hsgn_col : ∀ (k : ℕ) (hk : k + (d + 2) ≤ N),
      signInd (A ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩) =
        signInd (B ⟨k + 1, by omega⟩ ⟨k + d + 1, by omega⟩)) :
    A = B := by
  have hA := eq_reconstructSlidingOptimal hd hd2 hAb hregA hantipodalA hneA
  have hB := eq_reconstructSlidingOptimal hd hd2 hBb hregB hantipodalB hneB
  dsimp only at hA hB hsgn_init
  rw [hA, hB]
  congr 1
  · funext n hn i; rw [hspec_init n hn]
  · funext k hk j; rw [hspec_opt k hk]
  · funext n hn; exact hsgn_init n hn
  · funext k hk; exact hsgn_col k hk

/-- Intended-domain witness for both `reconstructSlidingMinimal` and `reconstructSlidingOptimal`:
for every `N ≥ 3`, the symmetric tridiagonal matrix `J = symTridiag N 0 (fun _ ↦ 1)` (`d = 1`)
jointly satisfies all hypotheses of the minimal (`2 × 2` sliding) and repaired optimal (`3 × 3`
sliding) reconstruction theorems, with unconditional antipodal uniqueness `{v_k, -v_k}` at every
sliding step. -/
theorem symTridiag_sliding_optimal_witness {N : ℕ} (_hN : 3 ≤ N) :
    let J := symTridiag N 0 (fun _ ↦ 1)
    J.IsBanded 1 1 ∧
      IsSlidingMinorRegular J 2 ∧
      IsSlidingMinorRegular J 3 ∧
      (∀ (k : ℕ) (hk : k + 3 ≤ N),
        let hMk := (isSlidingMinorRegular_symTridiag_zero_one N 3).2 k hk
        let b_k := leadingEigenbasisPosLast hMk 2 (by decide : 2 ≤ 3)
        let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
        let lam_k : Fin 2 → ℝ :=
          fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
        let mu_k : Fin 3 → ℝ :=
          fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
        let xi_k : Fin 2 → ℝ :=
          fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
        let Rsq_k := ∑ r : Fin 2, xi_k r ^ 2
        (stepAlgSolutions 1 b_k xi_k Rsq_k 0 : Set (Fin 2 → ℝ)) =
          {slidingBorderVec J k 2 hk, -slidingBorderVec J k 2 hk} ∧
        J ⟨k + 1, by omega⟩ ⟨k + 1 + 1, by omega⟩ = 1) := by
  dsimp only
  let J := symTridiag N 0 (fun _ ↦ 1)
  have hJb : J.IsBanded 1 1 := symTridiag_isBanded le_rfl 0 (fun _ ↦ 1)
  have hreg2 := isSlidingMinorRegular_symTridiag_zero_one N 2
  have hreg3 := isSlidingMinorRegular_symTridiag_zero_one N 3
  refine ⟨hJb, hreg2, hreg3, fun k hk ↦ ?_⟩
  let hMk := hreg3.2 k hk
  let b_k := leadingEigenbasisPosLast hMk 2 (by decide : 2 ≤ 3)
  let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let lam_k : Fin 2 → ℝ :=
    fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
  let mu_k : Fin 3 → ℝ :=
    fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
  let xi_k : Fin 2 → ℝ :=
    fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
  let Rsq_k := ∑ r : Fin 2, xi_k r ^ 2
  let v_k := slidingBorderVec J k 2 hk
  have hv0 : v_k 0 = 0 := slidingBorderVec_zero_eq_zero hJb hk
  have hj1 : J ⟨k + 1, by omega⟩ ⟨k + 2, by omega⟩ = 1 := by
    dsimp only [J]; rw [symTridiag_def, Matrix.of_apply]; simp [Fin.ext_iff]
  have hv1 : v_k 1 = 1 := hj1
  have hmem := (slidingBorderVec_mem_stepAlgSolutions hJb hreg3 hk).2.1
  have hRsq : Rsq_k = 1 := by
    obtain ⟨s₀, _, hs₀⟩ := mem_stepAlgSolutions_iff.mp hmem
    have hdot := bandedCandidateVec_dotProduct_self b_k xi_k s₀
    have hv_eq : slidingBorderVec J k (1 + 1) hk = v_k := rfl
    rw [hs₀, hv_eq, dotProduct, Fin.sum_univ_two, hv0, hv1] at hdot
    dsimp only [Rsq_k]; linarith
  refine ⟨?_, hj1⟩
  ext u
  simp only [Finset.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hu ↦ ?_, fun h ↦ h.elim (· ▸ hmem) (· ▸ neg_mem_stepAlgSolutions_iff.mp hmem)⟩
  obtain ⟨s, hs_le, rfl⟩ := mem_stepAlgSolutions_iff.mp hu
  have htail : bandedTailNormSq 1 (bandedCandidateVec b_k xi_k s) = Rsq_k :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hs_le)
  have hdot : bandedCandidateVec b_k xi_k s ⬝ᵥ bandedCandidateVec b_k xi_k s = Rsq_k :=
    bandedCandidateVec_dotProduct_self b_k xi_k s
  have hz := (forall_lt_eq_zero_iff_bandedTailNormSq_eq 1 hdot).mpr htail
  have hu0 : bandedCandidateVec b_k xi_k s 0 = 0 := hz 0 (by decide)
  rw [dotProduct, Fin.sum_univ_two, hu0, zero_mul, zero_add, hRsq, ← sq] at hdot
  rcases sq_eq_one_iff.mp hdot with hu1 | hu1
  · left; ext i; fin_cases i <;> [exact hu0.trans hv0.symm; exact hu1.trans hv1.symm]
  · right; ext i; fin_cases i
    · change bandedCandidateVec b_k xi_k s 0 = -v_k 0
      rw [hu0, hv0, neg_zero]
    · change bandedCandidateVec b_k xi_k s 1 = -v_k 1
      rw [hu1, hv1]

end OptimalSpectralInput

end Papers.arxiv_2106_01819
