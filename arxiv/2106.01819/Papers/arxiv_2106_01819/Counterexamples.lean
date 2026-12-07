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

public import Papers.arxiv_2106_01819.BandedAlgorithm
public import Papers.arxiv_2106_01819.ThreeByThreeExample

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Genuine-Carrier Counterexamples for Statement Discrepancies

This module establishes explicit counterexamples on canonical `Matrix`, `OrthonormalBasis`,
`Matrix.vandermonde`, and `Matrix.cauchySubMatrix` carriers under standard Lean axioms,
verifying every mathematical discrepancy documented in `Papers/arxiv_2106_01819/README.md`
while satisfying all standing and local assumptions of `arXiv:2106.01819v3` (leading regularity,
bandedness, invertibility, and nonzero denominators and sign-indicator arguments):

1. **Squared final eigenvector coordinate (`counterexample_eq310_eigenvector_last_sq`)**:
   on `symTridiag 3 0 (fun _ ↦ 1)` at `n = 2`, `k = 1`, the truncated denominator set is `{0}`
   with nonzero product `√2`, yet the truncated ratio is `-1 / √2 < 0` rather than `1 / 2`.
2. **Gow Cauchy inverse denominator order (`counterexample_eq323_cauchyInv_swapped_superscripts`)**:
   on a `3 × 3` regular matrix from `reconstructFromSpectra` (`![2]`, `![1, 3]`, `![0, 2, 4]`),
   denominator `x r - y k` gives `3 / 4 ≠ -3 / 4` at `(0, 0)` and `1 / 12 ≠ 1 / 4` at `(0, 1)`.
3. **Second `2 × 2 → 3 × 3` sign indicator (`counterexample_eq425_second_sign`)**:
   on `symTridiag 3 0 (fun _ ↦ 1)` and on `pentaWitnessFive^{(3)}` (`P₃ 0 2 = P₃ 1 2 = 1`),
   `-signInd (-s * M 1 2 * |α| + M 0 2) = 1 ≠ -1 = signInd (a ⬝ᵥ v₂)` away from `0`.
4. **Degenerate Case I eigenvector parameter indices (`counterexample_thm6_case_I_free_indices`)**:
   on `A₂ = diagonal ![0, 4]` and `A₃ = symBorderMatrix A₂ ![0, 2] 1` (`σ(A₃) = ![0, 0, 5]`),
   unit vector `![0, 1, 0]` (`r = 1 ∉ D`) fails `A₃ *ᵥ w = 0`, whereas `w 1 = -(1 / 2) * w 2`.
5. **Commuting pentadiagonal conics (`counterexample_eq590_commuting_conics_two_points`)**:
   on `pentaWitnessFive` (`n = 4`), `pentaCommutesCondition` (`Commute Q₁ Q₂`) holds, yet the
   circle and two conics intersect in `{![2, 1], ![-2, -1]}` of exact cardinality `2` (not `4`).
6. **Banded sphere summation limits (`counterexample_eq611_sphere_sum_indices`)**:
   1-based `n - d .. n - 1` gives `4 ≠ 5` on `pentaWitnessFive` and `0 ≠ 1` on `symTridiag 4`.
7. **Transposed Vandermonde inverse (`counterexample_lemma10_vandermonde_inv_transpose`)**:
   for `t = ![2, 3]` and `V = Matrix.vandermonde t`, the Viète formula at `(0, 1)` gives
   `-1 = ((Vᵀ)⁻¹) 0 1 ≠ -2 = (V⁻¹) 0 1`.
8. **Optimal sliding-minor sign & input (`counterexample_sec42_sign_and_input`)**:
   for `d = 2, N = 4`, negating row/col `3` of `pentaWitnessFive^{(4)}` preserves regularity,
   `(2, 2)`-bandedness, `A^{(1..3)}`, `σ(M₁^{(4)})`, and `signInd (A 0 2) = 1` while flipping
   `signInd (A 1 3)`; and a second regular `(2, 2)`-banded `4 × 4` matrix shares `A^{(1..2)}`,
   `signInd (A 0 2) = 1`, and vacuous `{M_k^{(4)}}` (`∅`) while differing on `A^{(3)}`.

## Main declarations

* `counterexample_eq310_eigenvector_last_sq`, `counterexample_eq323_cauchyInv_swapped_superscripts`
* `counterexample_eq425_second_sign`, `counterexample_thm6_case_I_free_indices`
* `counterexample_eq590_commuting_conics_two_points`, `counterexample_eq611_sphere_sum_indices`
* `counterexample_lemma10_vandermonde_inv_transpose`, `counterexample_sec42_sign_and_input`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819v3`):
  Eq (310), Eq (323), Eq (425), Theorem 6 Case I, Section 3.2.2, Eq (611), Lemma 10, Section 4.2.
-/

public section

open scoped BigOperators
open Finset Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### Internal Eigenbasis and Determinant Helpers -/

private lemma isHermitian_eigenvaluesInc_eq_of_orthonormalBasis {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    {lam : Fin m → ℝ} (hlam : Monotone lam)
    (hb : ∀ i : Fin m, M *ᵥ ⇑(b i) = lam i • ⇑(b i)) (k : Fin m) :
    hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) = lam k := by
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  let bRev := b.reindex e
  let lamRev : Fin (Fintype.card (Fin m)) → ℝ := fun j ↦
    lam (Fin.cast (Fintype.card_fin m) j).rev
  have hlamRev_ant : Antitone lamRev := fun _ _ hij ↦
    hlam (Fin.rev_le_rev.mpr (by simpa using hij))
  have hbRev : ∀ j, M.toEuclideanLin (bRev j) = lamRev j • bRev j := fun j ↦ by
    apply WithLp.ofLp_injective 2
    have he_symm : e.symm j = (Fin.cast (Fintype.card_fin m) j).rev := rfl
    simp only [bRev, OrthonormalBasis.reindex_apply, he_symm, toLpLin_apply, WithLp.ofLp_smul,
      lamRev]
    exact hb _
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace bRev hlamRev_ant hbRev
  rw [IsHermitian.eigenvaluesInc_def]
  have hcast :
      (Fin.cast (Fintype.card_fin m) (Fin.cast (Fintype.card_fin m).symm k).rev).rev = k := by
    ext; simp [Fin.val_rev]; omega
  exact (congrFun heq (Fin.cast (Fintype.card_fin m).symm k).rev).trans (congrArg lam hcast)

private lemma mk_orthonormalBasis_of_dotProduct {m : ℕ} (v : Fin m → Fin m → ℝ)
    (hdot : ∀ i j : Fin m, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)), ∀ i : Fin m, ⇑(b i) = v i := by
  let vecs : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (v i)
  have horth : Orthonormal ℝ vecs := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; exact hdot i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vecs) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  exact ⟨OrthonormalBasis.mk horth hspan,
    fun i ↦ congrArg WithLp.ofLp (congrFun (OrthonormalBasis.coe_mk horth hspan) i)⟩

private lemma symTridiag_three_spectra_and_last_sq (h2 : 2 ≤ 3) (h3 : 3 ≤ 3) :
    let hreg := isLeadingRegular_symTridiag_zero_one 3
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix h2
    let hA3 := hreg.isHermitian.leadingPrincipalSubmatrix h3
    (∀ r : Fin 2, hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r) =
      if r.1 = 0 then -1 else 1) ∧
    (∀ k : Fin 3, hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm k) =
      match k.1 with | 0 => -Real.sqrt 2 | 1 => 0 | _ => Real.sqrt 2) ∧
    (⇑(leadingEigenbasisPosLast hreg 3 h3 1) (Fin.last 2)) ^ 2 = 1 / 2 := by
  dsimp only
  let A := symTridiag 3 0 (fun _ ↦ 1)
  have hreg := isLeadingRegular_symTridiag_zero_one 3
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let u : Fin 2 → Fin 2 → ℝ := fun i j ↦
    match i.1, j.1 with | 0, 0 => -1 / Real.sqrt 2 | _, _ => 1 / Real.sqrt 2
  obtain ⟨b2, hb2⟩ := mk_orthonormalBasis_of_dotProduct u fun i j ↦ by
    rw [dotProduct, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> dsimp only [u] <;> simp <;>
      field_simp [hs2_ne] <;> nlinarith [hs2]
  let lam2 : Fin 2 → ℝ := fun r ↦ if r.1 = 0 then -1 else 1
  have hb2_eig : ∀ i : Fin 2, A.leadingPrincipalSubmatrix h2 *ᵥ ⇑(b2 i) = lam2 i • ⇑(b2 i) := by
    intro i; rw [hb2 i]; ext j; rw [mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [A, u, lam2, leadingPrincipalSubmatrix_apply, symTridiag_def] <;> ring
  have hlam_eq : ∀ r : Fin 2,
      (hreg.isHermitian.leadingPrincipalSubmatrix h2).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 2).symm r) = lam2 r := fun r ↦
    isHermitian_eigenvaluesInc_eq_of_orthonormalBasis _ b2
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam2]) hb2_eig r
  let w : Fin 3 → Fin 3 → ℝ := fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 / 2 | 0, 1 => -1 / Real.sqrt 2 | 0, _ => 1 / 2
    | 1, 0 => -1 / Real.sqrt 2 | 1, 1 => 0 | 1, _ => 1 / Real.sqrt 2
    | _, 0 => 1 / 2 | _, 1 => 1 / Real.sqrt 2 | _, _ => 1 / 2
  obtain ⟨b3, hb3⟩ := mk_orthonormalBasis_of_dotProduct w fun i j ↦ by
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> dsimp only [w] <;> simp <;>
      field_simp [hs2_ne] <;> nlinarith [hs2]
  let mu_vec : Fin 3 → ℝ := fun k ↦
    match k.1 with | 0 => -Real.sqrt 2 | 1 => 0 | _ => Real.sqrt 2
  have hb3_eig : ∀ k : Fin 3, A.leadingPrincipalSubmatrix h3 *ᵥ ⇑(b3 k) = mu_vec k • ⇑(b3 k) := by
    intro k; rw [hb3 k]; ext j; rw [mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases k <;> fin_cases j <;>
      simp [A, w, mu_vec, leadingPrincipalSubmatrix_apply, symTridiag_def] <;>
      field_simp [hs2_ne] <;> nlinarith [hs2]
  have hmu_eq : ∀ k : Fin 3,
      (hreg.isHermitian.leadingPrincipalSubmatrix h3).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 3).symm k) = mu_vec k := fun k ↦
    isHermitian_eigenvaluesInc_eq_of_orthonormalBasis _ b3
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [mu_vec]) hb3_eig k
  have hb3_pos : ∀ k : Fin 3, 0 < ⇑(b3 k) (Fin.last 2) := fun k ↦ by
    rw [hb3 k]; fin_cases k <;> simp [w, Fin.last]
  have hwb_eq : b3 = leadingEigenbasisPosLast hreg 3 h3 :=
    leadingEigenbasisPosLast_unique hreg h3 b3 (fun k ↦ by rw [hmu_eq k]; exact hb3_eig k) hb3_pos
  refine ⟨hlam_eq, hmu_eq, ?_⟩
  rw [← hwb_eq, hb3 1]
  change (1 / Real.sqrt 2) ^ 2 = 1 / 2
  rw [div_pow, one_pow, hs2]

/-! ### 1. Squared Final Eigenvector Coordinate Denominator Upper Limit -/

/-- On `symTridiag 3 0 (fun _ ↦ 1)` at `n = 2` and `k = 1 : Fin 3` (`λ_2^{(3)} = 0`), the
truncated denominator set `{r : Fin 2 | r.castSucc ≠ 1} = {0}` has nonzero product `√2`, yet the
truncated ratio is `-1 / √2 < 0` and unequal to the squared final eigenvector entry `1 / 2`. -/
theorem counterexample_eq310_eigenvector_last_sq :
    let A := symTridiag 3 0 (fun _ ↦ 1)
    let hreg := isLeadingRegular_symTridiag_zero_one 3
    let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let hA3 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 3)
    let lam : Fin 2 → ℝ := fun r ↦ hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
    let mu : Fin 3 → ℝ := fun j ↦ hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
    let wb := leadingEigenbasisPosLast hreg 3 (by decide : 3 ≤ 3)
    let k : Fin 3 := 1
    let S : Finset (Fin 2) := Finset.univ.filter fun r : Fin 2 ↦ r.castSucc ≠ k
    let truncRatio := (∏ r : Fin 2, (mu k - lam r)) / ∏ r ∈ S, (mu k - mu r.castSucc)
    let fullRatio := (∏ r : Fin 2, (mu k - lam r)) / ∏ r ∈ Finset.univ.erase k, (mu k - mu r)
    A.IsLeadingRegular ∧ S = {0} ∧ (∏ r ∈ S, (mu k - mu r.castSucc)) ≠ 0 ∧
      truncRatio < 0 ∧ (⇑(wb k) (Fin.last 2)) ^ 2 = 1 / 2 ∧
      fullRatio = (⇑(wb k) (Fin.last 2)) ^ 2 ∧ truncRatio ≠ (⇑(wb k) (Fin.last 2)) ^ 2 := by
  dsimp only
  obtain ⟨hlam, hmu, hlast⟩ := symTridiag_three_spectra_and_last_sq (by decide) (by decide)
  have hS : (Finset.univ.filter fun r : Fin 2 ↦ r.castSucc ≠ (1 : Fin 3)) = {0} := by decide
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  simp only [hlam, hmu, hS, hlast, Fin.val_one]
  have hnum : (∏ r : Fin 2, ((0 : ℝ) - if r.1 = 0 then -1 else 1)) = -1 := by
    rw [Fin.prod_univ_two]; norm_num
  have hden_trunc : (∏ r ∈ ({0} : Finset (Fin 2)),
      ((0 : ℝ) - match r.castSucc.1 with | 0 => -Real.sqrt 2 | 1 => 0 | _ => Real.sqrt 2)) =
      Real.sqrt 2 := by rw [Finset.prod_singleton]; simp
  have hden_full : (∏ r ∈ Finset.univ.erase (1 : Fin 3),
      ((0 : ℝ) - match r.1 with | 0 => -Real.sqrt 2 | 1 => 0 | _ => Real.sqrt 2)) = -2 := by
    rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide, Finset.prod_pair (by decide)]
    simp only [Fin.val_zero, Fin.val_two]; norm_num
  rw [hnum, hden_trunc, hden_full]
  have hlt : (-1 : ℝ) / Real.sqrt 2 < 0 := div_neg_of_neg_of_pos (by norm_num) hs2_pos
  exact ⟨isLeadingRegular_symTridiag_zero_one 3, trivial, hs2_pos.ne', hlt, trivial, by norm_num,
    by linarith⟩

/-! ### 2. Swapped Eigenvalue Superscripts in Gow's Cauchy Inverse Formula -/

private def ratInterlacingSpectra : (n : ℕ) → n ≤ 3 → Fin n → ℝ
  | 0, _ => Fin.elim0 | 1, _ => ![2] | 2, _ => ![1, 3] | 3, _ => ![0, 2, 4]
  | _ + 4, hn => False.elim (by omega)

private lemma ratInterlacingSpectra_strictMono (n : ℕ) (hn : n ≤ 3) :
    StrictMono (ratInterlacingSpectra n hn) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · intro i; exact Fin.elim0 i
  · intro i j hij; fin_cases i; fin_cases j; simp_all
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ratInterlacingSpectra]
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [ratInterlacingSpectra]; norm_num

private lemma ratInterlacingSpectra_interlaces (n : ℕ) (hn : n + 1 ≤ 3) (i : Fin n) :
    ratInterlacingSpectra (n + 1) hn i.castSucc <
        ratInterlacingSpectra n (Nat.le_of_succ_le hn) i ∧
      ratInterlacingSpectra n (Nat.le_of_succ_le hn) i <
        ratInterlacingSpectra (n + 1) hn i.succ := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · exact Fin.elim0 i
  · fin_cases i; simp [ratInterlacingSpectra]; norm_num
  · fin_cases i <;> simp [ratInterlacingSpectra]; norm_num

/-- There exists a leading-regular `3 × 3` symmetric matrix `A` with `σ(A^{(2)}) = ![1, 3]` and
`σ(A^{(3)}) = ![0, 2, 4]` whose Cauchy matrix `C = cauchySubMatrix x y` (`x = ![0, 2]`,
`y = ![1, 3]`) is invertible with all denominator factors nonzero, yet denominator `x r - y k`
gives `3 / 4 ≠ -3 / 4` at `(0, 0)` and `1 / 12 ≠ 1 / 4` at `(0, 1)`, whereas `y r - x k` equals
`(C⁻¹) r k` everywhere. -/
theorem counterexample_eq323_cauchyInv_swapped_superscripts :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (hreg : A.IsLeadingRegular),
      let hA2 := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 2)
      let hA3 := hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_refl 3)
      let y : Fin 2 → ℝ := fun r ↦ hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
      let mu : Fin 3 → ℝ := fun j ↦ hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
      let x : Fin 2 → ℝ := Fin.init mu
      let C := cauchySubMatrix x y
      let p := nodalPoly x
      let q := nodalPoly y
      let swappedFormula : Fin 2 → Fin 2 → ℝ := fun r k ↦
        (p.eval (y r) * q.eval (x k)) /
          ((x r - y k) * p.derivative.eval (x k) * q.derivative.eval (y r))
      y = ![1, 3] ∧ mu = ![0, 2, 4] ∧ IsUnit C ∧
        (∀ r k : Fin 2,
          x r - y k ≠ 0 ∧ p.derivative.eval (x k) ≠ 0 ∧ q.derivative.eval (y r) ≠ 0) ∧
        (C⁻¹) 0 0 = -3 / 4 ∧ swappedFormula 0 0 = 3 / 4 ∧ swappedFormula 0 0 ≠ (C⁻¹) 0 0 ∧
        (C⁻¹) 0 1 = 1 / 4 ∧ swappedFormula 0 1 = 1 / 12 ∧ swappedFormula 0 1 ≠ (C⁻¹) 0 1 ∧
        (∀ r k : Fin 2, (C⁻¹) r k =
          (p.eval (y r) * q.eval (x k)) /
            ((y r - x k) * p.derivative.eval (x k) * q.derivative.eval (y r))) := by
  let A := reconstructFromSpectra ratInterlacingSpectra ratInterlacingSpectra_strictMono
    ratInterlacingSpectra_interlaces (fun _ _ _ ↦ 1) (fun _ _ _ ↦ one_pow 2)
  let hreg := reconstructFromSpectra_isLeadingRegular ratInterlacingSpectra
    ratInterlacingSpectra_strictMono ratInterlacingSpectra_interlaces
    (fun _ _ _ ↦ 1) (fun _ _ _ ↦ one_pow 2)
  refine ⟨A, hreg, ?_⟩
  dsimp only
  have hy_eq : (fun r ↦ (hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 2)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 2).symm r)) = ![1, 3] := funext fun r ↦ by
    have hev := reconstructFromSpectra_eigenvaluesInc ratInterlacingSpectra
      ratInterlacingSpectra_strictMono ratInterlacingSpectra_interlaces
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ one_pow 2) 2 (Nat.le_succ 2)
      (Fin.cast (Fintype.card_fin 2).symm r)
    rw [hev, Fin.cast_cast, Fin.cast_refl, id_eq]; rfl
  have hmu_eq : (fun j ↦ (hreg.isHermitian.leadingPrincipalSubmatrix (Nat.le_refl 3)).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 3).symm j)) = ![0, 2, 4] := funext fun j ↦ by
    have hev := reconstructFromSpectra_eigenvaluesInc ratInterlacingSpectra
      ratInterlacingSpectra_strictMono ratInterlacingSpectra_interlaces
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ one_pow 2) 3 (Nat.le_refl 3)
      (Fin.cast (Fintype.card_fin 3).symm j)
    rw [hev, Fin.cast_cast, Fin.cast_refl, id_eq]; rfl
  have hx_eq : Fin.init (![0, 2, 4] : Fin 3 → ℝ) = ![0, 2] := by ext i; fin_cases i <;> rfl
  have hy_ap := congrFun hy_eq
  have hmu_ap := congrFun hmu_eq
  have hk_eq : ∀ k : Fin 2, (![0, 2, 4] : Fin 3 → ℝ) k.castSucc = (![0, 2] : Fin 2 → ℝ) k :=
    fun k ↦ by fin_cases k <;> rfl
  have hrep := fun r k : Fin 2 ↦ repaired_cauchyInv_derivative_eq
    (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg (Nat.le_succ 2)).injective
    (isLeadingRegular_strictMono_eigenvaluesInc_fin hreg (Nat.le_refl 3)).injective
    (fun j i heq ↦ hreg.ne_eigenvaluesInc hreg.isHermitian (Nat.le_refl 3)
      (Fin.cast (Fintype.card_fin 2).symm i) (Fin.cast (Fintype.card_fin 3).symm j) heq.symm) r k
  dsimp only at hrep
  simp_rw [hy_eq, hmu_eq, hy_ap, hmu_ap, hx_eq] at hrep ⊢
  simp_rw [hk_eq] at hrep
  let x0 : Fin 2 → ℝ := ![0, 2]
  let y0 : Fin 2 → ℝ := ![1, 3]
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 / 4 else -3 / 4
  have hinv_eq : (cauchySubMatrix x0 y0)⁻¹ = B := Matrix.inv_eq_right_inv (by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [x0, y0, B, cauchySubMatrix_apply] <;> norm_num)
  have hunit : IsUnit (cauchySubMatrix x0 y0) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    simp [x0, y0, cauchySubMatrix_apply]; norm_num
  have hp : nodalPoly x0 = (X - 0) * (X - C (2 : ℝ)) := by
    rw [nodalPoly_def, Fin.prod_univ_two]; simp [x0]
  have hq : nodalPoly y0 = (X - 1) * (X - C (3 : ℝ)) := by
    rw [nodalPoly_def, Fin.prod_univ_two]; simp [y0]
  have hp' : (nodalPoly x0).derivative = 2 * X - C (2 : ℝ) := by
    rw [hp, derivative_mul]; simp [map_ofNat]; ring
  have hq' : (nodalPoly y0).derivative = 2 * X - C (4 : ℝ) := by
    rw [hq, derivative_mul]; simp [map_ofNat]; ring
  have hnz : ∀ r k : Fin 2, x0 r - y0 k ≠ 0 ∧ (nodalPoly x0).derivative.eval (x0 k) ≠ 0 ∧
      (nodalPoly y0).derivative.eval (y0 r) ≠ 0 := fun r k ↦ by
    rw [hp', hq']; fin_cases r <;> fin_cases k <;> simp [x0, y0] <;> norm_num
  have hs00 : ((nodalPoly x0).eval (y0 0) * (nodalPoly y0).eval (x0 0)) /
      ((x0 0 - y0 0) * (nodalPoly x0).derivative.eval (x0 0) *
        (nodalPoly y0).derivative.eval (y0 0)) = 3 / 4 := by
    rw [hp', hq', hp, hq]; simp [x0, y0]; norm_num
  have hs01 : ((nodalPoly x0).eval (y0 0) * (nodalPoly y0).eval (x0 1)) /
      ((x0 0 - y0 1) * (nodalPoly x0).derivative.eval (x0 1) *
        (nodalPoly y0).derivative.eval (y0 0)) = 1 / 12 := by
    rw [hp', hq', hp, hq]; simp [x0, y0]; norm_num
  exact ⟨trivial, trivial, hunit, hnz, by rw [hinv_eq]; simp [B], hs00,
    by rw [hs00, hinv_eq]; simp [B]; norm_num,
    by rw [hinv_eq]; simp [B], hs01, by rw [hs01, hinv_eq]; simp [B], hrep⟩

/-! ### 3. Second Sign Indicator Formula in the `3 × 3` Reconstruction -/

/-- On `symTridiag 3 0 (fun _ ↦ 1)` and on `pentaWitnessFive.leadingPrincipalSubmatrix (3 ≤ 5)`
(where both `P₃ 0 2 = 1 ≠ 0` and `P₃ 1 2 = 1 ≠ 0`), `-s * M 1 2 * |α| + M 0 2 < 0` is strictly
nonzero, giving `-signInd (-s * M 1 2 * |α| + M 0 2) = 1 ≠ -1 = signInd (a ⬝ᵥ v₂)`. -/
theorem counterexample_eq425_second_sign :
    let A := symTridiag 3 0 (fun _ ↦ 1)
    let hregA := isLeadingRegular_symTridiag_zero_one 3
    let hA2 := hregA.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let lamA1 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lamA2 := hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let sA := signInd (A 0 1)
    let αA := -sA * Real.sqrt ((lamA2 - A 0 0) / (A 0 0 - lamA1))
    let aA := leadingBorderVec A (by decide : 2 + 1 ≤ 3)
    let v2A := eigvecTwo₂ (A 0 0) lamA1 lamA2 sA
    let P3 := pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)
    let hregP := pentaWitnessFive_isLeadingRegular.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)
    let hP2 := hregP.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let lamP1 := hP2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
    let lamP2 := hP2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
    let sP := signInd (P3 0 1)
    let αP := -sP * Real.sqrt ((lamP2 - P3 0 0) / (P3 0 0 - lamP1))
    let aP := leadingBorderVec P3 (by decide : 2 + 1 ≤ 3)
    let v2P := eigvecTwo₂ (P3 0 0) lamP1 lamP2 sP
    (A.IsLeadingRegular ∧ -sA * A 1 2 * |αA| + A 0 2 = -1 ∧ aA ⬝ᵥ v2A < 0 ∧
      signInd (aA ⬝ᵥ v2A) = -1 ∧ -signInd (-sA * A 1 2 * |αA| + A 0 2) = 1 ∧
      -signInd (-sA * A 1 2 * |αA| + A 0 2) ≠ signInd (aA ⬝ᵥ v2A)) ∧
    (P3.IsLeadingRegular ∧ P3 0 2 ≠ 0 ∧ P3 1 2 ≠ 0 ∧ -sP * P3 1 2 * |αP| + P3 0 2 < 0 ∧
      signInd (aP ⬝ᵥ v2P) = -1 ∧
      -signInd (-sP * P3 1 2 * |αP| + P3 0 2) ≠ signInd (aP ⬝ᵥ v2P)) := by
  dsimp only
  obtain ⟨hlamA_fn, -, -⟩ := symTridiag_three_spectra_and_last_sq (by decide) (by decide)
  have hlA1 : ((isLeadingRegular_symTridiag_zero_one 3).isHermitian.leadingPrincipalSubmatrix
      (by decide : 2 ≤ 3)).eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0) = -1 := by
    simpa using hlamA_fn 0
  have hlA2 : ((isLeadingRegular_symTridiag_zero_one 3).isHermitian.leadingPrincipalSubmatrix
      (by decide : 2 ≤ 3)).eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1) = 1 := by
    simpa using hlamA_fn 1
  let A := symTridiag 3 0 (fun _ ↦ 1)
  have hA00 : A 0 0 = 0 := by simp [A, symTridiag_def]
  have hsA : signInd (A 0 1) = 1 := by
    rw [show A 0 1 = 1 by simp [A, symTridiag_def]]; exact signInd_pos_of_nonneg (by norm_num)
  have hargA : -signInd (A 0 1) * A 1 2 *
      |-signInd (A 0 1) * Real.sqrt ((1 - A 0 0) / (A 0 0 - (-1)))| + A 0 2 = -1 := by
    rw [hsA, hA00]; simp [A, symTridiag_def]
  have hdotA : leadingBorderVec A (by decide : 2 + 1 ≤ 3) ⬝ᵥ
      eigvecTwo₂ (A 0 0) (-1) 1 (signInd (A 0 1)) < 0 := by
    simp only [dotProduct, Fin.sum_univ_two, leadingBorderVec_apply, eigvecTwo₂_def, hsA, hA00,
      Fin.isValue, ↓reduceIte, Fin.reduceEq]
    change A 0 2 * _ + A 1 2 * _ < 0
    rw [show A 0 2 = 0 by simp [A, symTridiag_def], show A 1 2 = 1 by simp [A, symTridiag_def],
      zero_mul, zero_add, one_mul, show -1 * Real.sqrt ((1 - (0 : ℝ)) / (0 - -1)) = -1 by norm_num]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hsgn_dotA : signInd (leadingBorderVec A (by decide : 2 + 1 ≤ 3) ⬝ᵥ
      eigvecTwo₂ (A 0 0) (-1) 1 (signInd (A 0 1))) = -1 := signInd_neg_of_neg hdotA
  have hsgn_badA : -signInd (-signInd (A 0 1) * A 1 2 *
      |-signInd (A 0 1) * Real.sqrt ((1 - A 0 0) / (A 0 0 - (-1)))| + A 0 2) = 1 := by
    rw [hargA, signInd_neg_of_neg (by norm_num)]; norm_num
  rw [hlA1, hlA2]
  refine ⟨⟨isLeadingRegular_symTridiag_zero_one 3, hargA, hdotA, hsgn_dotA, hsgn_badA,
    by linarith⟩, ?_⟩
  have hn35 : 3 ≤ 5 := by decide
  let hregP := pentaWitnessFive_isLeadingRegular.leadingPrincipalSubmatrix hn35
  let hP2 := hregP.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let lamP1 := hP2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lamP2 := hP2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  have hinterP :=
    isLeadingRegular_leadingEigenvalues_strictInterlacing hregP (n := 1) (by decide : 2 ≤ 3) 0
  dsimp only at hinterP
  rw [(isHermitian_diag_zero_eq_eigenvaluesInc hregP.isHermitian (by decide : 1 ≤ 3)).symm]
    at hinterP
  change lamP1 < pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 ∧
    pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 < lamP2 at hinterP
  have htrP : lamP1 + lamP2 = 8 := by
    have htr := isHermitian_trace_eq_sum_eigenvaluesInc hP2
    rw [Fin.sum_univ_two] at htr
    have htv : ((pentaWitnessFive.leadingPrincipalSubmatrix hn35).leadingPrincipalSubmatrix
        (by decide : 2 ≤ 3)).trace = 8 := by
      simp [Matrix.trace, Fin.sum_univ_two, pentaWitnessFive_apply]; norm_num
    linarith
  have hp00 : pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 = 3 := by
    simp [leadingPrincipalSubmatrix_apply, pentaWitnessFive_apply]
  have hp01 : signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) = 1 := by
    simp only [leadingPrincipalSubmatrix_apply, Fin.castLE_zero, Fin.val_zero,
      show (Fin.castLE hn35 1).1 = 1 from rfl, pentaWitnessFive_apply]
    exact signInd_pos_of_nonneg (by norm_num)
  have hp02 : pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 2 = 1 := by
    simp [leadingPrincipalSubmatrix_apply, pentaWitnessFive_apply]
  have hp12 : pentaWitnessFive.leadingPrincipalSubmatrix hn35 1 2 = 1 := by
    simp [leadingPrincipalSubmatrix_apply, pentaWitnessFive_apply]
  have hgt1 : 1 < (lamP2 - 3) / (3 - lamP1) := by
    rw [hp00] at hinterP; rw [one_lt_div (sub_pos.mpr hinterP.1)]; linarith
  have hsqrt_gt1 : 1 < Real.sqrt ((lamP2 - 3) / (3 - lamP1)) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hgt1
  have hargP_neg : -signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
      pentaWitnessFive.leadingPrincipalSubmatrix hn35 1 2 *
      |-signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
        Real.sqrt ((lamP2 - pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0) /
          (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 - lamP1))| +
      pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 2 < 0 := by
    simp only [hp01, hp12, hp02, hp00, neg_mul, one_mul, abs_neg,
      abs_of_pos (lt_trans zero_lt_one hsqrt_gt1)]
    linarith [hsqrt_gt1]
  have hrepP := (signsTwoToThree_repaired hregP).2
  have hsgn_true : signInd (leadingBorderVec (pentaWitnessFive.leadingPrincipalSubmatrix hn35)
      (by decide : 2 + 1 ≤ 3) ⬝ᵥ eigvecTwo₂ (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0)
      lamP1 lamP2 (signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1))) = -1 := by
    rw [hrepP]; refine signInd_neg_of_neg ?_
    change -signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
        pentaWitnessFive.leadingPrincipalSubmatrix hn35 1 2 *
        |-signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
          Real.sqrt ((lamP2 - pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0) /
            (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 - lamP1))| -
        pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 2 < 0
    simp only [hp01, hp12, hp02, hp00, neg_mul, one_mul, abs_neg,
      abs_of_pos (lt_trans zero_lt_one hsqrt_gt1)]
    linarith [hsqrt_gt1]
  have hsgn_badP : -signInd (-signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
      pentaWitnessFive.leadingPrincipalSubmatrix hn35 1 2 *
      |-signInd (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 1) *
        Real.sqrt ((lamP2 - pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0) /
          (pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 0 - lamP1))| +
      pentaWitnessFive.leadingPrincipalSubmatrix hn35 0 2) = 1 := by
    rw [signInd_neg_of_neg hargP_neg]; norm_num
  exact ⟨hregP, by rw [hp02]; norm_num, by rw [hp12]; norm_num, hargP_neg, hsgn_true, by linarith⟩

/-! ### 4. Degenerate First-Case Free vs. Fixed Eigenvector Parameter Indices -/

/-- On `A₂ = diagonal ![0, 4]` and `A₃ = symBorderMatrix A₂ ![0, 2] 1`, all first-case degeneracy
hypotheses hold at `λ = 0` (`degenSet 2 0 0 = {0}`, `degenNextSetI 2 0 0 = {0, 1}`,
`σ(A₃) = ![0, 0, 5]`), yet unit vector `w = ![0, 1, 0]` supported on `r = 1 ∉ degenSet 2 0 0`
fails `A₃ *ᵥ w = 0 • w`, whereas `A₃ *ᵥ w = 0 • w ↔ w 1 = -(1 / 2) * w 2`. -/
theorem counterexample_thm6_case_I_free_indices :
    let A2 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 4]
    let a : Fin 2 → ℝ := ![0, 2]
    let A3 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix A2 a 1
    let b := EuclideanSpace.basisFun (Fin 2) ℝ
    let lam : Fin 2 → ℝ := ![0, 4]
    let mu : Fin 3 → ℝ := ![0, 0, 5]
    let wBad : Fin 3 → ℝ := ![0, 1, 0]
    ∃ (hA2 : A2.IsHermitian) (hA3 : A3.IsHermitian)
      (wb : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      (∀ r : Fin 2, A2 *ᵥ ⇑(b r) = lam r • ⇑(b r)) ∧
      (∀ r : Fin 2, hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r) = lam r) ∧
      (∀ k : Fin 3, A3 *ᵥ ⇑(wb k) = mu k • ⇑(wb k)) ∧
      (∀ k : Fin 3, hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm k) = mu k) ∧
      degenSet 2 0 0 = {0} ∧ degenNextSetI 2 0 0 = {0, 1} ∧ (1 : Fin 2) ∉ degenSet 2 0 0 ∧
      wBad ⬝ᵥ wBad = 1 ∧ Fin.init wBad ⬝ᵥ ⇑(b 0) = 0 ∧ Fin.init wBad ⬝ᵥ ⇑(b 1) = 1 ∧
      A3 *ᵥ wBad ≠ (0 : ℝ) • wBad ∧
      (∀ w : Fin 3 → ℝ, A3 *ᵥ w = (0 : ℝ) • w ↔ w 1 = -(1 / 2) * w 2) := by
  dsimp only
  let A2 : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 4]
  let a : Fin 2 → ℝ := ![0, 2]
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix A2 a 1
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let lam : Fin 2 → ℝ := ![0, 4]
  let mu : Fin 3 → ℝ := ![0, 0, 5]
  have hA2 : A2.IsHermitian := isHermitian_diagonal_of_self_adjoint lam (by ext i; simp)
  have hA3 : A3.IsHermitian := (isHermitian_symBorderMatrix_iff_of_trivialStar A2 a 1).mpr hA2
  have hb : ∀ r : Fin 2, A2 *ᵥ ⇑(b r) = lam r • ⇑(b r) := fun r ↦ by
    ext i; fin_cases r <;> fin_cases i <;>
      simp [A2, b, lam, EuclideanSpace.basisFun_apply, mulVec_diagonal]
  have hlam_inc : ∀ r : Fin 2, hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r) =
      lam r := fun r ↦
    isHermitian_eigenvaluesInc_eq_of_orthonormalBasis hA2 b
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [lam]) hb r
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_ne : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  let v3 : Fin 3 → Fin 3 → ℝ := fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1 | 1, 1 => 1 / Real.sqrt 5 | 1, 2 => -2 / Real.sqrt 5
    | 2, 1 => 2 / Real.sqrt 5 | 2, 2 => 1 / Real.sqrt 5 | _, _ => 0
  obtain ⟨wb, hwb_coe⟩ := mk_orthonormalBasis_of_dotProduct v3 fun i j ↦ by
    rw [dotProduct, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> dsimp only [v3] <;> simp <;>
      field_simp [hs5_ne] <;> nlinarith [hs5]
  have hA3_entry : ∀ i j : Fin 3, A3 i j =
      match i.1, j.1 with
      | 1, 1 => 4 | 1, 2 => 2 | 2, 1 => 2 | 2, 2 => 1 | _, _ => 0 := fun i j ↦ by
    change symBorderMatrix A2 a 1 i j = _
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rw [symBorderMatrix_apply_last_last]; rfl
      | cast j' => rw [symBorderMatrix_apply_last_castSucc]; fin_cases j' <;> simp [a]
    | cast i' =>
      induction j using Fin.lastCases with
      | last => rw [symBorderMatrix_apply_castSucc_last]; fin_cases i' <;> simp [a]
      | cast j' =>
        rw [symBorderMatrix_apply_castSucc_castSucc]; fin_cases i' <;> fin_cases j' <;> simp [A2]
  have hwb_eig : ∀ k : Fin 3, A3 *ᵥ ⇑(wb k) = mu k • ⇑(wb k) := fun k ↦ by
    rw [hwb_coe k]; ext j; rw [mulVec, dotProduct, Fin.sum_univ_three]
    fin_cases k <;> fin_cases j <;>
      simp only [hA3_entry, v3, mu, Pi.smul_apply, smul_eq_mul, Fin.isValue] <;>
      dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      field_simp [hs5_ne] <;> nlinarith [hs5]
  have hmu_inc : ∀ k : Fin 3, hA3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm k) =
      mu k := fun k ↦
    isHermitian_eigenvaluesInc_eq_of_orthonormalBasis hA3 wb
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [mu]) hwb_eig k
  have hD : degenSet 2 0 0 = {0} := by ext r; fin_cases r <;> simp
  have hDI : degenNextSetI 2 0 0 = {0, 1} := by ext k; fin_cases k <;> simp
  have hbad_ne : A3 *ᵥ (![0, 1, 0] : Fin 3 → ℝ) ≠ (0 : ℝ) • (![0, 1, 0] : Fin 3 → ℝ) := fun hEq ↦ by
    have h1 := congrFun hEq 1
    simp [mulVec, dotProduct, Fin.sum_univ_three, hA3_entry] at h1
  have heig_iff : ∀ w : Fin 3 → ℝ, A3 *ᵥ w = (0 : ℝ) • w ↔ w 1 = -(1 / 2) * w 2 := fun w ↦
    ⟨fun hw ↦ by
      have h1 := congrFun hw 1
      simp only [mulVec, dotProduct, Fin.sum_univ_three, hA3_entry, zero_smul, Pi.zero_apply,
        Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two] at h1; linarith,
     fun hw1 ↦ by
      ext i; fin_cases i <;>
        simp only [mulVec, dotProduct, Fin.sum_univ_three, hA3_entry, zero_smul, Pi.zero_apply,
          Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two] <;>
        linarith⟩
  refine ⟨hA2, hA3, wb, hb, hlam_inc, hwb_eig, hmu_inc, hD, hDI, by simp [hD],
    by simp [dotProduct, Fin.sum_univ_three],
    by simp [Fin.init, EuclideanSpace.basisFun_apply, dotProduct],
    by simp [Fin.init, EuclideanSpace.basisFun_apply, dotProduct], hbad_ne, heig_iff⟩

/-! ### 5. Commuting Pentadiagonal Conic Matrices with Only Two Intersection Points -/

/-- On `A = pentaWitnessFive` (`n = 4`), `A` is leading regular, `(2, 2)`-banded, not
`(1, 1)`-banded, and has invertible `A^{(4)}`; `Q₁ = conicFirstForm A` and `Q₂ = conicInvForm A`
satisfy `pentaCommutesCondition` (`Commute Q₁ Q₂`), yet the common intersection of the circle and
both conics equals `{![2, 1], ![-2, -1]}`, of exact cardinality `2` (not `4`). -/
theorem counterexample_eq590_commuting_conics_two_points :
    let A := pentaWitnessFive
    let hn : 4 + 1 ≤ 5 := by decide
    let hn0 : 4 ≤ 5 := by decide
    let h2 : 2 ≤ 4 := by decide
    let Q₁ := conicFirstForm A hn h2
    let Q₂ := conicInvForm A hn0 h2
    let Rsq := leadingBorderNormSq A hn
    let ρ₁ := ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A.leadingPrincipalSubmatrix hn0 ^ 3).trace - leadingTraceDiff A hn ^ 3) / 3
    let ρ₂ := leadingTraceDiff A hn -
      (A.leadingPrincipalSubmatrix hn).det / (A.leadingPrincipalSubmatrix hn0).det
    let S : Set (Fin 2 → ℝ) :=
      {u : Fin 2 → ℝ | u ⬝ᵥ u = Rsq ∧ u ⬝ᵥ (Q₁ *ᵥ u) = ρ₁ ∧ u ⬝ᵥ (Q₂ *ᵥ u) = ρ₂}
    A.IsLeadingRegular ∧ A.IsBanded 2 2 ∧ ¬ A.IsBanded 1 1 ∧
      (A.leadingPrincipalSubmatrix hn0).det ≠ 0 ∧
      pentaCommutesCondition A hn h2 ∧ Commute Q₁ Q₂ ∧ Rsq = 5 ∧ ρ₁ = 0 ∧ ρ₂ = -10 ∧
      S = ({![2, 1], ![-2, -1]} : Set (Fin 2 → ℝ)) ∧ (![2, 1] : Fin 2 → ℝ) ≠ ![-2, -1] ∧
      (∃ F : Finset (Fin 2 → ℝ), (↑F : Set (Fin 2 → ℝ)) = S ∧ F.card = 2) ∧
      (∀ F : Finset (Fin 2 → ℝ), (↑F : Set (Fin 2 → ℝ)) = S → F.card = 2) := by
  dsimp only
  let A := pentaWitnessFive
  let hn : 4 + 1 ≤ 5 := by decide
  let hn0 : 4 ≤ 5 := by decide
  let h2 : 2 ≤ 4 := by decide
  have hdet4 : (A.leadingPrincipalSubmatrix hn0).det ≠ 0 :=
    pentaWitnessFive_leading_det_ne_zero.2.2.2
  let B4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 2 => 1 | 0, 3 => -1 | 1, 3 => 1 | 2, 0 => 1 | 2, 2 => -3 | 2, 3 => 2
    | 3, 0 => -1 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => -6 | _, _ => 0
  have hinv4 : (A.leadingPrincipalSubmatrix hn0)⁻¹ = B4 := Matrix.inv_eq_right_inv (by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      simp [A, B4, leadingPrincipalSubmatrix_apply, pentaWitnessFive_apply] <;> norm_num)
  have hQ1 : conicFirstForm A hn h2 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conicFirstForm_apply, A, pentaWitnessFive_apply]
  have hQ2 : conicInvForm A hn0 h2 = ![![-3, 2], ![2, -6]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [conicInvForm_apply, hinv4, B4]
  have hcomm_cond : pentaCommutesCondition A hn h2 := by
    rw [pentaCommutesCondition_def, hQ1, hQ2]; simp
  have ha_eq : leadingBorderVec A hn = ![0, 0, 2, 1] := by
    ext i; fin_cases i <;> simp [A, pentaWitnessFive_apply]
  have hh_eq : leadingTraceDiff A hn = 0 := by
    rw [isHermitian_leadingTraceDiff_eq_diag pentaWitnessFive_isHermitian hn]
    simp [pentaWitnessFive_apply]
  have hRsq : leadingBorderNormSq A hn = 5 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct pentaWitnessFive_isHermitian hn, ha_eq]
    simp [dotProduct, Fin.sum_univ_four]; norm_num
  have hρ1 : ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
      (A.leadingPrincipalSubmatrix hn0 ^ 3).trace - leadingTraceDiff A hn ^ 3) / 3 = 0 := by
    have hcub := isHermitian_leadingBorderVec_cubic_eq_trace pentaWitnessFive_isHermitian hn
    dsimp only at hcub
    have hmul_a : leadingBorderVec A hn ⬝ᵥ (A.leadingPrincipalSubmatrix hn0 *ᵥ
        leadingBorderVec A hn) = 0 := by
      rw [ha_eq]
      simp [A, mulVec, dotProduct, Fin.sum_univ_four, leadingPrincipalSubmatrix_apply,
        pentaWitnessFive_apply]
    rw [hh_eq] at hcub ⊢; linarith
  have hρ2 : leadingTraceDiff A hn -
      (A.leadingPrincipalSubmatrix hn).det / (A.leadingPrincipalSubmatrix hn0).det = -10 := by
    rw [← isHermitian_leadingBorderVec_inv_eq_det pentaWitnessFive_isHermitian hn hdet4,
      hinv4, ha_eq]
    simp [B4, mulVec, dotProduct, Fin.sum_univ_four]; norm_num
  have hS_eq : {u : Fin 2 → ℝ | u ⬝ᵥ u = leadingBorderNormSq A hn ∧
      u ⬝ᵥ (conicFirstForm A hn h2 *ᵥ u) = ((A.leadingPrincipalSubmatrix hn ^ 3).trace -
        (A.leadingPrincipalSubmatrix hn0 ^ 3).trace - leadingTraceDiff A hn ^ 3) / 3 ∧
      u ⬝ᵥ (conicInvForm A hn0 h2 *ᵥ u) = leadingTraceDiff A hn -
        (A.leadingPrincipalSubmatrix hn).det / (A.leadingPrincipalSubmatrix hn0).det} =
      ({![2, 1], ![-2, -1]} : Set (Fin 2 → ℝ)) := by
    rw [hRsq, hQ1, hQ2, hρ1, hρ2]; ext u
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, zero_mulVec,
      dotProduct_zero, true_and]
    refine ⟨fun ⟨hu_norm, hu_q2⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> simp [dotProduct, mulVec, Fin.sum_univ_two] <;> norm_num⟩
    simp only [dotProduct, Fin.sum_univ_two, mulVec, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at hu_norm hu_q2
    have hx : u 0 = 2 * u 1 := by
      have : (u 0 - 2 * u 1) ^ 2 = 0 := by linarith
      nlinarith
    rcases sq_eq_one_iff.mp (show u 1 ^ 2 = 1 by nlinarith) with hy | hy
    · left; ext i; fin_cases i <;> simp [hx, hy]
    · right; ext i; fin_cases i <;> simp [hx, hy]
  have hne : (![2, 1] : Fin 2 → ℝ) ≠ ![-2, -1] := fun hEq ↦ by
    have h0 := congrFun hEq 0; simp at h0; norm_num at h0
  classical
  let F₀ : Finset (Fin 2 → ℝ) := {![2, 1], ![-2, -1]}
  have hF₀_coe : (↑F₀ : Set (Fin 2 → ℝ)) = ({![2, 1], ![-2, -1]} : Set (Fin 2 → ℝ)) := by simp [F₀]
  have hF₀_card : F₀.card = 2 := Finset.card_pair hne
  refine ⟨pentaWitnessFive_isLeadingRegular, pentaWitnessFive_isBanded.1,
    pentaWitnessFive_isBanded.2, hdet4, hcomm_cond,
    (pentaCommutesCondition_iff_commute pentaWitnessFive_isHermitian hn h2).mp hcomm_cond,
    hRsq, hρ1, hρ2, hS_eq, hne, ⟨F₀, hF₀_coe.trans hS_eq.symm, hF₀_card⟩, fun F hF ↦ ?_⟩
  rw [Finset.coe_injective (hF.trans (hS_eq.trans hF₀_coe.symm)), hF₀_card]

/-! ### 6. Banded Sphere Condition Summation Index Limits -/

/-- On `A = pentaWitnessFive` (`d = 2, n = 4`) and `J = symTridiag 4 0 (fun _ ↦ 1)` (`d = 1,
n = 3`), `bandedTailNormSq d a = leadingBorderNormSq`, whereas summing 1-based indices
`n - d .. n - 1` gives `4 ≠ 5` on `A` and `0 ≠ 1` on `J`. -/
theorem counterexample_eq611_sphere_sum_indices :
    let A := pentaWitnessFive
    let hnA : 4 + 1 ≤ 5 := by decide
    let aA := leadingBorderVec A hnA
    let shiftSumA :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ 4 - 2 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 4 - 1), aA k ^ 2
    let J := symTridiag 4 0 (fun _ ↦ 1)
    let hnJ : 3 + 1 ≤ 4 := by decide
    let aJ := leadingBorderVec J hnJ
    let shiftSumJ :=
      ∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ 3 - 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 3 - 1), aJ k ^ 2
    (A.IsLeadingRegular ∧ A.IsBanded 2 2 ∧ leadingBorderNormSq A hnA = 5 ∧
      bandedTailNormSq 2 aA = leadingBorderNormSq A hnA ∧
      shiftSumA = 4 ∧ shiftSumA ≠ leadingBorderNormSq A hnA) ∧
    (J.IsLeadingRegular ∧ J.IsBanded 1 1 ∧ leadingBorderNormSq J hnJ = 1 ∧
      bandedTailNormSq 1 aJ = leadingBorderNormSq J hnJ ∧
      shiftSumJ = 0 ∧ shiftSumJ ≠ leadingBorderNormSq J hnJ) := by
  dsimp only
  let hnA : 4 + 1 ≤ 5 := by decide
  have haA : leadingBorderVec pentaWitnessFive hnA = ![0, 0, 2, 1] := by
    ext i; fin_cases i <;> simp [pentaWitnessFive_apply]
  have hnormA : leadingBorderNormSq pentaWitnessFive hnA = 5 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct pentaWitnessFive_isHermitian hnA, haA]
    simp [dotProduct, Fin.sum_univ_four]; norm_num
  have hshiftA : (∑ k ∈ Finset.univ.filter (fun k : Fin 4 ↦ 4 - 2 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 4 - 1),
      leadingBorderVec pentaWitnessFive hnA k ^ 2) = 4 := by
    rw [show (Finset.univ.filter fun k : Fin 4 ↦ 4 - 2 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 4 - 1) = {1, 2} by
      decide, Finset.sum_pair (by decide), haA]; norm_num
  let J := symTridiag 4 0 (fun _ ↦ 1)
  let hnJ : 3 + 1 ≤ 4 := by decide
  have hJb : J.IsBanded 1 1 := symTridiag_isBanded le_rfl 0 (fun _ ↦ 1)
  have haJ : leadingBorderVec J hnJ = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [J, symTridiag_def]
  have hnormJ : leadingBorderNormSq J hnJ = 1 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct
      (isHermitian_symTridiag 4 0 (fun _ ↦ 1)) hnJ, haJ]; simp [dotProduct, Fin.sum_univ_three]
  have hshiftJ : (∑ k ∈ Finset.univ.filter (fun k : Fin 3 ↦ 3 - 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 3 - 1),
      leadingBorderVec J hnJ k ^ 2) = 0 := by
    rw [show (Finset.univ.filter fun k : Fin 3 ↦ 3 - 1 ≤ k.1 + 1 ∧ k.1 + 1 ≤ 3 - 1) = {1} by
      decide, Finset.sum_singleton, haJ]; norm_num
  exact ⟨⟨pentaWitnessFive_isLeadingRegular, pentaWitnessFive_isBanded.1, hnormA,
      isBanded_bandedTailNormSq_leadingBorderVec_eq pentaWitnessFive_isHermitian
        pentaWitnessFive_isBanded.1 hnA, hshiftA, by linarith⟩,
    ⟨isLeadingRegular_symTridiag_zero_one 4, hJb, hnormJ,
      isBanded_bandedTailNormSq_leadingBorderVec_eq
        (isHermitian_symTridiag 4 0 (fun _ ↦ 1)) hJb hnJ, hshiftJ, by linarith⟩⟩

/-! ### 7. Transposed Vandermonde Inverse Row/Column Convention -/

/-- For `t = ![2, 3] : Fin 2 → ℝ` and `V = Matrix.vandermonde t` (`V i j = t i ^ j.1`), `t` is
injective, `IsUnit V`, and `(V⁻¹) 0 1 = -2`, whereas the Viète ratio with deleted node `t 0` has
nonzero denominator `-1` and equals `-1 = ((Vᵀ)⁻¹) 0 1 = (vandermondeInvFormula t)ᵀ 0 1 ≠
(V⁻¹) 0 1`. -/
theorem counterexample_lemma10_vandermonde_inv_transpose :
    let t : Fin 2 → ℝ := ![2, 3]
    let V := Matrix.vandermonde t
    let vieteTransposeEntry :=
      ((-1 : ℝ) ^ (2 - 1 - (1 : Fin 2).1) *
        ((Finset.univ.erase (0 : Fin 2)).val.map t).esymm (2 - 1 - (1 : Fin 2).1)) /
        nodalEraseProd t 0 (t 0)
    Function.Injective t ∧ (∀ i j : Fin 2, V i j = t i ^ j.1) ∧ IsUnit V ∧
      nodalEraseProd t 0 (t 0) ≠ 0 ∧ (V⁻¹) 0 1 = -2 ∧
      vieteTransposeEntry = (vandermondeInvFormula t)ᵀ 0 1 ∧
      vieteTransposeEntry = ((Vᵀ)⁻¹) 0 1 ∧ vieteTransposeEntry = -1 ∧
      vieteTransposeEntry ≠ (V⁻¹) 0 1 := by
  dsimp only
  let t : Fin 2 → ℝ := ![2, 3]
  have ht : Function.Injective t := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hnod : nodalEraseProd t 0 (t 0) = -1 := by
    rw [nodalEraseProd_def, show Finset.univ.erase (0 : Fin 2) = {1} by decide,
      Finset.prod_singleton]; simp [t]; norm_num
  let Bv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i.1, j.1 with | 0, 0 => 3 | 0, 1 => -2 | 1, 0 => -1 | _, _ => 1
  have hvinv : (Matrix.vandermonde t)⁻¹ 0 1 = -2 := by
    have hmulV : Matrix.vandermonde t * Bv = 1 := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [t, Bv, Matrix.vandermonde_apply] <;> norm_num
    rw [Matrix.inv_eq_right_inv hmulV]; simp [Bv]
  have hviete_val : ((-1 : ℝ) ^ (2 - 1 - (1 : Fin 2).1) *
      ((Finset.univ.erase (0 : Fin 2)).val.map t).esymm (2 - 1 - (1 : Fin 2).1)) /
      nodalEraseProd t 0 (t 0) = -1 := by rw [hnod]; simp
  exact ⟨ht, fun i j ↦ Matrix.vandermonde_apply t i j, isUnit_vandermonde_iff.mpr ht,
    by linarith, hvinv, by rw [Matrix.transpose_apply, vandermondeInvFormula_apply],
    (paper_vandermonde_transpose_inv_apply ht 0 1).symm, hviete_val, by linarith⟩

/-! ### 8. Optimal Sliding-Minor Sign Indicator and Omitted Initial Spectra -/

private def sec42AltPentaFour : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    match i.1, j.1 with
    | 0, 0 => 3 | 0, 1 => 1 | 0, 2 => 1 | 1, 0 => 1 | 1, 1 => 5 | 1, 3 => 1
    | 2, 0 => 1 | 3, 1 => 1 | _, _ => 0

private lemma det_fin_three_eval {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R)
    {a00 a01 a02 a10 a11 a12 a20 a21 a22 : R}
    (h00 : M 0 0 = a00) (h01 : M 0 1 = a01) (h02 : M 0 2 = a02)
    (h10 : M 1 0 = a10) (h11 : M 1 1 = a11) (h12 : M 1 2 = a12)
    (h20 : M 2 0 = a20) (h21 : M 2 1 = a21) (h22 : M 2 2 = a22) :
    M.det = a00 * a11 * a22 + a01 * a12 * a20 + a02 * a10 * a21 -
      a02 * a11 * a20 - a01 * a10 * a22 - a00 * a12 * a21 := by
  rw [det_fin_three, h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring

private lemma sec42AltPentaFour_charmatrix_entry (i j : Fin 4) :
    sec42AltPentaFour.charmatrix i j =
      match i.1, j.1 with
      | 0, 0 => X - 3 | 0, 1 => -1 | 0, 2 => -1 | 1, 0 => -1 | 1, 1 => X - 5 | 1, 3 => -1
      | 2, 0 => -1 | 2, 2 => X | 3, 1 => -1 | 3, 3 => X | _, _ => 0 := by
  fin_cases i <;> fin_cases j <;> simp [charmatrix, sec42AltPentaFour, map_ofNat]

private lemma sec42AltPentaFour_leading_charmatrix {n : ℕ} (hn : n ≤ 4) (i j : Fin n) :
    (sec42AltPentaFour.leadingPrincipalSubmatrix hn).charmatrix i j =
      sec42AltPentaFour.charmatrix (Fin.castLE hn i) (Fin.castLE hn j) := by
  by_cases hij : i = j
  · subst hij; simp [charmatrix_apply_eq]
  · have hne : Fin.castLE hn i ≠ Fin.castLE hn j := fun h ↦ hij (Fin.castLE_injective hn h)
    simp [hij, hne]

private lemma sec42AltPentaFour_isLeadingRegular : sec42AltPentaFour.IsLeadingRegular := by
  have hH : sec42AltPentaFour.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sec42AltPentaFour]
  have hp1 : (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 1 ≤ 4)).charpoly =
      X - 3 := by
    rw [charpoly, det_fin_one, sec42AltPentaFour_leading_charmatrix]
    exact sec42AltPentaFour_charmatrix_entry 0 0
  have hp2 : (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 2 ≤ 4)).charpoly =
      X ^ 2 - 8 * X + 14 := by
    let M2 := (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 2 ≤ 4)).charmatrix
    change M2.det = _; rw [det_fin_two]
    have h00 : M2 0 0 = X - 3 := by
      dsimp only [M2]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 0 0
    have h01 : M2 0 1 = -1 := by
      dsimp only [M2]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 0 1
    have h10 : M2 1 0 = -1 := by
      dsimp only [M2]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 1 0
    have h11 : M2 1 1 = X - 5 := by
      dsimp only [M2]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 1 1
    rw [h00, h01, h10, h11]; ring
  have hp3 : (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)).charpoly =
      X ^ 3 - 8 * X ^ 2 + 13 * X + 5 := by
    let M3 := (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)).charmatrix
    change M3.det = _
    rw [det_fin_three_eval M3 (a00 := X - 3) (a01 := -1) (a02 := -1)
      (a10 := -1) (a11 := X - 5) (a12 := 0) (a20 := -1) (a21 := 0) (a22 := X)]
    · ring
    all_goals
      dsimp only [M3]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry _ _
  have hp4 : (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 4 ≤ 4)).charpoly =
      X ^ 4 - 8 * X ^ 3 + 12 * X ^ 2 + 8 * X + 1 := by
    let M := (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 4 ≤ 4)).charmatrix
    have hm0 : M 3 0 = 0 := by
      dsimp only [M]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 3 0
    have hm1 : M 3 1 = -1 := by
      dsimp only [M]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 3 1
    have hm2 : M 3 2 = 0 := by
      dsimp only [M]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 3 2
    have hm3 : M 3 3 = X := by
      dsimp only [M]; rw [sec42AltPentaFour_leading_charmatrix]
      exact sec42AltPentaFour_charmatrix_entry 3 3
    have hd1 : (M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (1 : Fin 4))).det =
        X ^ 2 - 3 * X - 1 := by
      rw [det_fin_three_eval _ (a00 := X - 3) (a01 := -1) (a02 := 0) (a10 := -1) (a11 := 0)
        (a12 := -1) (a20 := -1) (a21 := X) (a22 := 0)]
      · ring
      all_goals
        dsimp only [M]; rw [submatrix_apply, sec42AltPentaFour_leading_charmatrix]
        exact sec42AltPentaFour_charmatrix_entry _ _
    have hd3 : (M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4))).det =
        X ^ 3 - 8 * X ^ 2 + 13 * X + 5 := by
      have heq : M.submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) =
          (sec42AltPentaFour.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)).charmatrix := by
        refine Matrix.ext fun i j ↦ ?_; dsimp only [M]
        rw [submatrix_apply, show (3 : Fin 4) = Fin.last 3 from rfl, Fin.succAbove_last,
          sec42AltPentaFour_leading_charmatrix, sec42AltPentaFour_leading_charmatrix]; rfl
      rw [heq, ← charpoly, hp3]
    change M.det = _; rw [Matrix.det_succ_row M 3, Fin.sum_univ_four]
    change (-1 : ℝ[X]) ^ (3 + 0) * M 3 0 *
          (M.submatrix (Fin.succAbove 3) (Fin.succAbove 0)).det +
        (-1 : ℝ[X]) ^ (3 + 1) * M 3 1 * (M.submatrix (Fin.succAbove 3) (Fin.succAbove 1)).det +
        (-1 : ℝ[X]) ^ (3 + 2) * M 3 2 * (M.submatrix (Fin.succAbove 3) (Fin.succAbove 2)).det +
        (-1 : ℝ[X]) ^ (3 + 3) * M 3 3 * (M.submatrix (Fin.succAbove 3) (Fin.succAbove 3)).det = _
    rw [hm0, hm1, hm2, hm3, hd1, hd3]; ring
  rw [isLeadingRegular_iff_isCoprime_charpoly hH]; intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [show (sec42AltPentaFour.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1 from
      charpoly_isEmpty]; exact isCoprime_one_left
  · rw [hp1, hp2]; exact ⟨X - 5, -1, by ring⟩
  · rw [hp2, hp3]; exact ⟨X ^ 2 - 3 * X - 1, -X + 3, by ring⟩
  · rw [hp3, hp4]; exact ⟨X ^ 3 - 8 * X ^ 2 + 13 * X + 3, -X ^ 2 + 8 * X - 14, by ring⟩

/-- For bandwidth `d = 2` and `N = 4` (`{k | 2 ≤ k ≤ N - d - 1} = ∅`):
1. `B = pentaWitnessFive^{(4)}` and `B' = D * B * D` (`D = diagonal (0..2 ↦ 1, 3 ↦ -1)`) are
   distinct leading-regular `(2, 2)`-banded non-tridiagonal symmetric `4 × 4` matrices sharing
   `A^{(1..3)}`, all leading spectra `σ(A^{(1..4)})`, and `signInd (A 0 2) = 1`, while having
   opposite fourth-column signs `signInd (B 1 3) = 1 ≠ -1 = signInd (B' 1 3)`.
2. There exists a leading-regular `(2, 2)`-banded non-tridiagonal symmetric `4 × 4` matrix `B₂`
   sharing `A^{(1..2)}` with `B`, `signInd (A 0 2) = 1`, and vacuous `{M_k^{(4)}}_{k=2}^{N-d-1}`,
   yet satisfying `B^{(3)} ≠ B₂^{(3)}`. -/
theorem counterexample_sec42_sign_and_input :
    let B := pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)
    let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal fun i ↦ if i.1 = 3 then -1 else 1
    let B' := D * B * D
    {k : ℕ | 2 ≤ k ∧ k ≤ 4 - 2 - 1} = ∅ ∧
    (∃ (hregB : B.IsLeadingRegular) (hregB' : B'.IsLeadingRegular),
      B.IsBanded 2 2 ∧ ¬ B.IsBanded 1 1 ∧ B'.IsBanded 2 2 ∧ ¬ B'.IsBanded 1 1 ∧ B ≠ B' ∧
      B.leadingPrincipalSubmatrix (by decide : 3 ≤ 4) =
        B'.leadingPrincipalSubmatrix (by decide : 3 ≤ 4) ∧
      (∀ (n : ℕ) (hn : n ≤ 4),
        (hregB.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (hregB'.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
      B 0 2 = 1 ∧ B' 0 2 = 1 ∧ signInd (B 0 2) = signInd (B' 0 2) ∧
      signInd (B 1 3) = 1 ∧ signInd (B' 1 3) = -1 ∧ signInd (B 1 3) ≠ signInd (B' 1 3)) ∧
    (∃ B2 : Matrix (Fin 4) (Fin 4) ℝ, B2.IsLeadingRegular ∧
      B2.IsBanded 2 2 ∧ ¬ B2.IsBanded 1 1 ∧
      B.leadingPrincipalSubmatrix (by decide : 2 ≤ 4) =
        B2.leadingPrincipalSubmatrix (by decide : 2 ≤ 4) ∧
      signInd (B 0 2) = signInd (B2 0 2) ∧
      B.leadingPrincipalSubmatrix (by decide : 3 ≤ 4) ≠
        B2.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)) := by
  dsimp only
  have hempty : {k : ℕ | 2 ≤ k ∧ k ≤ 4 - 2 - 1} = ∅ := by ext k; simp; omega
  let B := pentaWitnessFive.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)
  let dVec : Fin 4 → ℝ := fun i ↦ if i.1 = 3 then -1 else 1
  let D : Matrix (Fin 4) (Fin 4) ℝ := diagonal dVec
  let B' := D * B * D
  have hB'_apply : ∀ i j : Fin 4, B' i j = dVec i * B i j * dVec j := fun i j ↦ by
    dsimp only [B', D]; rw [Matrix.mul_assoc, diagonal_mul, mul_diagonal, mul_assoc]
  have hregB : B.IsLeadingRegular :=
    pentaWitnessFive_isLeadingRegular.leadingPrincipalSubmatrix (by decide : 4 ≤ 5)
  have hBb : B.IsBanded 2 2 :=
    isBanded_leadingPrincipalSubmatrix pentaWitnessFive_isBanded.1 (by decide : 4 ≤ 5)
  have hB02 : B 0 2 = 1 := by simp [B, pentaWitnessFive_apply]
  have hB'02 : B' 0 2 = 1 := by rw [hB'_apply, hB02]; simp [dVec]
  have hB_not1 : ¬ B.IsBanded 1 1 := fun h1 ↦ by linarith [h1 0 2 (by decide), hB02]
  have hB'_not1 : ¬ B'.IsBanded 1 1 := fun h1 ↦ by linarith [h1 0 2 (by decide), hB'02]
  have hB'_herm : B'.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, hB'_apply]
    rw [(isHermitian_iff_isSymm.mp hregB.isHermitian).apply i j]; ring
  have hB'b : B'.IsBanded 2 2 := fun i j hgt ↦ by rw [hB'_apply, hBb i j hgt, mul_zero, zero_mul]
  have hB_sub_eq : ∀ {n : ℕ} (hn : n ≤ 3) (hn4 : n ≤ 4),
      B'.leadingPrincipalSubmatrix hn4 = B.leadingPrincipalSubmatrix hn4 := fun hn hn4 ↦ by
    ext i j; simp only [leadingPrincipalSubmatrix_apply, hB'_apply, dVec, Fin.val_castLE]
    simp [show i.1 ≠ 3 by omega, show j.1 ≠ 3 by omega]
  have hdVec_sq : ∀ i : Fin 4, dVec i * dVec i = 1 := fun i ↦ by
    dsimp only [dVec]; split_ifs <;> norm_num
  have hDD : D * D = 1 := by
    ext i j; dsimp only [D]; rw [diagonal_mul_diagonal]
    by_cases hij : i = j <;> simp [hij, hdVec_sq, Matrix.one_apply]
  let bB := hregB.isHermitian.eigenvectorBasisInc
  obtain ⟨bB', hbB'⟩ := mk_orthonormalBasis_of_dotProduct (fun i ↦ D *ᵥ ⇑(bB i)) fun i j ↦ by
    have hdotD : (D *ᵥ ⇑(bB i)) ⬝ᵥ (D *ᵥ ⇑(bB j)) = (⇑(bB i) : Fin 4 → ℝ) ⬝ᵥ ⇑(bB j) := by
      simp only [D, mulVec_diagonal, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        calc (dVec k * ⇑(bB i) k) * (dVec k * ⇑(bB j) k)
            = (dVec k * dVec k) * (⇑(bB i) k * ⇑(bB j) k) := by ring
          _ = ⇑(bB i) k * ⇑(bB j) k := by rw [hdVec_sq k, one_mul]
    rw [hdotD, ← star_trivial ⇑(bB j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
    exact orthonormal_iff_ite.mp bB.orthonormal i j
  have hbB'_eig : ∀ i : Fin 4, B' *ᵥ ⇑(bB' i) =
      (hregB.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm i)) • ⇑(bB' i) := by
    intro i; rw [hbB' i]; change (D * B * D) *ᵥ (D *ᵥ ⇑(bB i)) = _
    rw [mulVec_mulVec, Matrix.mul_assoc (D * B) D D, hDD, Matrix.mul_one, ← mulVec_mulVec,
      hregB.isHermitian.mulVec_eigenvectorBasisInc, mulVec_smul]
  have heig4_eq : hB'_herm.eigenvaluesInc = hregB.isHermitian.eigenvaluesInc := by
    ext k; let k' : Fin 4 := Fin.cast (Fintype.card_fin 4) k
    rw [← (show Fin.cast (Fintype.card_fin 4).symm k' = k by ext; simp [k'])]
    exact isHermitian_eigenvaluesInc_eq_of_orthonormalBasis hB'_herm bB'
      (fun a b hab ↦ (hregB.strictMono_eigenvaluesInc hregB.isHermitian
        (Nat.le_refl 4)).monotone (by simpa using hab)) hbB'_eig k'
  have hspec_all : ∀ (n : ℕ) (hn : n ≤ 4),
      (hregB.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
        (hB'_herm.leadingPrincipalSubmatrix hn).eigenvaluesInc := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self B hn) _
          hregB.isHermitian,
        IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self B' hn) _ hB'_herm,
        heig4_eq]
    · exact IsHermitian.eigenvaluesInc_congr (hB_sub_eq (Nat.lt_succ_iff.mp hlt) hn).symm _ _
  have hregB' : B'.IsLeadingRegular := (isLeadingRegular_iff_disjoint hB'_herm).mpr fun n hn ↦ by
    rw [← hspec_all n (Nat.le_of_succ_le hn), ← hspec_all (n + 1) hn]
    exact hregB.disjoint_eigenvaluesInc hregB.isHermitian hn
  have hB13 : B 1 3 = 1 := by simp [B, pentaWitnessFive_apply]
  have hB'13 : B' 1 3 = -1 := by rw [hB'_apply, hB13]; simp [dVec]
  have hB_ne : B ≠ B' := fun hEq ↦ by
    have h13 := congrFun (congrFun hEq 1) 3; rw [hB13, hB'13] at h13; norm_num at h13
  have hsB13 : signInd (B 1 3) = 1 := by rw [hB13]; exact signInd_pos_of_nonneg (by norm_num)
  have hsB'13 : signInd (B' 1 3) = -1 := by rw [hB'13]; exact signInd_neg_of_neg (by norm_num)
  have hs02_B' : signInd (B 0 2) = signInd (B' 0 2) := by rw [hB02, hB'02]
  have hB2_02 : sec42AltPentaFour 0 2 = 1 := by simp [sec42AltPentaFour]
  have hs02_B2 : signInd (B 0 2) = signInd (sec42AltPentaFour 0 2) := by rw [hB02, hB2_02]
  exact ⟨hempty,
    ⟨hregB, hregB', hBb, hB_not1, hB'b, hB'_not1, hB_ne,
      (hB_sub_eq le_rfl (by decide)).symm, hspec_all, hB02, hB'02, hs02_B',
      hsB13, hsB'13, by linarith⟩,
    ⟨sec42AltPentaFour, sec42AltPentaFour_isLeadingRegular,
      fun i j hgt ↦ by fin_cases i <;> fin_cases j <;> simp_all [sec42AltPentaFour],
      fun h1 ↦ by linarith [h1 0 2 (by decide), hB2_02],
      by ext i j; fin_cases i <;> fin_cases j <;> simp [sec42AltPentaFour, pentaWitnessFive_apply],
      hs02_B2, fun hEq ↦ by
        have h12 := congrFun (congrFun hEq 1) 2
        simp [sec42AltPentaFour, pentaWitnessFive_apply] at h12⟩⟩

end Papers.arxiv_2106_01819
