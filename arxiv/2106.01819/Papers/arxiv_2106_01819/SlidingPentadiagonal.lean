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

public import Papers.arxiv_2106_01819.SlidingMinors

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Pentadiagonal Sliding-Minor Reconstruction and Summary Counts

Formalization of Subsection 4.3 (lines 725–733) and Section 5 (`Summary`, lines 734–736) of
Maciążek–Smilansky (`arXiv:2106.01819v3`) inside `namespace Papers.arxiv_2106_01819` under
standard Lean axioms:

1. **Minimal `d = 2` (`3 × 3` sliding)**: `penta_param_count_eq`, `penta_minimal_sign_count_eq`,
   `pentaStepTwoToThree`, `reconstructPentaMinimal`, `eq_reconstructPentaMinimal`,
   `penta_minimal_unique`, and `penta_minimal_signs_needed_all_three_by_three_counterexample`.
2. **Optimal `d = 2` (`4 × 4` sliding) and genericity**: `penta_optimal_spectral_count_eq`,
   `penta_optimal_sign_count_eq`, `pentaStepSolutions`,
   `penta_sliding_step_card_two_of_not_alpha`, `pentaStepSolutions_eq_antipodal_of_not_alpha`,
   and `penta_sliding_optimal_generic_unique`.
3. **Concrete `d = 2` witnesses**: `tridiag_five_sliding_witness`, `pentaSlidingWitnessFive`,
   and `pentaSlidingWitnessFive_optimal_witness`.
4. **Section 5 summary & refutation**: `summary_spectral_param_counts` and
   `summary_penta_n_minus_one_signs_counterexample`.

## Source correspondence & formalization notes

* `Inversion.tex` (`arXiv:2106.01819v3`), Subsection 4.3
  (lines 725–733) and Section 5 (lines 734–736).
* Subsection 4.3 (line 729): `{M_k^{(3)}}_{k=2}^{N-2}` omits `M_1^{(3)} = A^{(3)}`
  (`penta_minimal_signs_needed_all_three_by_three_counterexample`).
* Section 5 (line 735): for `3 ≤ N`, generic all-main-minors pentadiagonal reconstruction needs
  `N = 1 + 2 + (N - 3)` signs rather than `N - 1`, and minimal `3 × 3` sliding needs `2 * N - 3`
  signs rather than `2 * N - 1` (`summary_penta_n_minus_one_signs_counterexample`).
-/

public section

open scoped BigOperators
open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Minimal `d = 2` (`3 × 3` Sliding) Pentadiagonal Specialization -/

section MinimalPentadiagonal

/-- Spectral parameter count for `(2, 2)`-banded pentadiagonal `N × N` matrices (`3 ≤ N`). -/
theorem penta_param_count_eq {N : ℕ} (hN : 3 ≤ N) :
    bandedParamCount N 2 = 3 * N - 3 ∧
      bandedParamCount N 2 = 6 + 3 * (N - 3) ∧
      bandedParamCount N 2 = 1 + 2 + 3 * (N - 2) := by
  have h1 := bandedParamCount_eq_add (N := N) (d := 2) (by omega)
  norm_num at h1; rw [h1]; omega

/-- Minimal `3 × 3` sliding pentadiagonal sign count (`3 ≤ N`). -/
theorem penta_minimal_sign_count_eq {N : ℕ} (hN : 3 ≤ N) :
    Fintype.card (SlidingMinimalSignIdx N 2) = 2 * N - 3 ∧
      Fintype.card (SlidingMinimalSignIdx N 2) = 1 + 2 * (N - 2) := by
  rw [card_slidingMinimalSignIdx]; norm_num; omega

/-- Explicit `2 × 2 → 3 × 3` bordered reconstruction step using Eqs (361, 395, 413) and repaired
Eq (425). -/
@[expose] noncomputable def pentaStepTwoToThree (B : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) (mu : Fin 3 → ℝ) (s12 : ℝ × ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := signInd (B 0 1)
  let v1 := eigvecTwo₁ (B 0 0) (lam 0) (lam 1) s
  let v2 := eigvecTwo₂ (B 0 0) (lam 0) (lam 1) s
  let xi (r : Fin 2) : ℝ := Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
  let col : Fin 2 → ℝ := fun i ↦ s12.1 * xi 0 * v1 i + s12.2 * xi 1 * v2 i
  symBorderMatrix B col (borderedDiag lam mu)

theorem pentaStepTwoToThree_def (B : Matrix (Fin 2) (Fin 2) ℝ)
    (lam : Fin 2 → ℝ) (mu : Fin 3 → ℝ) (s12 : ℝ × ℝ) :
    pentaStepTwoToThree B lam mu s12 =
      let s := signInd (B 0 1)
      let v1 := eigvecTwo₁ (B 0 0) (lam 0) (lam 1) s
      let v2 := eigvecTwo₂ (B 0 0) (lam 0) (lam 1) s
      let xi (r : Fin 2) : ℝ := Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)))
      let col : Fin 2 → ℝ := fun i ↦ s12.1 * xi 0 * v1 i + s12.2 * xi 1 * v2 i
      symBorderMatrix B col (borderedDiag lam mu) := rfl

/-- The repaired Eq (425) sign pair for the `k`-th `3 × 3` sliding minor `M_{k+1}^{(3)}`. -/
@[expose] noncomputable def pentaTwoToThreeSigns {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : IsSlidingMinorRegular A 3) (k : ℕ) (hk : k + 3 ≤ N) : ℝ × ℝ :=
  let Mk := slidingPrincipalSubmatrix A k 3 hk
  let hMk2 := (hreg.2 k hk).isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let lam1 := hMk2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
  let lam2 := hMk2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
  let sk := signInd (Mk 0 1)
  let αk := -sk * Real.sqrt ((lam2 - Mk 0 0) / (Mk 0 0 - lam1))
  (signInd (-sk * Mk 0 2 * |αk| + Mk 1 2), signInd (-sk * Mk 1 2 * |αk| - Mk 0 2))

theorem pentaTwoToThreeSigns_def {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : IsSlidingMinorRegular A 3) (k : ℕ) (hk : k + 3 ≤ N) :
    pentaTwoToThreeSigns hreg k hk =
      let Mk := slidingPrincipalSubmatrix A k 3 hk
      let hMk2 := (hreg.2 k hk).isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
      let lam1 := hMk2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 0)
      let lam2 := hMk2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm 1)
      let sk := signInd (Mk 0 1)
      let αk := -sk * Real.sqrt ((lam2 - Mk 0 0) / (Mk 0 0 - lam1))
      (signInd (-sk * Mk 0 2 * |αk| + Mk 1 2), signInd (-sk * Mk 1 2 * |αk| - Mk 0 2)) := rfl

/-- Any regular `3 × 3` real symmetric matrix `M` equals `pentaStepTwoToThree` evaluated on its
top-left `2 × 2` block, `2 × 2` and `3 × 3` spectra, and repaired Eq (425) sign pair. -/
theorem eq_pentaStepTwoToThree {M : Matrix (Fin 3) (Fin 3) ℝ} (hreg : M.IsLeadingRegular) :
    let hM2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let hM3 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 3)
    let B := M.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
    let lam : Fin 2 → ℝ := fun r ↦ hM2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
    let mu : Fin 3 → ℝ := fun j ↦ hM3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
    let s := signInd (M 0 1)
    let α := -s * Real.sqrt ((lam 1 - M 0 0) / (M 0 0 - lam 0))
    let s12 : ℝ × ℝ := (signInd (-s * M 0 2 * |α| + M 1 2), signInd (-s * M 1 2 * |α| - M 0 2))
    M = pentaStepTwoToThree B lam mu s12 := by
  dsimp only
  let hM2 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)
  let hM3 := hreg.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 3)
  let lam : Fin 2 → ℝ := fun r ↦ hM2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
  let mu : Fin 3 → ℝ := fun j ↦ hM3.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm j)
  let s := signInd (M 0 1)
  let v1 := eigvecTwo₁ (M 0 0) (lam 0) (lam 1) s
  let v2 := eigvecTwo₂ (M 0 0) (lam 0) (lam 1) s
  let a := leadingBorderVec M (by decide : 2 + 1 ≤ 3)
  let b := leadingEigenbasisPosLast hreg 2 (by decide : 2 ≤ 3)
  have hborder := isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix
    hreg.isHermitian (by decide : 2 + 1 ≤ 3)
  rw [leadingPrincipalSubmatrix_self] at hborder
  have hdiag : M ⟨2, by decide⟩ ⟨2, by decide⟩ = borderedDiag lam mu := by
    rw [borderedDiag_def, isHermitian_diag_eq_sum_eigenvaluesInc hreg.isHermitian
      (by decide : 2 + 1 ≤ 3), Fin.sum_univ_three, Fin.sum_univ_two]
  have hsgn_rep := signsTwoToThree_repaired hreg
  have hb_rep := leadingEigenbasisPosLast_fin_two hreg (by decide : 2 ≤ 3)
  have hb0 : ⇑(b 0) = v1 := hb_rep.1; have hb1 : ⇑(b 1) = (-s) • v2 := hb_rep.2
  have hxi : ∀ r : Fin 2, |a ⬝ᵥ ⇑(b r)| =
      Real.sqrt (-(nodalProd mu (lam r) / nodalEraseProd lam r (lam r))) := fun r ↦
    (isLeadingRegular_abs_border_dotProduct_pos hreg (by decide : 2 + 1 ≤ 3) r).1
  have habs_s : |-s| = 1 := by
    rw [abs_neg]; rcases signInd_eq_one_or_neg_one (M 0 1) with hs | hs <;> simp [s, hs]
  rw [pentaStepTwoToThree_def]; dsimp only
  have hB00 : (M.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)) 0 0 = M 0 0 := rfl
  have hB01 : (M.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)) 0 1 = M 0 1 := rfl
  rw [hB00, hB01]; nth_rw 1 [hborder]
  refine symBorderMatrix_inj.mpr ⟨rfl, ?_, hdiag⟩
  ext i; change M i.castSucc 2 = _
  rw [matThreeCol_eq_sum_eigvecTwo hreg i, hsgn_rep.1, hsgn_rep.2,
    show |leadingBorderVec M (by decide : 2 + 1 ≤ 3) ⬝ᵥ v1| = |a ⬝ᵥ ⇑(b 0)| by rw [hb0],
    show |leadingBorderVec M (by decide : 2 + 1 ≤ 3) ⬝ᵥ v2| = |a ⬝ᵥ ⇑(b 1)| by
      rw [hb1, dotProduct_smul, smul_eq_mul, abs_mul, habs_s, one_mul], hxi 0, hxi 1]

private noncomputable def reconstructPentaMinimalAux {N : ℕ} (hN : 3 ≤ N)
    (σ1 : ℝ) (σ2 : Fin 2 → ℝ) (σ3 : ∀ (k : ℕ), k + 3 ≤ N → Fin 3 → ℝ)
    (s01 : ℝ) (s2to3 : ∀ (k : ℕ), k + 3 ≤ N → ℝ × ℝ) :
    (k : ℕ) → k + 3 ≤ N → { M : Matrix (Fin 3) (Fin 3) ℝ // M.IsHermitian }
  | 0, hk =>
    let B := matTwoFromSpectra σ1 (σ2 0) (σ2 1) s01
    have hB : B.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [B, matTwoFromSpectra_apply]
    ⟨pentaStepTwoToThree B σ2 (σ3 0 hk) (s2to3 0 hk),
      (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hB⟩
  | k + 1, hk =>
    let prev := reconstructPentaMinimalAux hN σ1 σ2 σ3 s01 s2to3 k (by omega)
    let B : Matrix (Fin 2) (Fin 2) ℝ := prev.1.submatrix Fin.succ Fin.succ
    have hB : B.IsHermitian :=
      isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp prev.2).submatrix Fin.succ)
    let lam : Fin 2 → ℝ := fun r ↦ hB.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
    ⟨pentaStepTwoToThree B lam (σ3 (k + 1) hk) (s2to3 (k + 1) hk),
      (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hB⟩

/-- Constructive minimal pentadiagonal (`d = 2`, `3 × 3` sliding) reconstruction (`3 ≤ N`). -/
noncomputable def reconstructPentaMinimal {N : ℕ} (hN : 3 ≤ N)
    (σ1 : ℝ) (σ2 : Fin 2 → ℝ) (σ3 : ∀ (k : ℕ), k + 3 ≤ N → Fin 3 → ℝ)
    (s01 : ℝ) (s2to3 : ∀ (k : ℕ), k + 3 ≤ N → ℝ × ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  assembleBandedFromSliding hN fun k hk ↦
    (reconstructPentaMinimalAux hN σ1 σ2 σ3 s01 s2to3 k hk).1

theorem reconstructPentaMinimal_isBanded {N : ℕ} (hN : 3 ≤ N)
    (σ1 : ℝ) (σ2 : Fin 2 → ℝ) (σ3 : ∀ (k : ℕ), k + 3 ≤ N → Fin 3 → ℝ)
    (s01 : ℝ) (s2to3 : ∀ (k : ℕ), k + 3 ≤ N → ℝ × ℝ) :
    (reconstructPentaMinimal hN σ1 σ2 σ3 s01 s2to3).IsBanded 2 2 :=
  assembleBandedFromSliding_isBanded hN _

/-- Exact recovery for minimal pentadiagonal reconstruction (`3 ≤ N`). -/
theorem eq_reconstructPentaMinimal {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hN : 3 ≤ N)
    (hAb : A.IsBanded 2 2) (hreg : IsSlidingMinorRegular A 3) :
    let hA2 := hreg.1.leadingPrincipalSubmatrix (by omega : 2 ≤ N)
    let σ1 := A ⟨0, by omega⟩ ⟨0, by omega⟩
    let σ2 : Fin 2 → ℝ := fun r ↦ hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
    let σ3 : ∀ (k : ℕ), k + 3 ≤ N → Fin 3 → ℝ := fun _ hk j ↦
      (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 3).symm j)
    let s01 := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
    A = reconstructPentaMinimal hN σ1 σ2 σ3 s01 (pentaTwoToThreeSigns hreg) := by
  dsimp only; let hA2 := hreg.1.leadingPrincipalSubmatrix (by omega : 2 ≤ N)
  let σ1 := A ⟨0, by omega⟩ ⟨0, by omega⟩; let s01 := signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩)
  let σ2 : Fin 2 → ℝ := fun r ↦ hA2.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)
  let σ3 : ∀ (k : ℕ), k + 3 ≤ N → Fin 3 → ℝ := fun _ hk j ↦
    (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
      (Fin.cast (Fintype.card_fin 3).symm j)
  refine eq_assembleBandedFromSliding_of_sliding_eq hN hAb fun k ↦ ?_
  induction k with
  | zero =>
    intro hk0; let M0 := slidingPrincipalSubmatrix A 0 3 hk0
    have hreg0 : M0.IsLeadingRegular := hreg.2 0 hk0
    have hM0_step := eq_pentaStepTwoToThree hreg0; dsimp only at hM0_step
    have hM0_lead : M0.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) =
        A.leadingPrincipalSubmatrix (by omega : 2 ≤ N) := by
      ext i j; simp only [M0, leadingPrincipalSubmatrix_apply, slidingPrincipalSubmatrix_apply]
      exact congrArg₂ A (Fin.ext (Nat.zero_add i.1)) (Fin.ext (Nat.zero_add j.1))
    have hA3_reg : (A.leadingPrincipalSubmatrix hN).IsLeadingRegular :=
      (slidingPrincipalSubmatrix_zero_eq_leading A hN) ▸ hreg0
    have hlam : σ2 = fun r ↦
        (hreg0.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin 2).symm r) :=
      funext fun _ ↦ congrFun (IsHermitian.eigenvaluesInc_congr hM0_lead.symm hA2 _) _
    have hmu : σ3 0 hk0 = fun j ↦
        (hreg0.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 3)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin 3).symm j) := funext fun _ ↦ congrFun
      (IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self M0 le_rfl).symm _ _) _
    have hB_eq : matTwoFromSpectra σ1 (σ2 0) (σ2 1) s01 =
        M0.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) := by
      have hB2 := isLeadingRegular_leadingPrincipalSubmatrix_two_eq hA3_reg (by decide : 2 ≤ 3)
      dsimp only at hB2
      have hc : ∀ r : Fin 2, (hA3_reg.isHermitian.leadingPrincipalSubmatrix
          (by decide : 2 ≤ 3)).eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r) = σ2 r :=
        fun r ↦ congrFun (IsHermitian.eigenvaluesInc_congr rfl _ hA2) _
      rw [hM0_lead, ← show (A.leadingPrincipalSubmatrix hN).leadingPrincipalSubmatrix
        (by decide : 2 ≤ 3) = A.leadingPrincipalSubmatrix (by omega : 2 ≤ N) from rfl, hB2,
        hc 0, hc 1]; rfl
    change pentaStepTwoToThree (matTwoFromSpectra σ1 (σ2 0) (σ2 1) s01) σ2 (σ3 0 hk0)
        (pentaTwoToThreeSigns hreg 0 hk0) = M0
    rw [hB_eq, hlam, hmu]; exact hM0_step.symm
  | succ k ih =>
    intro hk; have hk_prev : k + 3 ≤ N := by omega
    let Mk1 := slidingPrincipalSubmatrix A (k + 1) 3 hk
    have hreg1 : Mk1.IsLeadingRegular := hreg.2 (k + 1) hk
    have hM1_step := eq_pentaStepTwoToThree hreg1; dsimp only at hM1_step
    let prev := reconstructPentaMinimalAux hN σ1 σ2 σ3 s01 (pentaTwoToThreeSigns hreg) k hk_prev
    have hB_eq : prev.1.submatrix Fin.succ Fin.succ =
        Mk1.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) := by
      rw [ih hk_prev, slidingPrincipalSubmatrix_trailing_eq]; rfl
    have hB_herm : (prev.1.submatrix Fin.succ Fin.succ).IsHermitian :=
      isHermitian_iff_isSymm.mpr ((isHermitian_iff_isSymm.mp prev.2).submatrix Fin.succ)
    have hlam : (fun r : Fin 2 ↦ hB_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r)) =
        fun r ↦ (hreg1.isHermitian.leadingPrincipalSubmatrix (by decide : 2 ≤ 3)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin 2).symm r) :=
      funext fun _ ↦ congrFun (IsHermitian.eigenvaluesInc_congr hB_eq hB_herm _) _
    have hmu : σ3 (k + 1) hk = fun j ↦
        (hreg1.isHermitian.leadingPrincipalSubmatrix (by decide : 3 ≤ 3)).eigenvaluesInc
          (Fin.cast (Fintype.card_fin 3).symm j) := funext fun _ ↦
      (congrFun (IsHermitian.eigenvaluesInc_congr
        (leadingPrincipalSubmatrix_self Mk1 le_rfl) _ _) _).symm
    change pentaStepTwoToThree (prev.1.submatrix Fin.succ Fin.succ)
        (fun r ↦ hB_herm.eigenvaluesInc (Fin.cast (Fintype.card_fin 2).symm r))
        (σ3 (k + 1) hk) (pentaTwoToThreeSigns hreg (k + 1) hk) = Mk1
    rw [hlam, hmu, hB_eq]; exact hM1_step.symm

/-- Uniqueness for minimal `3 × 3` sliding pentadiagonal reconstruction (`3 ≤ N`). -/
theorem penta_minimal_unique {N : ℕ} {A B : Matrix (Fin N) (Fin N) ℝ} (hN : 3 ≤ N)
    (hAb : A.IsBanded 2 2) (hBb : B.IsBanded 2 2)
    (hregA : IsSlidingMinorRegular A 3) (hregB : IsSlidingMinorRegular B 3)
    (h00 : A ⟨0, by omega⟩ ⟨0, by omega⟩ = B ⟨0, by omega⟩ ⟨0, by omega⟩)
    (hspec2 : (hregA.1.leadingPrincipalSubmatrix (by omega : 2 ≤ N)).eigenvaluesInc =
      (hregB.1.leadingPrincipalSubmatrix (by omega : 2 ≤ N)).eigenvaluesInc)
    (hspec3 : ∀ (k : ℕ) (hk : k + 3 ≤ N),
      (isHermitian_slidingPrincipalSubmatrix hregA.1 hk).eigenvaluesInc =
        (isHermitian_slidingPrincipalSubmatrix hregB.1 hk).eigenvaluesInc)
    (hs01 : signInd (A ⟨0, by omega⟩ ⟨1, by omega⟩) =
      signInd (B ⟨0, by omega⟩ ⟨1, by omega⟩))
    (hs2to3 : ∀ (k : ℕ) (hk : k + 3 ≤ N),
      pentaTwoToThreeSigns hregA k hk = pentaTwoToThreeSigns hregB k hk) :
    A = B := by
  have hA := eq_reconstructPentaMinimal hN hAb hregA
  have hB := eq_reconstructPentaMinimal hN hBb hregB; dsimp only at hA hB
  have h2 := congrArg (fun f (r : Fin 2) ↦ f (Fin.cast (Fintype.card_fin 2).symm r)) hspec2
  have h3 := funext fun k ↦ funext fun hk ↦
    congrArg (fun f (j : Fin 3) ↦ f (Fin.cast (Fintype.card_fin 3).symm j)) (hspec3 k hk)
  have hs := funext fun k ↦ funext fun hk ↦ hs2to3 k hk
  rw [hA, hB, h00, hs01, h2, h3, hs]

private lemma mk_orthonormalBasis_of_dotProduct_sp {m : ℕ} (v : Fin m → Fin m → ℝ)
    (hdot : ∀ i j : Fin m, v i ⬝ᵥ v j = if i = j then 1 else 0) :
    ∃ b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)), ∀ i : Fin m, ⇑(b i) = v i := by
  let vecs : Fin m → EuclideanSpace ℝ (Fin m) := fun i ↦ WithLp.toLp 2 (v i)
  have horth : Orthonormal ℝ vecs := orthonormal_iff_ite.mpr fun i j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]; exact hdot i j
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vecs) := (Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card horth.linearIndependent, Fintype.card_fin,
      finrank_euclideanSpace_fin])).ge
  exact ⟨OrthonormalBasis.mk horth hspan,
    fun i ↦ congrArg WithLp.ofLp (congrFun (OrthonormalBasis.coe_mk horth hspan) i)⟩

private lemma eigenvaluesInc_eq_of_orthonormalBasis_sp {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.IsHermitian)
    (b : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)))
    {lam : Fin m → ℝ} (hlam : Monotone lam)
    (hb : ∀ i : Fin m, M *ᵥ ⇑(b i) = lam i • ⇑(b i)) (k : Fin m) :
    hM.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm k) = lam k := by
  let e : Fin m ≃ Fin (Fintype.card (Fin m)) :=
    Fin.revPerm.trans (finCongr (Fintype.card_fin m).symm)
  let bRev := b.reindex e
  let μ : Fin (Fintype.card (Fin m)) → ℝ := fun j ↦ lam (Fin.cast (Fintype.card_fin m) j).rev
  have hμ : Antitone μ := fun _ _ hij ↦ hlam (Fin.rev_le_rev.mpr (by simpa using hij))
  have hbRev (j) : M.toEuclideanLin (bRev j) = μ j • bRev j := WithLp.ofLp_injective 2 <| by
    have he_symm : e.symm j = (Fin.cast (Fintype.card_fin m) j).rev := rfl
    simp only [bRev, OrthonormalBasis.reindex_apply, he_symm, toLpLin_apply, WithLp.ofLp_smul]
    exact hb _
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace bRev hμ hbRev
  rw [IsHermitian.eigenvaluesInc_def]
  exact (congrFun heq (Fin.cast (Fintype.card_fin m).symm k).rev).trans <|
    congrArg lam (by ext; simp [Fin.val_rev]; omega)

private lemma symm_involutive_conj_leadingRegular {m : ℕ} {A Q : Matrix (Fin m) (Fin m) ℝ}
    (hregA : A.IsLeadingRegular) (hQt : Qᵀ = Q) (hQQ : Q * Q = 1)
    (hsub_eq : ∀ {n : ℕ} (hn : n < m),
      (Q * A * Q).leadingPrincipalSubmatrix hn.le = A.leadingPrincipalSubmatrix hn.le) :
    ∃ hregB : (Q * A * Q).IsLeadingRegular,
      ∀ (n : ℕ) (hn : n ≤ m),
        (hregA.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (hregB.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc := by
  let B := Q * A * Q
  have hB_herm : B.IsHermitian := isHermitian_iff_isSymm.mpr <| by
    change (Q * A * Q)ᵀ = Q * A * Q
    rw [transpose_mul, transpose_mul, hQt, (isHermitian_iff_isSymm.mp hregA.isHermitian).eq,
      Matrix.mul_assoc]
  let bA := hregA.isHermitian.eigenvectorBasisInc
  obtain ⟨bB, hbB⟩ := mk_orthonormalBasis_of_dotProduct_sp (fun i ↦ Q *ᵥ ⇑(bA i)) fun i j ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQt, mulVec_mulVec, hQQ, one_mulVec,
      ← star_trivial ⇑(bA j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
    exact orthonormal_iff_ite.mp bA.orthonormal i j
  have heig_m : hB_herm.eigenvaluesInc = hregA.isHermitian.eigenvaluesInc := by
    ext k; let k' : Fin m := Fin.cast (Fintype.card_fin m) k
    rw [← (show Fin.cast (Fintype.card_fin m).symm k' = k by ext; simp [k'])]
    refine eigenvaluesInc_eq_of_orthonormalBasis_sp hB_herm bB
      (fun a b hab ↦ (hregA.strictMono_eigenvaluesInc hregA.isHermitian le_rfl).monotone
        (by simpa using hab)) (fun i ↦ ?_) k'
    rw [hbB i]; change (Q * A * Q) *ᵥ (Q *ᵥ ⇑(bA i)) = _
    rw [mulVec_mulVec, Matrix.mul_assoc (Q * A) Q Q, hQQ, Matrix.mul_one, ← mulVec_mulVec,
      hregA.isHermitian.mulVec_eigenvectorBasisInc, mulVec_smul]; rfl
  have hspec_all : ∀ (n : ℕ) (hn : n ≤ m),
      (hregA.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
        (hB_herm.leadingPrincipalSubmatrix hn).eigenvaluesInc := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hlt
    · rw [IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self A hn) _
          hregA.isHermitian,
        IsHermitian.eigenvaluesInc_congr (leadingPrincipalSubmatrix_self B hn) _ hB_herm, heig_m]
    · exact IsHermitian.eigenvaluesInc_congr (hsub_eq hlt).symm _ _
  exact ⟨(isLeadingRegular_iff_disjoint hB_herm).mpr fun n hn ↦ by
    rw [← hspec_all n (Nat.le_of_succ_le hn), ← hspec_all (n + 1) hn]
    exact hregA.disjoint_eigenvaluesInc hregA.isHermitian hn, hspec_all⟩

private lemma diagLastNeg_conj_leadingRegular {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hreg : A.IsLeadingRegular) :
    let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
    ∃ hreg' : (D * A * D).IsLeadingRegular,
      ∀ (n : ℕ) (hn : n ≤ 3),
        (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (hreg'.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc := by
  dsimp only; let dVec : Fin 3 → ℝ := ![1, 1, -1]
  have hDD : diagonal dVec * diagonal dVec = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [dVec]
  have hd_val : ∀ x : Fin 3, x.1 ≠ 2 → (![1, 1, -1] : Fin 3 → ℝ) x = 1 := fun x hx ↦ by
    fin_cases x <;> simp_all
  refine symm_involutive_conj_leadingRegular hreg (by simp) hDD fun hn ↦ ?_
  ext i j; simp only [leadingPrincipalSubmatrix_apply]
  rw [mul_diagonal, diagonal_mul, hd_val _ (by simp; omega), hd_val _ (by simp; omega),
    one_mul, mul_one]

/-- For `N = 3`, `{k | 2 ≤ k ∧ k ≤ 3 - 2}` in Subsection 4.3 (`Inversion.tex` line 729) is
empty (omitting `M₁^{(3)} = A^{(3)}`), yet `A = symTridiag 3 0 (fun _ ↦ 1)` and its column-3
reflection `A'` are distinct `(2, 2)`-banded leading-regular `3 × 3` matrices sharing
`A^{(2)}`, `signInd (A 0 1)`, and all spectra `σ(A^{(1..3)})`. -/
theorem penta_minimal_signs_needed_all_three_by_three_counterexample :
    let A := symTridiag 3 0 (fun _ ↦ 1)
    let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
    let A' := D * A * D
    {k : ℕ | 2 ≤ k ∧ k ≤ 3 - 2} = ∅ ∧
      ∃ (hregA : A.IsLeadingRegular) (hregA' : A'.IsLeadingRegular),
        A.IsBanded 2 2 ∧ A'.IsBanded 2 2 ∧ A ≠ A' ∧
        A.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) =
          A'.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) ∧
        (∀ (n : ℕ) (hn : n ≤ 3),
          (hregA.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
            (hregA'.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
        signInd (A 0 1) = signInd (A' 0 1) ∧ A 1 2 = 1 ∧ A' 1 2 = -1 := by
  dsimp only; let A := symTridiag 3 0 (fun _ ↦ 1)
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]; let A' := D * A * D
  have hregA := isLeadingRegular_symTridiag_zero_one 3
  obtain ⟨hregA', hspec⟩ := diagLastNeg_conj_leadingRegular hregA
  have hAb : (symTridiag 3 0 (fun _ ↦ 1)).IsBanded 2 2 :=
    symTridiag_isBanded (by decide) 0 (fun _ ↦ 1)
  have hA12 : symTridiag 3 0 (fun _ ↦ 1) 1 2 = 1 := by simp [symTridiag_def]
  have hsub2 : A.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) =
      A'.leadingPrincipalSubmatrix (by decide : 2 ≤ 3) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [leadingPrincipalSubmatrix_apply, A', D, mul_diagonal, diagonal_mul]
  exact ⟨by ext k; simp; omega, hregA, hregA', hAb,
    fun i j hgt ↦ by rw [mul_diagonal, diagonal_mul, hAb i j hgt]; simp,
    fun heq ↦ by
      have h12 := congrFun (congrFun heq 1) 2
      rw [mul_diagonal, diagonal_mul, hA12] at h12; simp at h12; norm_num at h12,
    hsub2, hspec, congrArg signInd (congrFun (congrFun hsub2 0) 1), hA12,
    by rw [mul_diagonal, diagonal_mul, hA12]; norm_num⟩

end MinimalPentadiagonal

/-! ### 2. Optimal `d = 2` (`4 × 4` Sliding) and Open/Dense/Full-Haar Genericity -/

section OptimalPentadiagonalGenericity

/-- Spectral parameter count for `4 × 4` optimal sliding pentadiagonal matrices (`4 ≤ N`). -/
theorem penta_optimal_spectral_count_eq {N : ℕ} (hN : 4 ≤ N) :
    6 + 4 * (N - 3) = bandedParamCount N 2 + (N - 3) ∧
      bandedParamCount N 2 + (N - 3) = 4 * N - 6 := by
  have h1 := optimal_spectral_param_count_eq (N := N) (d := 2) (by omega)
  have h2 := bandedParamCount_eq_add (N := N) (d := 2) (by omega)
  norm_num at h1 h2; refine ⟨h1, ?_⟩; omega

/-- Sign count for optimal `4 × 4` sliding pentadiagonal reconstruction (`4 ≤ N`). -/
theorem penta_optimal_sign_count_eq {N : ℕ} (hN : 4 ≤ N) :
    3 + (N - 3) = N ∧ 1 + 2 + (N - 3) = N := by omega

/-- Candidate solution set `stepAlgSolutions 2` at step `k` (`k + 4 ≤ N`) of the `4 × 4`
optimal sliding-minor algorithm, in the positive-last eigenbasis of `M_k^{(3)}`. -/
@[expose] noncomputable def pentaStepSolutions {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : IsSlidingMinorRegular A 4) (hk : k + 4 ≤ N) : Finset (Fin 3 → ℝ) :=
  let hMk := hreg.2 k hk
  let b_k := leadingEigenbasisPosLast hMk 3 (Nat.le_succ 3)
  let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 3)
  let lam_k : Fin 3 → ℝ := fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm r)
  let mu_k : Fin 4 → ℝ :=
    fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm j)
  let xi_k : Fin 3 → ℝ :=
    fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
  stepAlgSolutions 2 b_k xi_k (∑ r : Fin 3, xi_k r ^ 2) 0

theorem pentaStepSolutions_def {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : IsSlidingMinorRegular A 4) (hk : k + 4 ≤ N) :
    pentaStepSolutions hreg hk =
      let hMk := hreg.2 k hk
      let b_k := leadingEigenbasisPosLast hMk 3 (Nat.le_succ 3)
      let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 3)
      let lam_k : Fin 3 → ℝ := fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm r)
      let mu_k : Fin 4 → ℝ :=
        fun j ↦ hMk.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin 4).symm j)
      let xi_k : Fin 3 → ℝ :=
        fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
      stepAlgSolutions 2 b_k xi_k (∑ r : Fin 3, xi_k r ^ 2) 0 := rfl

/-- Core step bridge for `4 × 4` optimal pentadiagonal sliding (`k + 4 ≤ N`): failure of
`IsPentaAlphaMatrix` on `M_k^{(3)} = slidingPrincipalSubmatrix A k 3` yields antipodal uniqueness
`{slidingBorderVec A k 3 hk, -v_k}` of exact cardinality `2` in `stepAlgSolutions 2`. -/
theorem penta_sliding_step_card_two_of_not_alpha {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hAb : A.IsBanded 2 2) (hreg : IsSlidingMinorRegular A 4) (hk : k + 4 ≤ N)
    (hnot3 : ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix A k 3 (by omega)) (by decide)) :
    let hMk := hreg.2 k hk
    let b_k := leadingEigenbasisPosLast hMk 3 (Nat.le_succ 3)
    let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 3)
    let lam_k : Fin 3 → ℝ := fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm r)
    let mu_k : Fin 4 → ℝ :=
      fun j ↦ (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 4).symm j)
    let xi_k : Fin 3 → ℝ :=
      fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
    let Rsq_k := ∑ r : Fin 3, xi_k r ^ 2
    let v_k := slidingBorderVec A k 3 hk
    (stepAlgSolutions 2 b_k xi_k Rsq_k 0 : Set (Fin 3 → ℝ)) = {v_k, -v_k} ∧
      (stepAlgSolutions 2 b_k xi_k Rsq_k 0).card = 2 := by
  dsimp only; let hMk := hreg.2 k hk; let b_k := leadingEigenbasisPosLast hMk 3 (Nat.le_succ 3)
  let hBk := hMk.isHermitian.leadingPrincipalSubmatrix (Nat.le_succ 3)
  let lam_k : Fin 3 → ℝ := fun r ↦ hBk.eigenvaluesInc (Fin.cast (Fintype.card_fin 3).symm r)
  let mu_k : Fin 4 → ℝ := fun j ↦ (isHermitian_slidingPrincipalSubmatrix hreg.1 hk).eigenvaluesInc
    (Fin.cast (Fintype.card_fin 4).symm j)
  let xi_k : Fin 3 → ℝ :=
    fun r ↦ Real.sqrt (-(nodalProd mu_k (lam_k r) / nodalEraseProd lam_k r (lam_k r)))
  have h23 := (thm_penta_main hMk (isBanded_slidingPrincipalSubmatrix hAb hk)
    (by decide : 2 ≤ 3) (le_rfl : 3 + 1 ≤ 4)).2.2.2.2.1.mp fun hα ↦
      hnot3 ((isLeadingRegular_isPentaAlphaMatrix_iff hMk (by decide : 2 ≤ 3)
        (by decide : 3 ≤ 4)).mpr hα)
  dsimp only at h23
  have hmu_congr : (fun j : Fin 4 ↦
      (hMk.isHermitian.leadingPrincipalSubmatrix (le_rfl : 4 ≤ 4)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 4).symm j)) = mu_k := funext fun _ ↦
    congrFun (IsHermitian.eigenvaluesInc_congr
      (leadingPrincipalSubmatrix_self (slidingPrincipalSubmatrix A k 4 hk) le_rfl) _ _) _
  have hxi_eq : (fun r : Fin 3 ↦
      |leadingBorderVec (slidingPrincipalSubmatrix A k 4 hk) (le_rfl : 3 + 1 ≤ 4) ⬝ᵥ ⇑(b_k r)|) =
      xi_k := funext fun r ↦ by
    have hdot := (isLeadingRegular_abs_border_dotProduct_pos hMk (le_rfl : 3 + 1 ≤ 4) r).1
    dsimp only at hdot; rw [hdot, hmu_congr]
  have hRsq_eq : leadingBorderNormSq (slidingPrincipalSubmatrix A k 4 hk) (le_rfl : 3 + 1 ≤ 4) =
      ∑ r : Fin 3, xi_k r ^ 2 := by
    rw [isHermitian_leadingBorderNormSq_eq_dotProduct hMk.isHermitian le_rfl,
      dotProduct_self_eq_sum_orthonormalBasis b_k]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [← sq_abs, congrFun hxi_eq r]
  rw [hRsq_eq, hxi_eq] at h23; exact h23

/-- Repackaging `penta_sliding_step_card_two_of_not_alpha` in terms of `pentaStepSolutions`. -/
theorem pentaStepSolutions_eq_antipodal_of_not_alpha {N k : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hAb : A.IsBanded 2 2) (hreg : IsSlidingMinorRegular A 4) (hk : k + 4 ≤ N)
    (hnot3 : ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix A k 3 (by omega)) (by decide)) :
    (pentaStepSolutions hreg hk : Set (Fin 3 → ℝ)) =
        {slidingBorderVec A k 3 hk, -slidingBorderVec A k 3 hk} ∧
      (pentaStepSolutions hreg hk).card = 2 := by
  rw [pentaStepSolutions_def]; exact penta_sliding_step_card_two_of_not_alpha hAb hreg hk hnot3

private noncomputable def bandedEmbCLM (N d : ℕ) :
    bandedSymmSubmodule N d →L[ℝ] Matrix (Fin N) (Fin N) ℝ :=
  { toFun := fun w ↦
      ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) : Matrix (Fin N) (Fin N) ℝ)
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    cont := continuous_subtype_val.comp continuous_subtype_val }

private noncomputable def bandedEntryCLM (N d : ℕ) (i j : Fin N) :
    bandedSymmSubmodule N d →L[ℝ] ℝ :=
  { toFun := fun w ↦ bandedEmbCLM N d w i j, map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (continuous_apply j).comp ((continuous_apply i).comp (bandedEmbCLM N d).continuous) }

private noncomputable def slidingBlockCLM (N d k m : ℕ) (hkm : k + m ≤ N) :
    bandedSymmSubmodule N d →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
  { toFun := fun w ↦ slidingPrincipalSubmatrix (bandedEmbCLM N d w) k m hkm
    map_add' := fun _ _ ↦ by ext i j; rfl, map_smul' := fun _ _ ↦ by ext i j; rfl
    cont := continuous_pi fun i ↦ continuous_pi fun j ↦
      (bandedEntryCLM N d ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩).continuous }

private def slidingTailSubTwo {m : ℕ} (h2 : 2 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  M.submatrix (fun i : Fin 2 ↦ ⟨m - 2 + i.1, by omega⟩) (fun j : Fin 2 ↦ ⟨m - 2 + j.1, by omega⟩)

private def tailCommutator {m : ℕ} (h2 : 2 ≤ m) (M : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  (slidingTailSubTwo h2 M * slidingTailSubTwo h2 (M ^ 2) -
    slidingTailSubTwo h2 (M ^ 2) * slidingTailSubTwo h2 M) 0 1

private noncomputable def slidingTailCommutatorPoly (N k m : ℕ) (hm3 : 3 ≤ m) (hkm : k + m ≤ N)
    (w : bandedSymmSubmodule N 2) : ℝ :=
  tailCommutator (by omega) (slidingPrincipalSubmatrix (bandedEmbCLM N 2 w) k m hkm)

private lemma analyticOnNhd_slidingTailCommutatorPoly (N k m : ℕ) (hm3 : 3 ≤ m)
    (hkm : k + m ≤ N) :
    AnalyticOnNhd ℝ (slidingTailCommutatorPoly N k m hm3 hkm) Set.univ := by
  let L := slidingBlockCLM N 2 k m hkm
  have hB : ∀ i j : Fin m, AnalyticOnNhd ℝ (fun w ↦ L w i j) Set.univ := fun i j ↦
    (bandedEntryCLM N 2 ⟨k + i.1, by omega⟩ ⟨k + j.1, by omega⟩).analyticOnNhd Set.univ
  have hB2 : ∀ i j : Fin m, AnalyticOnNhd ℝ (fun w ↦ ((L w) ^ 2) i j) Set.univ := fun i j ↦ by
    simp_rw [sq, Matrix.mul_apply]
    exact Finset.analyticOnNhd_fun_sum _ fun r _ ↦ (hB i r).mul (hB r j)
  let k0 : Fin m := ⟨m - 2, by omega⟩; let k1 : Fin m := ⟨m - 2 + 1, by omega⟩
  rw [show slidingTailCommutatorPoly N k m hm3 hkm = fun w ↦
      (L w k0 k0 * (L w ^ 2) k0 k1 + L w k0 k1 * (L w ^ 2) k1 k1) -
        ((L w ^ 2) k0 k0 * L w k0 k1 + (L w ^ 2) k0 k1 * L w k1 k1) by
    funext w; simp only [slidingTailCommutatorPoly, tailCommutator, slidingTailSubTwo,
      Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, submatrix_apply]; rfl]
  exact (((hB k0 k0).mul (hB2 k0 k1)).fun_add ((hB k0 k1).mul (hB2 k1 k1))).fun_sub
    (((hB2 k0 k0).mul (hB k0 k1)).fun_add ((hB2 k0 k1).mul (hB k1 k1)))

private lemma not_isPentaAlphaMatrix_of_tailCommutator_ne_zero {m : ℕ} (h2 : 2 ≤ m)
    {M : Matrix (Fin m) (Fin m) ℝ} (hne : tailCommutator h2 M ≠ 0) :
    ¬ IsPentaAlphaMatrix M h2 := fun hα ↦ by
  obtain ⟨hreg, hα'⟩ := (isPentaAlphaMatrix_iff M h2).mp hα
  have hc := commute_tailTwo_sq_of_pentaAlphaCondition h2
    (leadingEigenbasisPosLast_mulVec hreg le_rfl) hα'
  rw [leadingPrincipalSubmatrix_self M le_rfl] at hc
  exact hne (by
    dsimp only [tailCommutator, slidingTailSubTwo]; rw [hc.eq, sub_self, Matrix.zero_apply])

private lemma slidingTailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix
    {N k m : ℕ} (hm3 : 3 ≤ m) (hkm : k + m ≤ N) {w : bandedSymmSubmodule N 2}
    (hα : IsPentaAlphaMatrix (slidingPrincipalSubmatrix (bandedEmbCLM N 2 w) k m hkm)
      (by omega)) :
    slidingTailCommutatorPoly N k m hm3 hkm w = 0 :=
  by_contra fun hne ↦ not_isPentaAlphaMatrix_of_tailCommutator_ne_zero (by omega) hne hα

private lemma symTridiag_tailCommutator_three_four {m : ℕ} (hm : m = 3 ∨ m = 4) :
    tailCommutator (by omega : 2 ≤ m) (symTridiag m 0 (fun _ ↦ 1)) ≠ 0 := by
  rcases hm with rfl | rfl <;>
    · simp only [tailCommutator, slidingTailSubTwo, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_two, submatrix_apply, sq, Fin.sum_univ_three, Fin.sum_univ_four,
        symTridiag_def, Matrix.of_apply]; norm_num

private noncomputable def wSymTridiag (N : ℕ) : bandedSymmSubmodule N 2 :=
  ⟨⟨symTridiag N 0 (fun _ ↦ 1),
    Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_symTridiag N 0 (fun _ ↦ 1))⟩,
    symTridiag_isBanded (by decide) 0 (fun _ ↦ 1)⟩

private lemma slidingTailCommutatorPoly_symTridiag_ne_zero
    {N k m : ℕ} (hm : m = 3 ∨ m = 4) (hkm : k + m ≤ N) :
    slidingTailCommutatorPoly N k m (by omega) hkm (wSymTridiag N) ≠ 0 := by
  dsimp only [slidingTailCommutatorPoly]
  have hsub : slidingPrincipalSubmatrix (bandedEmbCLM N 2 (wSymTridiag N)) k m hkm =
      symTridiag m 0 (fun _ ↦ 1) := slidingPrincipalSubmatrix_symTridiag hkm 0 (fun _ ↦ 1)
  rw [hsub]; exact symTridiag_tailCommutator_three_four hm

private lemma fin_iInter_analytic_open_dense_null {N n : ℕ}
    (f : Fin n → bandedSymmSubmodule N 2 → ℝ) (hf : ∀ k : Fin n, AnalyticOnNhd ℝ (f k) Set.univ)
    (hne : ∀ k : Fin n, ∃ w₀ : bandedSymmSubmodule N 2, f k w₀ ≠ 0) :
    let U := ⋂ k : Fin n, {w | f k w ≠ 0}
    IsOpen U ∧ Dense U ∧
      ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0 := by
  classical
  let F : Fin n → Set (bandedSymmSubmodule N 2) := fun k ↦ {w | f k w ≠ 0}
  have hcomp : ∀ k : Fin n, (F k)ᶜ = {w ∈ Set.univ | f k w = 0} := fun _ ↦ by ext w; simp [F]
  have hopen : ∀ k : Fin n, IsOpen (F k) := fun k ↦
    isOpen_ne.preimage (continuousOn_univ.mp (hf k).continuousOn)
  have hdense : ∀ k : Fin n, Dense (F k) := fun k ↦ by
    obtain ⟨w₀, hw₀⟩ := hne k
    rw [dense_iff_closure_eq, closure_eq_compl_interior_compl, hcomp k,
      (hf k).interior_setOf_eq_zero_eq_empty isPreconnected_univ ⟨w₀, Set.mem_univ w₀, hw₀⟩,
      Set.compl_empty]
  have hsub : ∀ s : Finset (Fin n), IsOpen (⋂ i ∈ s, F i) ∧ Dense (⋂ i ∈ s, F i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp [isOpen_univ, dense_univ]
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert]
      exact ⟨(hopen a).inter ih.1, (hdense a).inter_of_isOpen_left ih.2 (hopen a)⟩
  refine ⟨isOpen_iInter_of_finite hopen, by simpa [F] using (hsub Finset.univ).2, fun μ _ ↦ ?_⟩
  rw [Set.compl_iInter]; exact measure_iUnion_null fun k ↦ by
    obtain ⟨w₀, hw₀⟩ := hne k; rw [hcomp k]
    exact (hf k).measure_setOf_eq_zero isPreconnected_univ ⟨w₀, Set.mem_univ w₀, hw₀⟩

private lemma exists_outer_entry_ne_zero {N k : ℕ} (hk : k + 4 ≤ N) :
    ∃ w₀ : bandedSymmSubmodule N 2,
      bandedEmbCLM N 2 w₀ ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ ≠ 0 := by
  let i1 : Fin N := ⟨k + 1, by omega⟩; let i3 : Fin N := ⟨k + 3, by omega⟩
  let M₀ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    if (i = i1 ∧ j = i3) ∨ (i = i3 ∧ j = i1) then 1 else 0
  have hsymm : M₀.IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, M₀, Matrix.of_apply]
    simp [show ((j = i1 ∧ i = i3) ∨ (j = i3 ∧ i = i1)) ↔
      ((i = i1 ∧ j = i3) ∨ (i = i3 ∧ j = i1)) by tauto]
  have hband : M₀.IsBanded 2 2 := by
    rw [isBanded_def]; intro i j hgt; simp only [M₀, Matrix.of_apply]
    refine ite_eq_right_iff.mpr ?_; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      · simp only [i1, i3] at hgt; omega
  exact ⟨⟨⟨M₀, Matrix.isHermitian_iff_isSelfAdjoint.mp hsymm⟩, hband⟩,
    by change M₀ i1 i3 ≠ 0; simp [M₀, i1, i3]⟩

/-- Open, dense, full-additive-Haar-measure genericity for `4 × 4` optimal pentadiagonal
sliding-minor reconstruction (`4 ≤ N`). -/
theorem penta_sliding_optimal_generic_unique {N : ℕ} (hN : 4 ≤ N) :
    let emb := fun w : bandedSymmSubmodule N 2 ↦
      ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) : Matrix (Fin N) (Fin N) ℝ)
    let Generic : Set (bandedSymmSubmodule N 2) :=
      {w : bandedSymmSubmodule N 2 |
        IsSlidingMinorRegular (emb w) 4 ∧
        (∀ (k : ℕ) (hk : k + 3 ≤ N),
          ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix (emb w) k 3 hk) (by decide)) ∧
        (∀ (k : ℕ) (hk : k + 4 ≤ N),
          ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix (emb w) k 4 hk) (by decide)) ∧
        (∀ (k : ℕ) (hk : k + 4 ≤ N), emb w ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ ≠ 0)}
    (∃ U : Set (bandedSymmSubmodule N 2),
      IsOpen U ∧ Dense U ∧
        (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0) ∧
        U ⊆ Generic) ∧
      Dense Generic ∧
      (∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Genericᶜ = 0) ∧
      (∀ w ∈ Generic, ∀ (k : ℕ) (hk : k + 4 ≤ N) (hreg : IsSlidingMinorRegular (emb w) 4),
        (pentaStepSolutions hreg hk : Set (Fin 3 → ℝ)) =
            {slidingBorderVec (emb w) k 3 hk, -slidingBorderVec (emb w) k 3 hk} ∧
          (pentaStepSolutions hreg hk).card = 2) ∧
      (∀ w₁ ∈ Generic, ∀ w₂ ∈ Generic,
        ∀ (hreg₁ : IsSlidingMinorRegular (emb w₁) 4)
          (hreg₂ : IsSlidingMinorRegular (emb w₂) 4),
        (∀ (n : ℕ) (hn : n ≤ 3),
          (hreg₁.1.leadingPrincipalSubmatrix (hn.trans (by omega : 3 ≤ N))).eigenvaluesInc =
            (hreg₂.1.leadingPrincipalSubmatrix (hn.trans (by omega : 3 ≤ N))).eigenvaluesInc) →
        (∀ (k : ℕ) (hk : k + 4 ≤ N),
          (isHermitian_slidingPrincipalSubmatrix hreg₁.1 hk).eigenvaluesInc =
            (isHermitian_slidingPrincipalSubmatrix hreg₂.1 hk).eigenvaluesInc) →
        (let hInit₁ : (emb w₁ |>.leadingPrincipalSubmatrix (by omega : 3 ≤ N)).IsLeadingRegular :=
            (slidingPrincipalSubmatrix_zero_eq_leading (emb w₁) (by omega : 3 ≤ N)) ▸
              (hreg₁.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ 3)
         let hInit₂ : (emb w₂ |>.leadingPrincipalSubmatrix (by omega : 3 ≤ N)).IsLeadingRegular :=
            (slidingPrincipalSubmatrix_zero_eq_leading (emb w₂) (by omega : 3 ≤ N)) ▸
              (hreg₂.2 0 (by omega)).leadingPrincipalSubmatrix (Nat.le_succ 3)
         ∀ (n : ℕ) (hn : n + 1 ≤ 3),
          leadingSignIndicators hInit₁ hn = leadingSignIndicators hInit₂ hn) →
        (∀ (k : ℕ) (hk : k + 4 ≤ N),
          signInd (emb w₁ ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩) =
            signInd (emb w₂ ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩)) →
        w₁ = w₂) := by
  dsimp only
  let emb := fun w : bandedSymmSubmodule N 2 ↦
    ((w : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)) : Matrix (Fin N) (Fin N) ℝ)
  let Generic : Set (bandedSymmSubmodule N 2) := {w | IsSlidingMinorRegular (emb w) 4 ∧
    (∀ k (hk : k + 3 ≤ N),
      ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix (emb w) k 3 hk) (by decide)) ∧
    (∀ k (hk : k + 4 ≤ N),
      ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix (emb w) k 4 hk) (by decide)) ∧
    (∀ k (hk : k + 4 ≤ N), emb w ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ ≠ 0)}
  let fReg : Fin (N - 3) → bandedSymmSubmodule N 2 → ℝ :=
    fun k w ↦ leadingResultantProd 4 (slidingBlockCLM N 2 k.1 4 (by omega) w)
  let f3 : Fin (N - 2) → bandedSymmSubmodule N 2 → ℝ :=
    fun k ↦ slidingTailCommutatorPoly N k.1 3 le_rfl (by omega)
  let f4 : Fin (N - 3) → bandedSymmSubmodule N 2 → ℝ :=
    fun k ↦ slidingTailCommutatorPoly N k.1 4 (by decide) (by omega)
  let fBand : Fin (N - 3) → bandedSymmSubmodule N 2 → ℝ :=
    fun k w ↦ bandedEmbCLM N 2 w ⟨k.1 + 1, by omega⟩ ⟨k.1 + 3, by omega⟩
  have hUreg := fin_iInter_analytic_open_dense_null fReg
    (fun k ↦ analyticOnNhd_leadingResultantProd_comp 4 (slidingBlockCLM N 2 k.1 4 (by omega)))
    (fun k ↦ ⟨wSymTridiag N, (isLeadingRegular_iff_leadingResultantProd_ne_zero
      (isHermitian_slidingPrincipalSubmatrix (isHermitian_symTridiag N 0 (fun _ ↦ 1))
        (by omega))).mp ((isSlidingMinorRegular_symTridiag_zero_one N 4).2 k.1 (by omega))⟩)
  have hU3 := fin_iInter_analytic_open_dense_null f3
    (fun k ↦ analyticOnNhd_slidingTailCommutatorPoly N k.1 3 le_rfl (by omega))
    (fun k ↦ ⟨wSymTridiag N,
      slidingTailCommutatorPoly_symTridiag_ne_zero (Or.inl rfl) (by omega)⟩)
  have hU4 := fin_iInter_analytic_open_dense_null f4
    (fun k ↦ analyticOnNhd_slidingTailCommutatorPoly N k.1 4 (by decide) (by omega))
    (fun k ↦ ⟨wSymTridiag N,
      slidingTailCommutatorPoly_symTridiag_ne_zero (Or.inr rfl) (by omega)⟩)
  have hUband := fin_iInter_analytic_open_dense_null fBand
    (fun k ↦ (bandedEntryCLM N 2 ⟨k.1 + 1, by omega⟩ ⟨k.1 + 3, by omega⟩).analyticOnNhd Set.univ)
    (fun k ↦ exists_outer_entry_ne_zero (by omega))
  dsimp only at hUreg hU3 hU4 hUband
  let U := (⋂ k, {w | fReg k w ≠ 0}) ∩ (⋂ k, {w | f3 k w ≠ 0}) ∩
    (⋂ k, {w | f4 k w ≠ 0}) ∩ (⋂ k, {w | fBand k w ≠ 0})
  have hU_dense : Dense U :=
    ((hUreg.2.1.inter_of_isOpen_left hU3.2.1 hUreg.1).inter_of_isOpen_left hU4.2.1
      (hUreg.1.inter hU3.1)).inter_of_isOpen_left hUband.2.1
      ((hUreg.1.inter hU3.1).inter hU4.1)
  have hU_null : ∀ (μ : Measure (bandedSymmSubmodule N 2)) [μ.IsAddHaarMeasure], μ Uᶜ = 0 :=
    fun μ _ ↦ by
      rw [show Uᶜ = (((⋂ k, {w | fReg k w ≠ 0})ᶜ ∪ (⋂ k, {w | f3 k w ≠ 0})ᶜ) ∪
        (⋂ k, {w | f4 k w ≠ 0})ᶜ) ∪ (⋂ k, {w | fBand k w ≠ 0})ᶜ by simp [U]]
      exact measure_union_null (measure_union_null (measure_union_null
        (hUreg.2.2 μ) (hU3.2.2 μ)) (hU4.2.2 μ)) (hUband.2.2 μ)
  have hU_sub : U ⊆ Generic := by
    rintro w ⟨⟨⟨hwReg, hw3⟩, hw4⟩, hwBand⟩
    have hw_herm : (bandedEmbCLM N 2 w).IsHermitian := selfAdjoint.isHermitian_coe w.1
    exact ⟨⟨hw_herm, fun k hk ↦ (isLeadingRegular_iff_leadingResultantProd_ne_zero
          (isHermitian_slidingPrincipalSubmatrix hw_herm hk)).mpr
          (Set.mem_iInter.mp hwReg ⟨k, by omega⟩)⟩,
      fun k hk hα ↦ Set.mem_iInter.mp hw3 ⟨k, by omega⟩
        (slidingTailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix le_rfl hk hα),
      fun k hk hα ↦ Set.mem_iInter.mp hw4 ⟨k, by omega⟩
        (slidingTailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix (by decide) hk hα),
      fun k hk ↦ Set.mem_iInter.mp hwBand ⟨k, by omega⟩⟩
  refine ⟨⟨U, ((hUreg.1.inter hU3.1).inter hU4.1).inter hUband.1, hU_dense, hU_null, hU_sub⟩,
    hU_dense.mono hU_sub,
    fun μ _ ↦ measure_mono_null (Set.compl_subset_compl.mpr hU_sub) (hU_null μ),
    fun w hw k hk hreg ↦
      pentaStepSolutions_eq_antipodal_of_not_alpha w.2 hreg hk (hw.2.1 k (by omega)),
    fun w₁ hw₁ w₂ hw₂ hreg₁ hreg₂ hspecInit hspecOpt hsgnInit hsgnCol ↦ Subtype.ext (Subtype.ext
      (sliding_optimal_repaired_unique (by decide : 1 ≤ 2) hN w₁.2 w₂.2 hreg₁ hreg₂
        (fun k hk ↦ (penta_sliding_step_card_two_of_not_alpha w₁.2 hreg₁ hk
          (hw₁.2.1 k (by omega))).1)
        (fun k hk ↦ (penta_sliding_step_card_two_of_not_alpha w₂.2 hreg₂ hk
          (hw₂.2.1 k (by omega))).1)
        hw₁.2.2.2 hw₂.2.2.2 hspecInit hspecOpt hsgnInit hsgnCol))⟩

end OptimalPentadiagonalGenericity

/-! ### 3. Concrete `d = 2` Intended-Domain Witnesses -/

section ConcreteWitnesses

/-- Tridiagonal intended-domain witness (`N = 5`, `d = 2`): `J = symTridiag 5 0 (fun _ ↦ 1)`. -/
theorem tridiag_five_sliding_witness :
    let J := symTridiag 5 0 (fun _ ↦ 1)
    let hreg4 := isSlidingMinorRegular_symTridiag_zero_one 5 4
    J.IsBanded 2 2 ∧ J.IsBanded 1 1 ∧
      IsSlidingMinorRegular J 3 ∧ IsSlidingMinorRegular J 4 ∧
      (∀ (k : ℕ) (hk : k + 3 ≤ 5),
        ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix J k 3 hk) (by decide)) ∧
      (∀ (k : ℕ) (hk : k + 4 ≤ 5),
        ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix J k 4 hk) (by decide)) ∧
      (∀ (k : ℕ) (hk : k + 4 ≤ 5),
        (pentaStepSolutions hreg4 hk : Set (Fin 3 → ℝ)) =
            {slidingBorderVec J k 3 hk, -slidingBorderVec J k 3 hk} ∧
          (pentaStepSolutions hreg4 hk).card = 2) ∧
      J 1 3 = 0 := by
  dsimp only; let J := symTridiag 5 0 (fun _ ↦ 1)
  have hJb2 : J.IsBanded 2 2 := symTridiag_isBanded (by decide) 0 (fun _ ↦ 1)
  have hreg4 := isSlidingMinorRegular_symTridiag_zero_one 5 4
  have hnot3 : ∀ (k : ℕ) (hk : k + 3 ≤ 5),
      ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix J k 3 hk) (by decide) := fun k hk hα ↦
    slidingTailCommutatorPoly_symTridiag_ne_zero (N := 5) (Or.inl rfl) hk
      (slidingTailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix le_rfl hk (w := wSymTridiag 5) hα)
  have hnot4 : ∀ (k : ℕ) (hk : k + 4 ≤ 5),
      ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix J k 4 hk) (by decide) := fun k hk hα ↦
    slidingTailCommutatorPoly_symTridiag_ne_zero (N := 5) (Or.inr rfl) hk
      (slidingTailCommutatorPoly_eq_zero_of_isPentaAlphaMatrix
        (by decide) hk (w := wSymTridiag 5) hα)
  exact ⟨hJb2, symTridiag_isBanded (by decide) 0 (fun _ ↦ 1),
    isSlidingMinorRegular_symTridiag_zero_one 5 3, hreg4, hnot3, hnot4,
    fun k hk ↦ pentaStepSolutions_eq_antipodal_of_not_alpha hJb2 hreg4 hk (hnot3 k (by omega)),
    by simp [symTridiag_def]⟩

/-- Concrete non-tridiagonal all-integer `5 × 5` regular pentadiagonal witness with nonzero
outermost band entries (`1`) across every `3 × 3` and `4 × 4` sliding minor. -/
@[expose] def pentaSlidingWitnessFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j : Fin 5 ↦
    if i = j then match i.1 with | 0 => -1 | 1 => 0 | 2 => 1 | 3 => 2 | _ => -1
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0

theorem pentaSlidingWitnessFive_def :
    pentaSlidingWitnessFive = Matrix.of fun i j : Fin 5 ↦
      if i = j then match i.1 with | 0 => -1 | 1 => 0 | 2 => 1 | 3 => 2 | _ => -1
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0 := rfl

@[simp, grind =] theorem pentaSlidingWitnessFive_apply (i j : Fin 5) :
    pentaSlidingWitnessFive i j =
      if i = j then match i.1 with | 0 => -1 | 1 => 0 | 2 => 1 | 3 => 2 | _ => -1
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0 := rfl

theorem pentaSlidingWitnessFive_isHermitian : pentaSlidingWitnessFive.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

theorem pentaSlidingWitnessFive_isBanded :
    pentaSlidingWitnessFive.IsBanded 2 2 ∧ ¬ pentaSlidingWitnessFive.IsBanded 1 1 :=
  ⟨fun i j hgt ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun h1 ↦ by have h02 := h1 0 2 (by decide); simp at h02⟩

private def pentaOnes4 (d0 d1 d2 d3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j : Fin 4 ↦
    if i = j then match i.1 with | 0 => d0 | 1 => d1 | 2 => d2 | _ => d3
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 ∨ i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0

private lemma pentaOnes4_isHermitian (d0 d1 d2 d3 : ℝ) :
    (pentaOnes4 d0 d1 d2 d3).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pentaOnes4]

private lemma det_fin_three_sp {R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.det = M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 -
      M 0 2 * M 1 1 * M 2 0 - M 0 1 * M 1 0 * M 2 2 - M 0 0 * M 1 2 * M 2 1 := by
  rw [det_fin_three]; ring

private lemma pentaOnes4_charpolys (d0 d1 d2 d3 : ℝ) :
    let M := pentaOnes4 d0 d1 d2 d3
    let a0 := X - C d0; let a1 := X - C d1; let a2 := X - C d2; let a3 := X - C d3
    (M.leadingPrincipalSubmatrix (by decide : 1 ≤ 4)).charpoly = a0 ∧
    (M.leadingPrincipalSubmatrix (by decide : 2 ≤ 4)).charpoly = a0 * a1 - 1 ∧
    (M.leadingPrincipalSubmatrix (by decide : 3 ≤ 4)).charpoly =
      a0 * a1 * a2 - a0 - a1 - a2 - 2 ∧
    (M.leadingPrincipalSubmatrix (by decide : 4 ≤ 4)).charpoly =
      a0 * a1 * a2 * a3 - a0 * (a1 + a2 + a3 + 2) - a3 * (a1 + a2 + 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [charpoly, det_fin_one]; simp [pentaOnes4]
  · rw [charpoly, det_fin_two]; simp [pentaOnes4]
  · rw [charpoly, det_fin_three_sp]; simp [pentaOnes4]; ring
  · rw [charpoly, Matrix.det_succ_row_zero, Fin.sum_univ_four]
    have hs0 : Fin.succAbove (0 : Fin 4) = Fin.succ := funext fun j ↦ by fin_cases j <;> rfl
    have hs1 : Fin.succAbove (1 : Fin 4) = ![0, 2, 3] := funext fun j ↦ by fin_cases j <;> rfl
    have hs2 : Fin.succAbove (2 : Fin 4) = ![0, 1, 3] := funext fun j ↦ by fin_cases j <;> rfl
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul, pow_one,
      neg_mul, show (-1 : ℝ[X]) ^ (2 : ℕ) = 1 by ring, submatrix_apply, det_fin_three_sp,
      hs0, hs1, hs2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      show Fin.succ (2 : Fin 3) = (3 : Fin 4) from rfl, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    simp [charmatrix, pentaOnes4]; ring

private lemma pentaOnes4_isLeadingRegular {d0 d1 d2 d3 : ℝ} (p1 q1 p2 q2 p3 q3 : ℝ[X])
    (h1 : p1 * (X - C d0) + q1 * ((X - C d0) * (X - C d1) - 1) = 1)
    (h2 : p2 * ((X - C d0) * (X - C d1) - 1) +
      q2 * ((X - C d0) * (X - C d1) * (X - C d2) -
        (X - C d0) - (X - C d1) - (X - C d2) - 2) = 1)
    (h3 : p3 * ((X - C d0) * (X - C d1) * (X - C d2) -
        (X - C d0) - (X - C d1) - (X - C d2) - 2) +
      q3 * ((X - C d0) * (X - C d1) * (X - C d2) * (X - C d3) -
        (X - C d0) * ((X - C d1) + (X - C d2) + (X - C d3) + 2) -
        (X - C d3) * ((X - C d1) + (X - C d2) + 2)) = 1) :
    (pentaOnes4 d0 d1 d2 d3).IsLeadingRegular := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := pentaOnes4_charpolys d0 d1 d2 d3
  rw [isLeadingRegular_iff_isCoprime_charpoly (pentaOnes4_isHermitian d0 d1 d2 d3)]; intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl | rfl | rfl | rfl
  · rw [show ((pentaOnes4 d0 d1 d2 d3).leadingPrincipalSubmatrix
      (Nat.le_of_succ_le hn)).charpoly = 1 from charpoly_isEmpty]; exact isCoprime_one_left
  · rw [hc1, hc2]; exact ⟨p1, q1, h1⟩
  · rw [hc2, hc3]; exact ⟨p2, q2, h2⟩
  · rw [hc3, hc4]; exact ⟨p3, q3, h3⟩

private lemma pentaSWF_k0_regular :
    (slidingPrincipalSubmatrix pentaSlidingWitnessFive 0 4 (by decide)).IsLeadingRegular := by
  rw [show slidingPrincipalSubmatrix pentaSlidingWitnessFive 0 4 (by decide) =
      pentaOnes4 (-1) 0 1 2 by ext i j; fin_cases i <;> fin_cases j <;>
        simp [slidingPrincipalSubmatrix_apply, pentaSlidingWitnessFive_apply, pentaOnes4]]
  exact pentaOnes4_isLeadingRegular X (-1) (2 * X ^ 2 - 3 * X - 3) (1 - 2 * X)
    (9 * X ^ 3 - 23 * X ^ 2 - 41 * X + 49) (-9 * X ^ 2 + 5 * X + 33)
    (by simp; ring) (by simp; ring) (by simp [map_ofNat]; ring)

private lemma pentaSWF_k1_regular :
    (slidingPrincipalSubmatrix pentaSlidingWitnessFive 1 4 (by decide)).IsLeadingRegular := by
  rw [show slidingPrincipalSubmatrix pentaSlidingWitnessFive 1 4 (by decide) =
      pentaOnes4 0 1 2 (-1) by ext i j; fin_cases i <;> fin_cases j <;>
        simp [slidingPrincipalSubmatrix_apply, pentaSlidingWitnessFive_apply, pentaOnes4]]
  exact pentaOnes4_isLeadingRegular (X - 1) (-1) (2 * X ^ 2 - 7 * X + 2) (3 - 2 * X)
    (9 * X ^ 3 - 14 * X ^ 2 - 60 * X - 18) (-9 * X ^ 2 + 23 * X + 19)
    (by simp; ring) (by simp [map_ofNat]; ring) (by simp [map_ofNat]; ring)

private lemma pentaSWF_k2_three_regular :
    (slidingPrincipalSubmatrix pentaSlidingWitnessFive 2 3 (by decide)).IsLeadingRegular := by
  rw [show slidingPrincipalSubmatrix pentaSlidingWitnessFive 2 3 (by decide) =
      (pentaOnes4 1 2 (-1) 0).leadingPrincipalSubmatrix (by decide : 3 ≤ 4) by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [slidingPrincipalSubmatrix_apply, pentaSlidingWitnessFive_apply, pentaOnes4]]
  obtain ⟨hc1, hc2, hc3, -⟩ := pentaOnes4_charpolys 1 2 (-1) 0
  simp only [map_neg, map_one, map_ofNat, sub_neg_eq_add] at hc1 hc2 hc3
  rw [isLeadingRegular_iff_isCoprime_charpoly
    ((pentaOnes4_isHermitian 1 2 (-1) 0).leadingPrincipalSubmatrix (by decide : 3 ≤ 4))]
  have hsub {m : ℕ} (hm : m ≤ 3) : ((pentaOnes4 1 2 (-1) 0).leadingPrincipalSubmatrix
      (by decide : 3 ≤ 4)).leadingPrincipalSubmatrix hm =
      (pentaOnes4 1 2 (-1) 0).leadingPrincipalSubmatrix (hm.trans (by decide : 3 ≤ 4)) := rfl
  intro n hn; rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · rw [show (((pentaOnes4 1 2 (-1) 0).leadingPrincipalSubmatrix
      (by decide : 3 ≤ 4)).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1 from
      charpoly_isEmpty]; exact isCoprime_one_left
  · rw [hsub (by decide), hsub (by decide), hc1, hc2]; exact ⟨X - 2, -1, by ring⟩
  · rw [hsub (by decide), hsub (by decide), hc2, hc3]
    exact ⟨2 * X ^ 2 - 3 * X - 9, 5 - 2 * X, by ring⟩

private lemma pentaSWF_not_alpha {k m : ℕ} (hm : m = 3 ∨ m = 4) (hkm : k + m ≤ 5) :
    ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix pentaSlidingWitnessFive k m hkm)
      (by omega) := by
  refine not_isPentaAlphaMatrix_of_tailCommutator_ne_zero (by omega) ?_
  rcases hm with rfl | rfl <;>
    [rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl;
     rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl] <;>
    · simp only [tailCommutator, slidingTailSubTwo, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_succ, Fin.sum_univ_zero, submatrix_apply, slidingPrincipalSubmatrix_apply,
        sq, pentaSlidingWitnessFive_apply]; norm_num

/-- Intended-domain non-tridiagonal pentadiagonal `5 × 5` witness (`d = 2, N = 5`). -/
theorem pentaSlidingWitnessFive_optimal_witness :
    let B := pentaSlidingWitnessFive
    let hreg4 : IsSlidingMinorRegular B 4 :=
      ⟨pentaSlidingWitnessFive_isHermitian, fun k hk ↦ by
        rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
        exacts [pentaSWF_k0_regular, pentaSWF_k1_regular]⟩
    let hregInit : (B.leadingPrincipalSubmatrix (by decide : 3 ≤ 5)).IsLeadingRegular :=
      (slidingPrincipalSubmatrix_zero_eq_leading B (by decide : 3 ≤ 5)) ▸
        (hreg4.2 0 (by decide)).leadingPrincipalSubmatrix (Nat.le_succ 3)
    let σInit : ∀ (n : ℕ), n ≤ 3 → Fin n → ℝ := fun n hn i ↦
      (hreg4.1.leadingPrincipalSubmatrix (hn.trans (by decide : 3 ≤ 5))).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm i)
    let σOpt : ∀ (k : ℕ), k + 4 ≤ 5 → Fin 4 → ℝ := fun k hk j ↦
      (isHermitian_slidingPrincipalSubmatrix hreg4.1 hk).eigenvaluesInc
        (Fin.cast (Fintype.card_fin 4).symm j)
    let sInit : ∀ (n : ℕ), n + 1 ≤ 3 → Fin n → ℝ := fun _ hn ↦
      leadingSignIndicators hregInit hn
    let sCol : ∀ (k : ℕ), k + 4 ≤ 5 → ℝ := fun k _ ↦
      signInd (B ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩)
    B.IsBanded 2 2 ∧ ¬ B.IsBanded 1 1 ∧
      IsSlidingMinorRegular B 4 ∧ IsSlidingMinorRegular B 3 ∧
      B 0 2 = 1 ∧ B 1 3 = 1 ∧ B 2 4 = 1 ∧
      (∀ (k : ℕ) (hk : k + 3 ≤ 5),
        ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix B k 3 hk) (by decide)) ∧
      (∀ (k : ℕ) (hk : k + 4 ≤ 5),
        ¬ IsPentaAlphaMatrix (slidingPrincipalSubmatrix B k 4 hk) (by decide)) ∧
      (∀ (k : ℕ) (hk : k + 4 ≤ 5),
        (pentaStepSolutions hreg4 hk : Set (Fin 3 → ℝ)) =
            {slidingBorderVec B k 3 hk, -slidingBorderVec B k 3 hk} ∧
          (pentaStepSolutions hreg4 hk).card = 2) ∧
      (∀ (k : ℕ) (hk : k + 4 ≤ 5), B ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ ≠ 0) ∧
      B = reconstructSlidingOptimal (by decide : 1 ≤ 2) (by decide : 2 + 2 ≤ 5)
        σInit σOpt sInit sCol := by
  dsimp only; let B := pentaSlidingWitnessFive; have hBb := pentaSlidingWitnessFive_isBanded
  let hreg4 : IsSlidingMinorRegular B 4 := ⟨pentaSlidingWitnessFive_isHermitian, fun k hk ↦ by
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    exacts [pentaSWF_k0_regular, pentaSWF_k1_regular]⟩
  have hne : ∀ (k : ℕ) (hk : k + 4 ≤ 5), B ⟨k + 1, by omega⟩ ⟨k + 3, by omega⟩ ≠ 0 :=
    fun k hk ↦ by rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp [B]
  exact ⟨hBb.1, hBb.2, hreg4, ⟨pentaSlidingWitnessFive_isHermitian, fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
      exacts [pentaSWF_k0_regular.leadingPrincipalSubmatrix (by decide : 3 ≤ 4),
        pentaSWF_k1_regular.leadingPrincipalSubmatrix (by decide : 3 ≤ 4),
        pentaSWF_k2_three_regular]⟩,
    by simp, by simp, by simp,
    fun k hk ↦ pentaSWF_not_alpha (Or.inl rfl) hk, fun k hk ↦ pentaSWF_not_alpha (Or.inr rfl) hk,
    fun k hk ↦ pentaStepSolutions_eq_antipodal_of_not_alpha hBb.1 hreg4 hk
      (pentaSWF_not_alpha (Or.inl rfl) (by omega)),
    hne, eq_reconstructSlidingOptimal (by decide : 1 ≤ 2) (by decide : 2 + 2 ≤ 5) hBb.1 hreg4
      (fun k hk ↦ (penta_sliding_step_card_two_of_not_alpha hBb.1 hreg4 hk
        (pentaSWF_not_alpha (Or.inl rfl) (by omega))).1) hne⟩

end ConcreteWitnesses

/-! ### 4. Section 5 Summary Counts and Pentadiagonal Sign Comparison -/

section SummarySection

/-- Summary spectral parameter and sign counts across general, minimal banded, optimal banded,
and generic all-main-minors pentadiagonal regimes (`Inversion.tex`, Section 5). -/
theorem summary_spectral_param_counts :
    (∀ {N : ℕ}, 1 ≤ N →
      bandedParamCount N (N - 1) = N * (N + 1) / 2 ∧
        (∑ i : Fin N, i.1) = N * (N - 1) / 2) ∧
    (∀ {N d : ℕ}, d + 1 ≤ N →
      bandedParamCount N d = d * (d + 1) / 2 + (d + 1) * (N - d) ∧
        Fintype.card (SlidingMinimalSignIdx N d) = d * (d + 1) / 2 + d * (N - (d + 1))) ∧
    (∀ {N : ℕ}, 3 ≤ N →
      Fintype.card (SlidingMinimalSignIdx N 2) = 2 * N - 3 ∧ 2 * N - 3 < 2 * N - 1) ∧
    (∀ {N d : ℕ}, 1 ≤ d → d + 2 ≤ N →
      (d + 1) * (d + 2) / 2 + (d + 2) * (N - d - 1) = bandedParamCount N d + (N - d - 1) ∧
        Fintype.card (SlidingMinimalSignIdx N d) =
          (d * (d + 1) / 2 + (N - (d + 1))) + (d - 1) * (N - (d + 1))) ∧
    (∀ {N : ℕ}, 4 ≤ N →
      6 + 4 * (N - 3) = bandedParamCount N 2 + (N - 3) ∧ 3 + (N - 3) = N) ∧
    (∀ {N : ℕ}, 3 ≤ N → 1 + 2 + (N - 3) = N ∧ N - 1 < 1 + 2 + (N - 3)) := by
  refine ⟨fun {N} hN ↦ ⟨?_, ?_⟩, fun {N d} hd1 ↦
      ⟨bandedParamCount_eq_add (Nat.le_of_succ_le hd1), card_slidingMinimalSignIdx N d⟩,
    fun {N} hN ↦ ⟨(penta_minimal_sign_count_eq hN).1, by omega⟩,
    fun {N d} hd hd2 ↦ ⟨optimal_spectral_param_count_eq (Nat.le_of_succ_le hd2),
      by rw [card_slidingMinimalSignIdx N d]; exact optimal_sign_count_eq hd⟩,
    fun {N} hN ↦ ⟨(penta_optimal_spectral_count_eq hN).1, by omega⟩, fun {N} hN ↦ by omega⟩
  · rw [bandedParamCount_def, show 2 * N - (N - 1) = N + 1 by omega,
      show (N - 1) + 1 = N by omega, mul_comm]
  · rw [Fin.sum_univ_eq_sum_range (fun k ↦ k) N, Finset.sum_range_id]

private noncomputable def sumJ2 : Matrix (Fin 2) (Fin 2) ℝ := symTridiag 2 0 (fun _ ↦ 1)

private noncomputable def sumMat (v : Fin 2 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  symBorderMatrix sumJ2 v 0

private lemma sumMat_apply (v : Fin 2 → ℝ) (i j : Fin 3) :
    sumMat v i j = match i.1, j.1 with
      | 0, 1 => 1 | 1, 0 => 1 | 0, 2 => v 0 | 2, 0 => v 0
      | 1, 2 => v 1 | 2, 1 => v 1 | _, _ => 0 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · rw [sumMat, symBorderMatrix_apply_last_last]; rfl
  · rename_i j'; rw [sumMat, symBorderMatrix_apply_last_castSucc]; fin_cases j' <;> rfl
  · rename_i i'; rw [sumMat, symBorderMatrix_apply_castSucc_last]; fin_cases i' <;> rfl
  · rename_i i' j'; rw [sumMat, symBorderMatrix_apply_castSucc_castSucc]
    fin_cases i' <;> fin_cases j' <;> simp [sumJ2, symTridiag_def]

private lemma sumMat_leadingTwo (v : Fin 2 → ℝ) :
    (sumMat v).leadingPrincipalSubmatrix (by decide : 2 ≤ 3) = sumJ2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sumMat_apply, sumJ2, symTridiag_def]

private lemma sumMat0_isLeadingRegular : (sumMat ![1, 2]).IsLeadingRegular := by
  have hH : (sumMat ![1, 2]).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar sumJ2 ![1, 2] 0).mpr
      (isHermitian_symTridiag 2 0 (fun _ ↦ 1))
  have hc1 : ((sumMat ![1, 2]).leadingPrincipalSubmatrix (by decide : 1 ≤ 3)).charpoly = X := by
    rw [charpoly, det_fin_one]; simp [charmatrix, sumMat_apply]
  have hc2 : ((sumMat ![1, 2]).leadingPrincipalSubmatrix (by decide : 2 ≤ 3)).charpoly =
      X ^ 2 - 1 := by rw [charpoly, det_fin_two]; simp [charmatrix, sumMat_apply]; ring
  have hc3 : ((sumMat ![1, 2]).leadingPrincipalSubmatrix (by decide : 3 ≤ 3)).charpoly =
      X ^ 3 - 6 * X - 4 := by
    rw [charpoly, det_fin_three_sp]; simp [charmatrix, sumMat_apply, map_ofNat]; ring
  rw [isLeadingRegular_iff_isCoprime_charpoly hH]; intro n hn
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
  · rw [show ((sumMat ![1, 2]).leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).charpoly = 1
      from charpoly_isEmpty]; exact isCoprime_one_left
  · rw [hc1, hc2]; exact ⟨X, -1, by ring⟩
  · rw [hc2, hc3]
    refine ⟨C (1 / 9 : ℝ) * (5 * X ^ 2 - 4 * X - 25), C (1 / 9 : ℝ) * (4 - 5 * X), ?_⟩
    rw [show C (1 / 9 : ℝ) * (5 * X ^ 2 - 4 * X - 25) * (X ^ 2 - 1) +
        C (1 / 9 : ℝ) * (4 - 5 * X) * (X ^ 3 - 6 * X - 4) = C (1 / 9 : ℝ) * C (9 : ℝ) by
      rw [map_ofNat]; ring, ← C_mul]; norm_num

private lemma sumMat_conj_swap {v₀ v₁ : ℝ} (hreg : (sumMat ![v₀, v₁]).IsLeadingRegular) :
    ∃ hreg' : (sumMat ![v₁, v₀]).IsLeadingRegular,
      ∀ (n : ℕ) (hn : n ≤ 3),
        (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (hreg'.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc := by
  let P : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦
    if i.1 = 0 ∧ j.1 = 1 ∨ i.1 = 1 ∧ j.1 = 0 ∨ i.1 = 2 ∧ j.1 = 2 then 1 else 0
  have hPt : Pᵀ = P := by ext i j; fin_cases i <;> fin_cases j <;> simp [P]
  have hPP : P * P = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;> simp [P]
  have hEq : P * sumMat ![v₀, v₁] * P = sumMat ![v₁, v₀] := by
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three, P, Matrix.of_apply]
    fin_cases i <;> fin_cases j <;> simp [sumMat_apply]
  obtain ⟨hreg', hspec⟩ := symm_involutive_conj_leadingRegular hreg hPt hPP fun {n} hn ↦ by
    ext i j; rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl
    · exact Fin.elim0 i
    all_goals (fin_cases i <;> fin_cases j <;>
      simp [leadingPrincipalSubmatrix_apply, hEq, sumMat_apply])
  exact ⟨hEq ▸ hreg', fun n hn ↦ (hspec n hn).trans <|
    IsHermitian.eigenvaluesInc_congr (congrArg (·.leadingPrincipalSubmatrix hn) hEq) _ _⟩

private lemma sumMat_conj_neg {v₀ v₁ : ℝ} (hreg : (sumMat ![v₀, v₁]).IsLeadingRegular) :
    ∃ hreg' : (sumMat ![-v₀, -v₁]).IsLeadingRegular,
      ∀ (n : ℕ) (hn : n ≤ 3),
        (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (hreg'.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc := by
  let D : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1, 1, -1]
  have hEq : D * sumMat ![v₀, v₁] * D = sumMat ![-v₀, -v₁] := by
    ext i j; rw [mul_diagonal, diagonal_mul]; fin_cases i <;> fin_cases j <;> simp [sumMat_apply]
  obtain ⟨hreg', hspec⟩ := diagLastNeg_conj_leadingRegular hreg
  exact ⟨hEq ▸ hreg', fun n hn ↦ (hspec n hn).trans <|
    IsHermitian.eigenvaluesInc_congr (congrArg (·.leadingPrincipalSubmatrix hn) hEq) _ _⟩

/-- Concrete `N = 3` refutation of the Summary's `N - 1 = 2` vs `2 * N - 1 = 5` sign-count
claims: four pairwise distinct `(2, 2)`-banded leading-regular `3 × 3` matrices sharing
`A^{(1..2)}` and `σ(A^{(1..3)})`, where no binary sign `f : Matrix (Fin 3) (Fin 3) ℝ → Bool`
distinguishes all four, while `pentaTwoToThreeSigns` (`N = 3` total signs) separates them. -/
theorem summary_penta_n_minus_one_signs_counterexample :
    let J2 := symTridiag 2 0 (fun _ ↦ 1)
    let M0 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix J2 ![1, 2] 0
    let M1 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix J2 ![2, 1] 0
    let M2 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix J2 ![-1, -2] 0
    let M3 : Matrix (Fin 3) (Fin 3) ℝ := symBorderMatrix J2 ![-2, -1] 0
    let fam : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := ![M0, M1, M2, M3]
    Pairwise (fun i j : Fin 4 ↦ fam i ≠ fam j) ∧
      (∀ i : Fin 4,
        (fam i).IsLeadingRegular ∧ (fam i).IsBanded 2 2 ∧
          (∀ r c : Fin 3, r ≠ c → fam i r c ≠ 0) ∧
          (fam i).leadingPrincipalSubmatrix (by decide : 2 ≤ 3) = J2) ∧
      (∀ (n : ℕ) (hn : n ≤ 3) (h0 : M0.IsLeadingRegular) (h1 : M1.IsLeadingRegular)
          (h2 : M2.IsLeadingRegular) (h3 : M3.IsLeadingRegular),
        (h0.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (h1.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc ∧
        (h0.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (h2.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc ∧
        (h0.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
          (h3.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc) ∧
      (signInd (M0 0 1) = signInd (M1 0 1) ∧
        signInd (M0 0 2) = signInd (M1 0 2) ∧
        signInd (M0 1 2) = signInd (M1 1 2) ∧ M0 ≠ M1) ∧
      (∀ f : Matrix (Fin 3) (Fin 3) ℝ → Bool, ¬ Function.Injective fun i : Fin 4 ↦ f (fam i)) ∧
      (∀ (h0 : M0.IsLeadingRegular),
        let b2 := leadingEigenbasisPosLast h0 2 (by decide : 2 ≤ 3)
        let a2 := leadingBorderVec M0 (by decide : 2 + 1 ≤ 3)
        PentaAlphaCondition (by decide : 2 ≤ 2) b2 ∧
          (stepAlgSolutions 2 b2 (fun r ↦ |a2 ⬝ᵥ ⇑(b2 r)|)
            (leadingBorderNormSq M0 (by decide : 2 + 1 ≤ 3)) 0).card = 4) ∧
      (∀ hreg : ∀ i : Fin 4, IsSlidingMinorRegular (fam i) 3,
        Pairwise fun i j : Fin 4 ↦
          pentaTwoToThreeSigns (hreg i) 0 le_rfl ≠ pentaTwoToThreeSigns (hreg j) 0 le_rfl) := by
  dsimp only; let M0 := sumMat ![1, 2]; let M1 := sumMat ![2, 1]
  let M2 := sumMat ![-1, -2]; let M3 := sumMat ![-2, -1]
  let fam : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := ![M0, M1, M2, M3]
  have hreg0 : M0.IsLeadingRegular := sumMat0_isLeadingRegular
  obtain ⟨hreg1, hspec1⟩ := sumMat_conj_swap hreg0
  obtain ⟨hreg2, hspec2⟩ := sumMat_conj_neg hreg0
  obtain ⟨hreg3, hspec3⟩ := sumMat_conj_neg hreg1
  have hpair : Pairwise (fun i j : Fin 4 ↦ fam i ≠ fam j) := fun i j hij hEq ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [fam, M0, M1, M2, M3, sumMat, symBorderMatrix_inj] at hEq <;> try contradiction
    all_goals norm_num at hEq
  have hborder_nz : ∀ v : Fin 2 → ℝ, v 0 ≠ 0 → v 1 ≠ 0 →
      ∀ r c : Fin 3, r ≠ c → sumMat v r c ≠ 0 := fun v hv0 hv1 r c hrc ↦ by
    fin_cases r <;> fin_cases c <;> simp only [sumMat_apply] <;>
      first | exact absurd rfl hrc | exact one_ne_zero | exact hv0 | exact hv1
  have hband (a : Fin 4) : (fam a).IsBanded 2 2 := fun _ _ _ ↦ by omega
  have hsub2 : ∀ a : Fin 4, (fam a).leadingPrincipalSubmatrix (by decide : 2 ≤ 3) = sumJ2 :=
    fun a ↦ by fin_cases a <;> exact sumMat_leadingTwo _
  refine ⟨hpair, fun i ↦ (by fin_cases i <;> refine
      ⟨?_, hband _, hborder_nz _ (by norm_num) (by norm_num), hsub2 _⟩; exacts
      [hreg0, hreg1, hreg2, hreg3]),
    fun n hn _ _ _ _ ↦ ⟨hspec1 n hn, hspec2 n hn, (hspec1 n hn).trans (hspec3 n hn)⟩,
    ⟨by change signInd (M0 0 1) = signInd (M1 0 1); simp [M0, M1, sumMat_apply],
      by change signInd (M0 0 2) = signInd (M1 0 2)
         simp [M0, M1, sumMat_apply, signInd_pos_of_nonneg],
      by change signInd (M0 1 2) = signInd (M1 1 2)
         simp [M0, M1, sumMat_apply, signInd_pos_of_nonneg],
      hpair (by decide : (0 : Fin 4) ≠ 1)⟩,
    fun f hinj ↦ by have hle := Fintype.card_le_of_injective _ hinj; simp at hle,
    fun h0 ↦
      let hα := isLeadingRegular_fin_two_pentaAlphaCondition h0 (by decide : 2 ≤ 3)
      ⟨hα, (thm_penta_main h0 (hband 0) (by decide : 2 ≤ 2) _).2.2.2.2.2.2.1.mp hα⟩,
    fun hreg i j hij hs_eq ↦ hpair hij <|
      penta_minimal_unique (N := 3) le_rfl (hband i) (hband j) (hreg i) (hreg j)
        ((congrFun (congrFun (hsub2 i) 0) 0).trans (congrFun (congrFun (hsub2 j) 0) 0).symm)
        (IsHermitian.eigenvaluesInc_congr ((hsub2 i).trans (hsub2 j).symm) _ _)
        (fun k hk ↦ by
          obtain rfl : k = 0 := by omega
          have h0x : ∀ a : Fin 4, (isHermitian_slidingPrincipalSubmatrix
              (hreg a).1 hk).eigenvaluesInc =
              (hreg0.isHermitian.leadingPrincipalSubmatrix (le_rfl : 3 ≤ 3)).eigenvaluesInc := by
            intro a; rw [IsHermitian.eigenvaluesInc_congr
              (slidingPrincipalSubmatrix_zero_eq_leading _ hk) _
              ((hreg a).1.leadingPrincipalSubmatrix le_rfl)]
            fin_cases a
            · exact IsHermitian.eigenvaluesInc_congr rfl _ _
            · exact (IsHermitian.eigenvaluesInc_congr rfl _ _).trans (hspec1 3 le_rfl).symm
            · exact (IsHermitian.eigenvaluesInc_congr rfl _ _).trans (hspec2 3 le_rfl).symm
            · exact (IsHermitian.eigenvaluesInc_congr rfl _ _).trans
                ((hspec1 3 le_rfl).trans (hspec3 3 le_rfl)).symm
          exact (h0x i).trans (h0x j).symm)
        (congrArg signInd
          ((congrFun (congrFun (hsub2 i) 0) 1).trans (congrFun (congrFun (hsub2 j) 0) 1).symm))
        (fun k _ ↦ by obtain rfl : k = 0 := (by omega); exact hs_eq)⟩

end SummarySection

end Papers.arxiv_2106_01819
