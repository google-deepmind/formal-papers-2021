/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Maciążek, Uzy Smilansky, "Can one
   hear a matrix? Recovering a real symmetric matrix from its spectral data", arXiv:2106.01819v3,
   https://arxiv.org/abs/2106.01819v3, DOI: https://doi.org/10.1007/s00023-021-01135-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01819.TelescopicTraces

/-!
# General Telescopic Reconstruction and Deift's Theorem

This module formalizes Section 2.1 of Maciążek–Smilansky
(`arXiv:2106.01819v3`), excluding Remark 4 and the `3 × 3` example (formalized in
`LeiteTomei.lean` and `ThreeByThreeExample.lean`):

1. **Regular matrices and Deift's theorem (Definition 2, Remark 3, Theorem 3)**:
   paper formulation of regularity (`Matrix.IsLeadingRegular`), separability and disjointness
   equivalences, Cauchy interlacing (Eq. (6)), and Deift's theorem (Theorem 3) showing that
   regular matrices are open, dense, and of full Lebesgue/Haar measure among real symmetric
   matrices.
2. **One-step inductive lemma and secular equations (Lemma 5)**:
   rank-two perturbation (Eq. (7)), auxiliary eigenbasis extension, expansion
   equations (Eqs. (8)–(13)), Eq. (15), repaired Eq. (16), consistency Eq. (17),
   repaired Gow inverse Eq. (18), and existence and uniqueness of the bordered step
   `(a^{(n)}, h, v^{(n+1)})`.
3. **Global telescopic reconstruction (Theorem 4)**:
   uniqueness `isLeadingRegular_eq_of_leadingEigenvaluesInc_eq_of_leadingSignIndicators_eq`
   and coherent constructive realization `reconstructFromSpectra` for any strictly interlacing
   spectral pyramid and orthant sign choices `{±1}`.

## Main declarations

* `isLeadingRegular_iff_paper`, `deift_regular_generic`,
  `isHermitian_leadingEigenvalues_interlacing`
* `isHermitian_leadingBorder_rank_two_decomp`,
  `xiSq_eq_cauchyInv_and_nodal`,
  `repaired_eigenvector_last_sq_eq`,
  `repaired_cauchyInv_derivative_eq`,
  `lemma_step_existsUnique`
* `isLeadingRegular_eq_of_leadingEigenvaluesInc_eq_of_leadingSignIndicators_eq`,
  `reconstructFromSpectra`,
  `reconstructFromSpectra_isLeadingRegular`,
  `reconstructFromSpectra_eigenvaluesInc`,
  `reconstructFromSpectra_leadingSignIndicators`,
  `eq_reconstructFromSpectra`

## Source correspondence

* `Inversion.tex` (`arXiv:2106.01819v3`):
  - Definition 2 and Theorem 3 (Deift, p. 5): Section 1.
  - Eq. (6) and Lemma 5 (`\label{lemma:step}`, Eqs. (7)–(18)): Section 2.
  - Theorem 4: Section 3.

## Formalization notes

* Eq. (16): the denominator product runs over `1 ≤ r ≤ n + 1`,
  `r ≠ k` rather than stopping at `n`.
* Eq. (18): the linear denominator factor in `(C⁻¹)_{r,k}` is `λ_r^{(n)} - λ_k^{(n+1)}` rather
  than `λ_r^{(n+1)} - λ_k^{(n)}`.
-/

public section

open scoped BigOperators
open Finset MeasureTheory Polynomial

namespace Papers.arxiv_2106_01819

open Matrix

/-! ### 1. Definition 2 (Regular Matrices), Deift's Theorem, and Interlacing -/

section RegularAndDeift

/-- **Definition 2**: a real symmetric matrix `A` is regular iff every
leading principal minor `A^{(n)}` has simple eigenvalues (`StrictMono eigenvaluesInc` /
separable characteristic polynomial) and consecutive leading spectra `σ^{(n)}` and `σ^{(n+1)}`
are disjoint. -/
theorem isLeadingRegular_iff_paper {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) :
    A.IsLeadingRegular ↔
      (∀ (n : ℕ) (hn : n ≤ N),
        StrictMono (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc ∧
          (A.leadingPrincipalSubmatrix hn).charpoly.Separable) ∧
      (∀ (n : ℕ) (hn : n + 1 ≤ N),
        Disjoint
          (Set.range (hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)).eigenvaluesInc)
          (Set.range (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc)) := by
  refine ⟨fun hreg ↦ ⟨fun n hn ↦ ⟨hreg.strictMono_eigenvaluesInc hA hn, ?_⟩,
      fun n hn ↦ hreg.disjoint_eigenvaluesInc hA hn⟩, fun ⟨_, hdisj⟩ ↦ ?_⟩
  · exact (hA.leadingPrincipalSubmatrix hn).separable_charpoly_iff_strictMono_eigenvaluesInc.mpr
      (hreg.strictMono_eigenvaluesInc hA hn)
  · exact (isLeadingRegular_iff_disjoint hA).mpr hdisj

/-- **Theorem 3 (Deift's theorem, p. 5)**: the set of regular real `N × N` symmetric matrices is
open, dense, and of full measure (its complement has measure zero for every additive Haar measure,
Frobenius `volume`, and `TauCeti.symmetricLebesgue N`). -/
theorem deift_regular_generic (N : ℕ) :
    IsOpen {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
        (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} ∧
      Dense {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
        (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} ∧
      (∀ (ν : Measure (selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ)))
        [ν.IsAddHaarMeasure],
        ν {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
          ¬ (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0) ∧
      TauCeti.symmetricLebesgue N {A : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) |
        ¬ (A : Matrix (Fin N) (Fin N) ℝ).IsLeadingRegular} = 0 :=
  ⟨isOpen_isLeadingRegular N, dense_isLeadingRegular N,
    fun ν _ ↦ addHaar_not_isLeadingRegular_eq_zero ν,
    Matrix.symmetricLebesgue_not_isLeadingRegular_eq_zero N⟩

/-- **Cauchy interlacing (`\label{interlace}`, Eq. (6))**: for any real symmetric matrix `A` and
`n + 1 ≤ N`, the ascending eigenvalues of `A^{(n)}` weakly interlace those of `A^{(n+1)}`. -/
theorem isHermitian_leadingEigenvalues_interlacing {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) (i : Fin n) :
    let hAn := hA.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)
    let hAn1 := hA.leadingPrincipalSubmatrix hn
    hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm i.castSucc) ≤
        hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) ∧
      hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin n).symm i) ≤
        hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (n + 1)).symm i.succ) := by
  have hinter := hA.stepInterlaces_leadingPrincipalSubmatrix hn
  have h2 := hinter.2 (Fin.cast (Fintype.card_fin n).symm i)
  have hc1 : Fin.cast hinter.card_succ_eq (Fin.cast (Fintype.card_fin n).symm i).castSucc =
      Fin.cast (Fintype.card_fin (n + 1)).symm i.castSucc := Fin.ext (by simp)
  have hc2 : Fin.cast hinter.card_succ_eq (Fin.cast (Fintype.card_fin n).symm i).succ =
      Fin.cast (Fintype.card_fin (n + 1)).symm i.succ := Fin.ext (by simp)
  rw [hc1, hc2] at h2
  exact h2

end RegularAndDeift

/-! ### 2. Lemma 5: One-Step Border Reconstruction and Secular Equations -/

section OneStepLemma

/-- Equation (`\label{rank 2 pert}`, Eq. (7)): rank-two border perturbation decomposition of
`A^{(n+1)}` relative to `tilde A^{(n+1)} = symBorderMatrix A^{(n)} 0 h`. -/
theorem isHermitian_leadingBorder_rank_two_decomp {N n : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hn : n + 1 ≤ N) :
    A.leadingPrincipalSubmatrix hn =
      symBorderMatrix (A.leadingPrincipalSubmatrix (Nat.le_of_succ_le hn)) 0 (A ⟨n, hn⟩ ⟨n,
        hn⟩) +
        vecMulVec (Pi.single (Fin.last n) (1 : ℝ)) (arrowVec (leadingBorderVec A hn)) +
        vecMulVec (arrowVec (leadingBorderVec A hn)) (Pi.single (Fin.last n) (1 : ℝ)) := by
  rw [isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hA hn]
  exact symBorderMatrix_eq_symBorderMatrix_zero_add _ _ _

/-- Auxiliary eigenbasis extension (`tilde v^{(n+1)}`, p. 6): extending an orthonormal eigenbasis
`b` of `A` by zero-padding and `e_{n+1}` yields an orthonormal eigenbasis of
`symBorderMatrix A 0 h` with eigenvalues `lam r` and `h`. -/
theorem tildeEigenbasis_props {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (h : ℝ) :
    let tildeV : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
      Fin.snoc (fun r ↦ WithLp.toLp 2 (arrowVec ⇑(b r)))
        (WithLp.toLp 2 (Pi.single (Fin.last n) (1 : ℝ)))
    Orthonormal ℝ tildeV ∧
      (⊤ ≤ Submodule.span ℝ (Set.range tildeV)) ∧
      (∀ r : Fin n, symBorderMatrix A 0 h *ᵥ ⇑(tildeV r.castSucc) =
        lam r • ⇑(tildeV r.castSucc)) ∧
      symBorderMatrix A 0 h *ᵥ ⇑(tildeV (Fin.last n)) = h • ⇑(tildeV (Fin.last n)) := by
  let tildeV : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) :=
    Fin.snoc (fun r ↦ WithLp.toLp 2 (arrowVec ⇑(b r)))
      (WithLp.toLp 2 (Pi.single (Fin.last n) (1 : ℝ)))
  have horth_b : ∀ i j : Fin n, (⇑(b i) : Fin n → ℝ) ⬝ᵥ ⇑(b j) = if i = j then 1 else 0 := by
    intro i j
    rw [← star_trivial ⇑(b j), ← EuclideanSpace.inner_eq_star_dotProduct, real_inner_comm]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  have hv_orth : Orthonormal ℝ tildeV := orthonormal_iff_ite.mpr fun j k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    induction j using Fin.lastCases <;> induction k using Fin.lastCases
    · simp [tildeV]
    · rename_i k'
      simp [tildeV, arrowVec_def, (Fin.castSucc_lt_last k').ne']
    · rename_i j'
      simp [tildeV, arrowVec_def]
    · rename_i j' k'
      simp only [tildeV, Fin.snoc_castSucc, arrowVec_def, dotProduct_snoc_snoc, mul_zero,
        add_zero, Fin.castSucc_inj]
      exact horth_b j' k'
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range tildeV) :=
    (Submodule.eq_top_of_finrank_eq (by
      rw [finrank_span_eq_card hv_orth.linearIndependent, Fintype.card_fin,
        finrank_euclideanSpace_fin])).ge
  refine ⟨hv_orth, hspan, fun r ↦ ?_, ?_⟩
  · ext i
    have h1 : symBorderMatrix A 0 h *ᵥ arrowVec ⇑(b r) = Fin.snoc (A *ᵥ ⇑(b r)) 0 := by
      rw [arrowVec_def, symBorderMatrix_mulVec, zero_smul, add_zero, zero_dotProduct, mul_zero,
        add_zero]
    have htr : ⇑(tildeV r.castSucc) = arrowVec ⇑(b r) := by simp [tildeV]
    rw [htr, h1, hb r, ← arrowVec_def, ← arrowVec_smul]
  · have he : (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) = Fin.snoc 0 1 := by
      ext i
      induction i using Fin.lastCases with
      | last => simp
      | cast i' => simp [(Fin.castSucc_lt_last i').ne]
    have htl : ⇑(tildeV (Fin.last n)) = Pi.single (Fin.last n) (1 : ℝ) := by simp [tildeV]
    rw [htl, he, symBorderMatrix_mulVec, dotProduct_zero, zero_add, mulVec_zero, zero_add,
      mul_one]
    ext i
    induction i using Fin.lastCases <;> simp

/-- Equation (`\label{expand}`, Eq. (8)): expansion of any vector `w : Fin (n + 1) → ℝ` in the
auxiliary orthonormal basis `tilde v^{(n+1)}`. -/
theorem eigenvector_expand_tilde {n : ℕ}
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (w : Fin (n + 1) → ℝ) :
    w = w (Fin.last n) • Pi.single (Fin.last n) (1 : ℝ) +
      ∑ r : Fin n, (Fin.init w ⬝ᵥ ⇑(b r)) • arrowVec ⇑(b r) := by
  let x : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Fin.init w)
  have hsum : ∑ r : Fin n, inner ℝ (b r) x • b r = x := b.sum_repr' x
  have hrepr : ∀ r : Fin n, inner ℝ (b r) x = Fin.init w ⬝ᵥ ⇑(b r) := fun r ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hinit : ∑ r : Fin n, (Fin.init w ⬝ᵥ ⇑(b r)) • (⇑(b r) : Fin n → ℝ) = Fin.init w := by
    have hlp := congrArg WithLp.ofLp hsum
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul] at hlp
    exact (Finset.sum_congr rfl fun r _ ↦ by rw [hrepr r]).trans hlp
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp [Finset.sum_apply, arrowVec_last]
  | cast j =>
    have hp : (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) j.castSucc = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne _
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hp, mul_zero, zero_add, Finset.sum_apply,
      arrowVec_castSucc]
    have hj := congrFun hinit j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
    exact hj.symm

/-- Equations (`\label{rnp1}`,
Eqs. (10)–(13)): eigenvector projection identities and secular equation for a bordered matrix. -/
theorem symBorderMatrix_proj_and_secular {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (a : Fin n → ℝ) (h μ : ℝ)
    {w : Fin (n + 1) → ℝ} (hw_ne : w ≠ 0) (hw : symBorderMatrix A a h *ᵥ w = μ • w)
    (hdisj : ∀ r, μ ≠ lam r) :
    ((μ - h) * w (Fin.last n) = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) * (Fin.init w ⬝ᵥ ⇑(b r))) ∧
      (∀ r : Fin n, (μ - lam r) * (Fin.init w ⬝ᵥ ⇑(b r)) = w (Fin.last n) * (a ⬝ᵥ ⇑(b r))) ∧
      (∀ r : Fin n, Fin.init w ⬝ᵥ ⇑(b r) = ((a ⬝ᵥ ⇑(b r)) / (μ - lam r)) * w (Fin.last n)) ∧
      (μ - h = ∑ r : Fin n, (a ⬝ᵥ ⇑(b r)) ^ 2 / (μ - lam r)) := by
  have hsec := symBorderMatrix_secular_eq hA hb a h μ hw_ne hw hdisj
  exact ⟨symBorderMatrix_eigenvector_proj_last a h μ hw,
    fun r ↦ symBorderMatrix_eigenvector_proj_init hA hb a h μ hw r, hsec.1, hsec.2.1⟩

/-- Equation (`\label{xi-equation}`, Eq. (15)): both the Cauchy inverse solution and the nodal
ratio formula for `(ξ_r^{(n)})^2 = (a ⬝ᵥ v^{(n)}(r))^2`. -/
theorem xiSq_eq_cauchyInv_and_nodal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) (hlam : Function.Injective lam)
    {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (heig : ∀ k, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu k • v)
    (r : Fin n) :
    (a ⬝ᵥ ⇑(b r)) ^ 2 =
        ∑ k : Fin n, (cauchySubMatrix (Fin.init mu) lam)⁻¹ r k * (mu k.castSucc - h) ∧
      (a ⬝ᵥ ⇑(b r)) ^ 2 = -(nodalProd mu (lam r) / nodalEraseProd lam r (lam r)) := by
  have hsec : ∀ k, mu k - h = ∑ j : Fin n, (a ⬝ᵥ ⇑(b j)) ^ 2 / (mu k - lam j) := fun k ↦ by
    obtain ⟨v, hv_ne, hv_eq⟩ := heig k
    exact (symBorderMatrix_secular_eq hA hb a h (mu k) hv_ne hv_eq (hdisj k)).2.1
  have hnod := secular_sq_coeff_eq_neg_nodalProd hlam hmu hdisj hsec r
  have hh : h = (∑ k : Fin n, Fin.init mu k + mu (Fin.last n)) - ∑ j : Fin n, lam j := by
    rw [sum_secular_eq hmu hdisj hsec, Fin.sum_univ_castSucc]
    rfl
  have hx : Function.Injective (Fin.init mu) := fun i j hij ↦ Fin.castSucc_injective n (hmu hij)
  have hxy : ∀ i j, Fin.init mu i - lam j ≠ 0 := fun i j ↦ sub_ne_zero.mpr (hdisj i.castSucc j)
  have hsum := sum_inv_cauchySubMatrix_row_mul_sub_succ hx hlam hxy r (mu (Fin.last n))
  simp only [← hh] at hsum
  have hprod :
      (lam r - mu (Fin.last n)) * nodalProd (Fin.init mu) (lam r) = nodalProd mu (lam r) := by
    rw [nodalProd_def, nodalProd_def, Fin.prod_univ_castSucc, mul_comm]
    rfl
  rw [hprod] at hsum
  exact ⟨hnod.trans hsum.symm, hnod⟩

/-- Equation (`\label{eigenvalue-eigenvector}`, repaired Eq. (16)): squared final coordinate
`|b_{k, n+1}|^2` with denominator product over all `r ≠ k` in `Fin (n + 1)`. -/
theorem repaired_eigenvector_last_sq_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    {b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))} {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {a : Fin n → ℝ} {h : ℝ} {mu : Fin (n + 1) → ℝ}
    (hmu : Function.Injective mu) (hdisj : ∀ j r, mu j ≠ lam r)
    (heig : ∀ j, ∃ v : Fin (n + 1) → ℝ, v ≠ 0 ∧ symBorderMatrix A a h *ᵥ v = mu j • v)
    {k : Fin (n + 1)} {w : Fin (n + 1) → ℝ} (hw_norm : w ⬝ᵥ w = 1)
    (hw : symBorderMatrix A a h *ᵥ w = mu k • w) :
    w (Fin.last n) ^ 2 =
      (∏ r : Fin n, (mu k - lam r)) / ∏ r ∈ Finset.univ.erase k, (mu k - mu r) :=
  symBorderMatrix_eigenvector_last_sq_eq hA hb hmu hdisj heig hw_norm hw

/-- Equation (`\label{consistent}`, Eq. (17)): consistency of the `(n + 1)`-st secular equation
with the Cauchy inverse solution of the first `n` equations. -/
theorem secular_last_consistency {n : ℕ} {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hlam : Function.Injective lam) (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r) :
    let h := ∑ k : Fin (n + 1), mu k - ∑ r : Fin n, lam r
    mu (Fin.last n) - h =
      ∑ r : Fin n, ∑ k : Fin n,
        (mu (Fin.last n) - lam r)⁻¹ *
          (cauchySubMatrix (Fin.init mu) lam)⁻¹ r k * (mu k.castSucc - h) := by
  have hx : Function.Injective (Fin.init mu) := fun i j hij ↦ Fin.castSucc_injective n (hmu hij)
  have hxy : ∀ i j, Fin.init mu i - lam j ≠ 0 := fun i j ↦ sub_ne_zero.mpr (hdisj i.castSucc j)
  have hcons := sum_sum_inv_cauchySubMatrix_consistency hx hlam hxy
    (fun r ↦ sub_ne_zero.mpr (hdisj (Fin.last n) r))
  have hh : (∑ k : Fin n, Fin.init mu k + mu (Fin.last n)) - ∑ r : Fin n, lam r =
      ∑ k : Fin (n + 1), mu k - ∑ r : Fin n, lam r := by
    rw [Fin.sum_univ_castSucc]
    rfl
  dsimp only at hcons ⊢
  rw [← hh]
  exact hcons.symm

/-- Repaired Eq. (18): Gow's explicit derivative inverse formula for `C_{k, r} = (μ_k - λ_r)⁻¹`
with linear denominator factor `λ_r - μ_k` (rather than `μ_r - λ_k`). -/
theorem repaired_cauchyInv_derivative_eq {n : ℕ} {lam : Fin n → ℝ} {mu : Fin (n + 1) → ℝ}
    (hlam : Function.Injective lam) (hmu : Function.Injective mu) (hdisj : ∀ k r, mu k ≠ lam r)
    (r k : Fin n) :
    let p := nodalPoly (Fin.init mu)
    let q := nodalPoly lam
    (cauchySubMatrix (Fin.init mu) lam)⁻¹ r k =
      (p.eval (lam r) * q.eval (mu k.castSucc)) /
        ((lam r - mu k.castSucc) * p.derivative.eval (mu k.castSucc) *
          q.derivative.eval (lam r)) := by
  dsimp only
  have hinv := inv_cauchySubMatrix_apply_eq_derivative
    (x := Fin.init mu) (y := lam)
    (fun i j hij ↦ Fin.castSucc_injective n (hmu hij)) hlam
    (fun i j ↦ sub_ne_zero.mpr (hdisj i.castSucc j)) r k
  rw [hinv]
  change _ = _
  have hc : Fin.init mu k = mu k.castSucc := rfl
  rw [← hc]
  ring

/-- **Lemma 5**: given a real symmetric `n × n` matrix `A`, orthonormal
eigenbasis `b`, strictly increasing eigenvalues `lam`, a strictly interlacing target spectrum
`mu : Fin (n + 1) → ℝ`, and orthant sign indicators `s : Fin n → ℝ` (`s r ^ 2 = 1`), there exists
a unique triple `(a, h, wb)` realizing `symBorderMatrix A a h` with eigenvalues `mu`, orthant signs
`s`, and canonical positive-last orthonormal eigenbasis `wb`. -/
theorem lemma_step_existsUnique {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) {lam : Fin n → ℝ}
    (hb : ∀ r, A *ᵥ ⇑(b r) = lam r • ⇑(b r)) {mu : Fin (n + 1) → ℝ}
    (hlam : StrictMono lam) (hmu : StrictMono mu)
    (hinter : ∀ i : Fin n, mu i.castSucc < lam i ∧ lam i < mu i.succ)
    {s : Fin n → ℝ} (hs : ∀ r, s r ^ 2 = 1) :
    ∃! p : (Fin n → ℝ) × ℝ × OrthonormalBasis (Fin (n + 1)) ℝ (EuclideanSpace ℝ (Fin (n + 1))),
      ∃ hM : (symBorderMatrix A p.1 p.2.1).IsHermitian,
        (∀ k : Fin (Fintype.card (Fin (n + 1))),
          hM.eigenvaluesInc k = mu (Fin.cast (Fintype.card_fin (n + 1)) k)) ∧
        (∀ r, 0 ≤ s r * (p.1 ⬝ᵥ ⇑(b r))) ∧
        (∀ k : Fin (n + 1),
          symBorderMatrix A p.1 p.2.1 *ᵥ ⇑(p.2.2 k) = mu k • ⇑(p.2.2 k) ∧
            0 < ⇑(p.2.2 k) (Fin.last n)) := by
  have hex := eigenvaluesInc_symBorderMatrix_borderedOffDiag hA hb hlam hmu hinter hs
  obtain ⟨wb, hwb⟩ := hex.2
  have hM : (symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu)).IsHermitian :=
    (isHermitian_symBorderMatrix_iff_of_trivialStar _ _ _).mpr hA
  have hdisj : ∀ k r, mu k ≠ lam r := by
    intro k r hEq
    rcases le_or_gt k.1 r.1 with hle | hgt
    · exact ((hmu.monotone (show k ≤ r.castSucc from hle)).trans_lt (hinter r).1).ne hEq
    · exact ((hinter r).2.trans_le (hmu.monotone (show r.succ ≤ k from hgt))).ne' hEq
  refine ⟨(borderedOffDiag b lam mu s, borderedDiag lam mu, wb),
    ⟨hM, hex.1, fun r ↦ ?_, fun k ↦ ⟨(hwb k).2.1, (hwb k).2.2⟩⟩, ?_⟩
  · rw [borderedOffDiag_dotProduct, ← mul_assoc, ← sq, hs r, one_mul]
    exact Real.sqrt_nonneg _
  · rintro ⟨a', h', wb'⟩ ⟨hM', heig', hsgn', hwb'⟩
    obtain ⟨hh_eq, ha_eq, -⟩ := eq_symBorderMatrix_of_eigenvaluesInc_eq hA hb hlam.injective
      hmu.injective hdisj hs hM' heig' hsgn'
    subst ha_eq
    subst hh_eq
    have hwb_uniq := existsUnique_orthonormalBasis_last_pos_of_disjoint hA hb hmu.injective hdisj
      hM hex.1
    have h1 : ∀ k, symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) *ᵥ
        ⇑(wb' k) = mu k • ⇑(wb' k) ∧ 0 < ⇑(wb' k) (Fin.last n) := hwb'
    have h2 : ∀ k, symBorderMatrix A (borderedOffDiag b lam mu s) (borderedDiag lam mu) *ᵥ
        ⇑(wb k) = mu k • ⇑(wb k) ∧ 0 < ⇑(wb k) (Fin.last n) :=
      fun k ↦ ⟨(hwb k).2.1, (hwb k).2.2⟩
    have hwb_eq : wb' = wb := hwb_uniq.unique h1 h2
    subst hwb_eq
    rfl

end OneStepLemma

/-! ### 3. Theorem 4: Global Uniqueness and Constructive Telescopic Reconstruction -/

section GlobalMain

private lemma leadingEigenbasisPosLast_cast {N n m : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) (hn : n ≤ N) (hm : m ≤ N) (h : n = m) :
    ∀ k : Fin n,
      ⇑(leadingEigenbasisPosLast hreg n hn k) =
        fun i : Fin n ↦ ⇑(leadingEigenbasisPosLast hreg m hm (Fin.cast h k)) (Fin.cast h i) := by
  subst h
  intro k
  rfl

/-- **Theorem 4 (`\label{thm:main}`, uniqueness)**: two leading regular `N × N` real symmetric
matrices having identical leading principal spectra `σ^{(n)}` (`n ≤ N`) and identical canonical
sign indicators `leadingSignIndicators` (`n + 1 ≤ N`) are equal. -/
theorem isLeadingRegular_eq_of_leadingEigenvaluesInc_eq_of_leadingSignIndicators_eq {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℝ} (hregA : A.IsLeadingRegular) (hregB : B.IsLeadingRegular)
    (hspec : ∀ (n : ℕ) (hn : n ≤ N),
      (hregA.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc =
        (hregB.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc)
    (hsgn : ∀ (n : ℕ) (hn : n + 1 ≤ N),
      leadingSignIndicators hregA hn = leadingSignIndicators hregB hn) :
    A = B := by
  have hind : ∀ (n : ℕ) (hn : n ≤ N),
      A.leadingPrincipalSubmatrix hn = B.leadingPrincipalSubmatrix hn ∧
        leadingEigenbasisPosLast hregA n hn = leadingEigenbasisPosLast hregB n hn := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine ⟨Subsingleton.elim _ _, ?_⟩
      apply DFunLike.coe_injective
      funext i
      exact Fin.elim0 i
    | succ k ih =>
      intro hk
      have hk0 : k ≤ N := Nat.le_of_succ_le hk
      obtain ⟨hsub_prev, hb_prev⟩ := ih hk0
      have hAn : (A.leadingPrincipalSubmatrix hk0).IsHermitian :=
        hregA.isHermitian.leadingPrincipalSubmatrix hk0
      let b := leadingEigenbasisPosLast hregA k hk0
      let lam : Fin k → ℝ := fun r ↦ hAn.eigenvaluesInc (Fin.cast (Fintype.card_fin k).symm r)
      have hb : ∀ r, A.leadingPrincipalSubmatrix hk0 *ᵥ ⇑(b r) = lam r • ⇑(b r) :=
        leadingEigenbasisPosLast_mulVec hregA hk0
      have hlam : Function.Injective lam :=
        (isLeadingRegular_strictMono_eigenvaluesInc_fin hregA hk0).injective
      let hAn1 := hregA.isHermitian.leadingPrincipalSubmatrix hk
      let mu : Fin (k + 1) → ℝ :=
        fun j ↦ hAn1.eigenvaluesInc (Fin.cast (Fintype.card_fin (k + 1)).symm j)
      have hmu : Function.Injective mu :=
        (isLeadingRegular_strictMono_eigenvaluesInc_fin hregA hk).injective
      have hdisj : ∀ j r, mu j ≠ lam r := fun j r heq ↦
        hregA.ne_eigenvaluesInc hregA.isHermitian hk
          (Fin.cast (Fintype.card_fin k).symm r)
          (Fin.cast (Fintype.card_fin (k + 1)).symm j) heq.symm
      let s := leadingSignIndicators hregA hk
      have hs : ∀ r, s r ^ 2 = 1 := leadingSignIndicators_sq hregA hk
      have hborderA :=
        isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hregA.isHermitian hk
      have hborderB :=
        isHermitian_leadingPrincipalSubmatrix_succ_eq_symBorderMatrix hregB.isHermitian hk
      have hB_sub : B.leadingPrincipalSubmatrix hk =
          symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec B hk)
            (B ⟨k, hk⟩ ⟨k, hk⟩) := by
        rw [hborderB, hsub_prev]
      have hMB :
          (symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec B hk)
            (B ⟨k, hk⟩ ⟨k, hk⟩)).IsHermitian :=
        hB_sub ▸ hregB.isHermitian.leadingPrincipalSubmatrix hk
      have heigB : ∀ j : Fin (Fintype.card (Fin (k + 1))),
          hMB.eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (k + 1)) j) := fun j ↦ by
        have hcongr := IsHermitian.eigenvaluesInc_congr hB_sub.symm hMB
          (hregB.isHermitian.leadingPrincipalSubmatrix hk)
        rw [hcongr, ← hspec (k + 1) hk]
        rfl
      have heigA : ∀ j : Fin (Fintype.card (Fin (k + 1))),
          (hborderA ▸ hAn1).eigenvaluesInc j = mu (Fin.cast (Fintype.card_fin (k + 1)) j) :=
        fun j ↦ by
          have hcongr := IsHermitian.eigenvaluesInc_congr hborderA hAn1 (hborderA ▸ hAn1)
          rw [← hcongr]
          rfl
      have hsgnA : ∀ r, 0 ≤ s r * (leadingBorderVec A hk ⬝ᵥ ⇑(b r)) :=
        leadingSignIndicators_mul_dotProduct_nonneg hregA hk
      have hsgnB : ∀ r, 0 ≤ s r * (leadingBorderVec B hk ⬝ᵥ ⇑(b r)) := fun r ↦ by
        have heqs := congrFun (hsgn k hk) r
        dsimp only [s]
        rw [heqs, leadingSignIndicators_apply]
        dsimp only [b]
        rw [hb_prev]
        exact signInd_mul_nonneg _
      have heqA := eq_symBorderMatrix_of_eigenvaluesInc_eq hAn hb hlam hmu hdisj hs
        (hborderA ▸ hAn1) heigA hsgnA
      have heqB := eq_symBorderMatrix_of_eigenvaluesInc_eq hAn hb hlam hmu hdisj hs
        hMB heigB hsgnB
      have hsub_eq : A.leadingPrincipalSubmatrix hk = B.leadingPrincipalSubmatrix hk := by
        calc A.leadingPrincipalSubmatrix hk
            = symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec A hk)
                (A ⟨k, hk⟩ ⟨k, hk⟩) := hborderA
          _ = symBorderMatrix (A.leadingPrincipalSubmatrix hk0)
                (borderedOffDiag b lam mu s) (borderedDiag lam mu) := heqA.2.2
          _ = symBorderMatrix (A.leadingPrincipalSubmatrix hk0) (leadingBorderVec B hk)
                (B ⟨k, hk⟩ ⟨k, hk⟩) := heqB.2.2.symm
          _ = B.leadingPrincipalSubmatrix hk := hB_sub.symm
      refine ⟨hsub_eq, ?_⟩
      refine (leadingEigenbasisPosLast_unique hregA hk (leadingEigenbasisPosLast hregB (k + 1) hk)
        (fun i ↦ ?_) (fun i ↦ leadingEigenbasisPosLast_last_pos hregB hk i)).symm
      have hcongr := IsHermitian.eigenvaluesInc_congr hsub_eq
        (hregA.isHermitian.leadingPrincipalSubmatrix hk)
        (hregB.isHermitian.leadingPrincipalSubmatrix hk)
      conv_lhs => rw [hsub_eq]
      rw [leadingEigenbasisPosLast_mulVec hregB hk i, ← hcongr]
  have htop := (hind N le_rfl).1
  rwa [leadingPrincipalSubmatrix_self, leadingPrincipalSubmatrix_self] at htop

private noncomputable def reconstructPairAux {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1) :
    (n : ℕ) → ∀ hn : n ≤ N,
      { p : Matrix (Fin n) (Fin n) ℝ × OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) //
        ∃ hM : p.1.IsHermitian,
          (∀ k : Fin (Fintype.card (Fin n)),
            hM.eigenvaluesInc k = σ n hn (Fin.cast (Fintype.card_fin n) k)) ∧
          (∀ r : Fin n, p.1 *ᵥ ⇑(p.2 r) = σ n hn r • ⇑(p.2 r)) ∧
          (∀ (hn0 : 0 < n) (r : Fin n), 0 < ⇑(p.2 r) ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩) }
  | 0 => fun _ ↦
    ⟨(0, EuclideanSpace.basisFun (Fin 0) ℝ), isHermitian_zero,
      fun k ↦ Fin.elim0 (Fin.cast (Fintype.card_fin 0) k),
      fun r ↦ Fin.elim0 r, fun hn0 _ ↦ by omega⟩
  | k + 1 => fun hk ↦ by
    let hk0 : k ≤ N := Nat.le_of_succ_le hk
    let prev := reconstructPairAux σ hmono hinter s hs k hk0
    let A := prev.1.1
    let b := prev.1.2
    let hA := prev.2.1
    let hb := prev.2.2.2.1
    let a := borderedOffDiag b (σ k hk0) (σ (k + 1) hk) (s k hk)
    let h := borderedDiag (σ k hk0) (σ (k + 1) hk)
    let M := symBorderMatrix A a h
    have hres := eigenvaluesInc_symBorderMatrix_borderedOffDiag hA hb (hmono k hk0) (hmono (k +
      1) hk)
      (hinter k hk) (hs k hk)
    let wb := Classical.choose hres.2
    have hwb := Classical.choose_spec hres.2
    exact ⟨(M, wb), (isHermitian_symBorderMatrix_iff_of_trivialStar A a h).mpr hA,
      hres.1, fun r ↦ (hwb r).2.1, fun _ r ↦ (hwb r).2.2⟩

/-- **Theorem 4 (`\label{thm:main}`, constructive realization)**: given any strictly interlacing
spectral pyramid `σ` and sign indicators `s ∈ {±1}`, inductively construct the `N × N` real
symmetric matrix `A` realizing `{σ^{(n)}}` and `{s^{(n)}}`. -/
noncomputable def reconstructFromSpectra {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1) :
    Matrix (Fin N) (Fin N) ℝ :=
  (reconstructPairAux σ hmono hinter s hs N le_rfl).1.1

private lemma reconstructPairAux_leadingPrincipalSubmatrix {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1) :
    ∀ {m n : ℕ} (hm : m ≤ n) (hn : n ≤ N),
      (reconstructPairAux σ hmono hinter s hs n hn).1.1.leadingPrincipalSubmatrix hm =
        (reconstructPairAux σ hmono hinter s hs m (hm.trans hn)).1.1 := by
  intro m n hm hn
  induction n generalizing m with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp hm
    subst hm0
    exact leadingPrincipalSubmatrix_self _ _
  | succ k ih =>
    rcases eq_or_lt_of_le hm with rfl | hlt
    · exact leadingPrincipalSubmatrix_self _ _
    · have hmk : m ≤ k := Nat.lt_succ_iff.mp hlt
      have hstep :
          (reconstructPairAux σ hmono hinter s hs (k + 1) hn).1.1.leadingPrincipalSubmatrix
            (Nat.le_succ k) =
            (reconstructPairAux σ hmono hinter s hs k (Nat.le_of_succ_le hn)).1.1 :=
        leadingPrincipalSubmatrix_symBorderMatrix _ _ _
      have hcomp :
          (reconstructPairAux σ hmono hinter s hs (k + 1) hn).1.1.leadingPrincipalSubmatrix hm =
            ((reconstructPairAux σ hmono hinter s hs (k + 1) hn).1.1.leadingPrincipalSubmatrix
              (Nat.le_succ k)).leadingPrincipalSubmatrix hmk := rfl
      rw [hcomp, hstep]
      exact ih hmk (Nat.le_of_succ_le hn)

/-- `reconstructFromSpectra σ hmono hinter s hs` is `IsLeadingRegular` and realizes every leading
spectrum `σ n hn`. -/
theorem reconstructFromSpectra_isLeadingRegular_and_eigenvaluesInc {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1) :
    ∃ hreg : (reconstructFromSpectra σ hmono hinter s hs).IsLeadingRegular,
      ∀ (n : ℕ) (hn : n ≤ N) (k : Fin (Fintype.card (Fin n))),
        (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc k =
          σ n hn (Fin.cast (Fintype.card_fin n) k) := by
  have hA : (reconstructFromSpectra σ hmono hinter s hs).IsHermitian :=
    (reconstructPairAux σ hmono hinter s hs N le_rfl).2.1
  have heig : ∀ (n : ℕ) (hn : n ≤ N) (k : Fin (Fintype.card (Fin n))),
      (hA.leadingPrincipalSubmatrix hn).eigenvaluesInc k =
        σ n hn (Fin.cast (Fintype.card_fin n) k) := fun n hn k ↦ by
    have hsub : (reconstructFromSpectra σ hmono hinter s hs).leadingPrincipalSubmatrix hn =
        (reconstructPairAux σ hmono hinter s hs n hn).1.1 :=
      reconstructPairAux_leadingPrincipalSubmatrix σ hmono hinter s hs hn le_rfl
    have hM := (reconstructPairAux σ hmono hinter s hs n hn).2.1
    have heq := (reconstructPairAux σ hmono hinter s hs n hn).2.2.1 k
    rw [IsHermitian.eigenvaluesInc_congr hsub (hA.leadingPrincipalSubmatrix hn) hM, heq]
  have hreg : (reconstructFromSpectra σ hmono hinter s hs).IsLeadingRegular := by
    rw [isLeadingRegular_iff_disjoint hA]
    intro n hn
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rw [heig n (Nat.le_of_succ_le hn) i, heig (n + 1) hn j] at hj
    let i' : Fin n := Fin.cast (Fintype.card_fin n) i
    let j' : Fin (n + 1) := Fin.cast (Fintype.card_fin (n + 1)) j
    change σ (n + 1) hn j' = σ n (Nat.le_of_succ_le hn) i' at hj
    rcases le_or_gt j'.1 i'.1 with hle | hgt
    · exact ((hmono (n + 1) hn).monotone (show j' ≤ i'.castSucc from hle) |>.trans_lt
        (hinter n hn i').1).ne hj
    · exact ((hinter n hn i').2.trans_le
        ((hmono (n + 1) hn).monotone (show i'.succ ≤ j' from hgt))).ne' hj
  exact ⟨hreg, heig⟩

theorem reconstructFromSpectra_isLeadingRegular {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1) :
    (reconstructFromSpectra σ hmono hinter s hs).IsLeadingRegular :=
  (reconstructFromSpectra_isLeadingRegular_and_eigenvaluesInc σ hmono hinter s hs).1

theorem reconstructFromSpectra_eigenvaluesInc {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1)
    (n : ℕ) (hn : n ≤ N) (k : Fin (Fintype.card (Fin n))) :
    (IsHermitian.leadingPrincipalSubmatrix
      (reconstructFromSpectra_isLeadingRegular σ hmono hinter s hs).isHermitian hn).eigenvaluesInc
        k = σ n hn (Fin.cast (Fintype.card_fin n) k) :=
  (reconstructFromSpectra_isLeadingRegular_and_eigenvaluesInc σ hmono hinter s hs).2 n hn k

/-- `reconstructFromSpectra` recovers the exact prescribed canonical sign indicators `s`. -/
theorem reconstructFromSpectra_leadingSignIndicators {N : ℕ}
    (σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ)
    (hmono : ∀ (n : ℕ) (hn : n ≤ N), StrictMono (σ n hn))
    (hinter : ∀ (n : ℕ) (hn : n + 1 ≤ N) (i : Fin n),
      σ (n + 1) hn i.castSucc < σ n (Nat.le_of_succ_le hn) i ∧
        σ n (Nat.le_of_succ_le hn) i < σ (n + 1) hn i.succ)
    (s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ)
    (hs : ∀ (n : ℕ) (hn : n + 1 ≤ N) (r : Fin n), s n hn r ^ 2 = 1)
    {n : ℕ} (hn : n + 1 ≤ N) :
    leadingSignIndicators (reconstructFromSpectra_isLeadingRegular σ hmono hinter s hs) hn =
      s n hn := by
  let hreg := reconstructFromSpectra_isLeadingRegular σ hmono hinter s hs
  have hb_eq : ∀ (m : ℕ) (hm : m ≤ N),
      (reconstructPairAux σ hmono hinter s hs m hm).1.2 =
        leadingEigenbasisPosLast hreg m hm := by
    intro m hm
    cases m with
    | zero =>
      apply DFunLike.coe_injective
      funext i
      exact Fin.elim0 i
    | succ k =>
      refine leadingEigenbasisPosLast_unique hreg hm _ (fun r ↦ ?_)
        (fun r ↦ (reconstructPairAux σ hmono hinter s hs (k + 1) hm).2.2.2.2 (Nat.succ_pos k) r)
      have hsub : (reconstructFromSpectra σ hmono hinter s hs).leadingPrincipalSubmatrix hm =
          (reconstructPairAux σ hmono hinter s hs (k + 1) hm).1.1 :=
        reconstructPairAux_leadingPrincipalSubmatrix σ hmono hinter s hs hm le_rfl
      have hmul := (reconstructPairAux σ hmono hinter s hs (k + 1) hm).2.2.2.1 r
      have heig := reconstructFromSpectra_eigenvaluesInc σ hmono hinter s hs (k + 1) hm
        (Fin.cast (Fintype.card_fin (k + 1)).symm r)
      have hcast : Fin.cast (Fintype.card_fin (k + 1))
          (Fin.cast (Fintype.card_fin (k + 1)).symm r) = r := by ext; simp
      rw [hcast] at heig
      change (reconstructFromSpectra σ hmono hinter s hs).leadingPrincipalSubmatrix hm *ᵥ
          ⇑((reconstructPairAux σ hmono hinter s hs (k + 1) hm).1.2 r) =
        ((hreg.isHermitian.leadingPrincipalSubmatrix hm).eigenvaluesInc
          (Fin.cast (Fintype.card_fin (k + 1)).symm r)) •
          ⇑((reconstructPairAux σ hmono hinter s hs (k + 1) hm).1.2 r)
      conv_lhs => rw [hsub]
      rw [heig]
      exact hmul
  have hvec_eq : leadingBorderVec (reconstructFromSpectra σ hmono hinter s hs) hn =
      borderedOffDiag ((reconstructPairAux σ hmono hinter s hs n (Nat.le_of_succ_le hn)).1.2)
        (σ n (Nat.le_of_succ_le hn)) (σ (n + 1) hn) (s n hn) := by
    ext i
    have hsub : (reconstructFromSpectra σ hmono hinter s hs).leadingPrincipalSubmatrix hn =
        (reconstructPairAux σ hmono hinter s hs (n + 1) hn).1.1 :=
      reconstructPairAux_leadingPrincipalSubmatrix σ hmono hinter s hs hn le_rfl
    have hi : leadingBorderVec (reconstructFromSpectra σ hmono hinter s hs) hn i =
        (reconstructPairAux σ hmono hinter s hs (n + 1) hn).1.1 i.castSucc (Fin.last n) := by
      have hc := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦
        M i.castSucc (Fin.last n)) hsub
      simpa only [leadingBorderVec_apply, leadingPrincipalSubmatrix_apply] using hc
    rw [hi]
    exact symBorderMatrix_apply_castSucc_last _ _ _ i
  ext r
  rw [leadingSignIndicators_apply, ← hb_eq n (Nat.le_of_succ_le hn), hvec_eq,
    borderedOffDiag_dotProduct]
  have hpos : 0 < Real.sqrt (-(nodalProd (σ (n + 1) hn) (σ n (Nat.le_of_succ_le hn) r) /
      nodalEraseProd (σ n (Nat.le_of_succ_le hn)) r (σ n (Nat.le_of_succ_le hn) r))) :=
    Real.sqrt_pos.mpr (nodalProd_div_nodalEraseProd_neg_pos
      (hmono n (Nat.le_of_succ_le hn)) (hmono (n + 1) hn) (hinter n hn) r)
  rcases sq_eq_one_iff.mp (hs n hn r) with hs1 | hs1 <;> rw [hs1]
  · rw [one_mul, signInd_pos_of_nonneg hpos.le]
  · rw [neg_one_mul, signInd_neg_of_neg (neg_lt_zero.mpr hpos)]

/-- Every leading regular matrix `A` equals `reconstructFromSpectra` applied to its own leading
spectra and canonical sign indicators. -/
theorem eq_reconstructFromSpectra {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hreg : A.IsLeadingRegular) :
    let σ : ∀ (n : ℕ), n ≤ N → Fin n → ℝ := fun n hn k ↦
      (hreg.isHermitian.leadingPrincipalSubmatrix hn).eigenvaluesInc
        (Fin.cast (Fintype.card_fin n).symm k)
    let s : ∀ (n : ℕ), n + 1 ≤ N → Fin n → ℝ := fun _ hn ↦ leadingSignIndicators hreg hn
    A = reconstructFromSpectra σ
      (fun _ hn ↦ isLeadingRegular_strictMono_eigenvaluesInc_fin hreg hn)
      (fun _ hn i ↦ isLeadingRegular_leadingEigenvalues_strictInterlacing hreg hn i)
      s (fun _ hn r ↦ leadingSignIndicators_sq hreg hn r) := by
  dsimp only
  refine isLeadingRegular_eq_of_leadingEigenvaluesInc_eq_of_leadingSignIndicators_eq hreg
    (reconstructFromSpectra_isLeadingRegular _ _ _ _ _) (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · ext k
    rw [reconstructFromSpectra_eigenvaluesInc]
    congr 1
  · exact (reconstructFromSpectra_leadingSignIndicators _ _ _ _ _ hn).symm

end GlobalMain

end Papers.arxiv_2106_01819
