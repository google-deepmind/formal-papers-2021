module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pourya Habib Zadeh, Suvrit Sra,
   "Introducing discrepancy values of matrices with application to bounding norms of
   commutators", arXiv:2111.11855v3, https://arxiv.org/abs/2111.11855v3, DOI:
   https://doi.org/10.1016/j.laa.2022.06.026. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11855.HermitianDiscrepancy
public import Mathlib.Data.Fin.Tuple.Sort

import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Calculation of Discrepancy Values for Collinear-Spectrum and Normal Matrices

Sections 6.0 and 6.1 of *Introducing discrepancy values of matrices with application to bounding
norms of commutators* by Pourya Habib Zadeh and Suvrit Sra (`arXiv:2111.11855v3`).

## Main declarations

* Eigenvalue sorting helper: `isHermitian_eigenvalues₀_eq_of_unitary_diagonal`.
* Section 6.0 (symmetrically collinear normal and real anti-symmetric matrices):
  `discrepancyValues_eq_singularValuesVec_of_symmetric_collinear_eigs` (Proposition 6.1),
  `discrepancyValues_of_real_skewSymm`, `discrepancyValues_commutator_of_real_isSymm`
  (Corollary 6.2).
* Section 6.1 (normal matrices, SOCP, smallest enclosing circle, and geometric median):
  `discrepancyNorm_of_unitary_conj_diagonal`, `discrepancyValues_of_unitary_conj_diagonal`,
  `isLeast_discrepancyNorm_of_unitary_conj_diagonal`, `normalDiscrepancySOCPValSet`,
  `isLeast_normalDiscrepancySOCPValSet`, `smallestEnclosingRadius`,
  `discrepancyValues_zero_eq_smallestEnclosingRadius`,
  `discrepancyValues_one_eq_smallestEnclosingRadius`, `isMinOn_kyFanNorm_n_iff_geometricMedian`.

## Source correspondence

* `computation.tex`:
  Proposition 6.1 (`lines 6-8`), Corollary 6.2 (`\label{coroll:antisymm}`, `lines 9-16`),
  eq. (6.1)--(6.2) (`lines 21-34`), smallest enclosing circle and geometric median (`line 36`,
  Figure 2).
-/

public section
noncomputable section

open scoped Matrix BigOperators ComplexOrder

namespace Papers.arxiv_2111_11855

open Matrix

/-! ### 1. Section 6.0: Symmetrically collinear normal and real anti-symmetric matrices -/

section SymmetricCollinear
variable {n : ℕ}

/-- Descending eigenvalues `eigenvalues₀` of a Hermitian matrix unitarily diagonalized as
`Uᴴ * H * U = diagonal r` coincide with the descending sort `r ∘ Tuple.sortDesc r`. -/
theorem isHermitian_eigenvalues₀_eq_of_unitary_diagonal {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian) {U : unitaryGroup (Fin n) ℂ} {r : Fin n → ℝ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (U : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ (r i : ℂ)) :
    ∀ i : Fin n, hH.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ =
      r (Tuple.sortDesc r i) := by
  let D : Matrix (Fin n) (Fin n) ℂ := diagonal fun i ↦ (r i : ℂ)
  have hchar : H.charpoly = D.charpoly := by
    have hUinv : U.1⁻¹ = U.1ᴴ :=
      Matrix.inv_eq_left_inv (by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U)
    let uU : (Matrix (Fin n) (Fin n) ℂ)ˣ :=
      ⟨U.1, U.1ᴴ, by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U,
        by simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U⟩
    have hc := (Matrix.charpoly_units_conj' uU H).symm
    change H.charpoly = (U.1⁻¹ * H * U.1).charpoly at hc
    rw [hUinv, hdiag] at hc
    exact hc
  have hroots : H.charpoly.roots = Multiset.map (fun x : ℝ ↦ (x : ℂ)) (Finset.univ.val.map r) := by
    rw [hchar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton, Multiset.map_map]
      rfl
    · exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Polynomial.X_sub_C_ne_zero _
  have hre_map : H.charpoly.roots.map RCLike.re = Finset.univ.val.map r := by
    rw [hroots, Multiset.map_map]
    simp [Function.comp_def]
  have hsort_H := hH.sort_roots_charpoly_eq_eigenvalues₀
  rw [hre_map] at hsort_H
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc r
  have hsort_r : (Finset.univ.val.map r).sort (· ≥ ·) = List.ofFn (r ∘ σ) := by
    have hperm : (Finset.univ.val.map r) = (List.ofFn (r ∘ σ) : Multiset ℝ) := by
      have hfin : (Finset.univ.val : Multiset (Fin n)) = (List.finRange n : Multiset (Fin n)) := rfl
      have hbij : (Finset.univ.val.map σ : Multiset (Fin n)) = Finset.univ.val := by simp
      calc (Finset.univ.val : Multiset (Fin n)).map r
          = ((Finset.univ.val.map σ : Multiset (Fin n)).map r) := by rw [hbij]
        _ = (List.finRange n : Multiset (Fin n)).map (r ∘ σ) := by
            rw [hfin, Multiset.map_map]
        _ = ((List.finRange n).map (r ∘ σ) : Multiset ℝ) := by rw [Multiset.map_coe]
        _ = (List.ofFn (r ∘ σ) : Multiset ℝ) := by rw [List.ofFn_eq_map]
    rw [hperm]
    exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _)).eq_of_pairwise'
      (Multiset.pairwise_sort _ _) (Tuple.antitone_sortDesc r).sortedGE_ofFn.pairwise
  have hlist : List.ofFn hH.eigenvalues₀ = List.ofFn (r ∘ σ) :=
    hsort_H.symm.trans hsort_r
  intro i
  have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
  simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Fintype.card_fin] at hget
  exact Option.some.inj hget

private lemma discrepancyValues_eq_singularValuesVec_of_hermitian_symm
    {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hsym : ∀ i : Fin n,
      hH.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩ =
        -hH.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩) :
    discrepancyValues H = singularValuesVec H := by
  let μ : Fin n → ℝ := fun i ↦ hH.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩
  have hμ_anti : Antitone μ := fun i j hij ↦ hH.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hij)
  have hμ_sym (i : Fin n) : μ ⟨n - 1 - (i : ℕ), by omega⟩ = -μ i := hsym i
  have hμ_nonneg (r : Fin n) (hr : (r : ℕ) < n / 2) : 0 ≤ μ r := by
    have hle : μ ⟨n - 1 - (r : ℕ), by omega⟩ ≤ μ r := hμ_anti (Fin.mk_le_mk.mpr (by omega))
    rw [hμ_sym r] at hle; linarith
  have hμ_mid (hodd : n % 2 = 1) : μ ⟨n / 2, by omega⟩ = 0 := by
    have h1 := hμ_sym ⟨n / 2, by omega⟩
    have hidx : (⟨n - 1 - n / 2, by omega⟩ : Fin n) = ⟨n / 2, by omega⟩ := by ext; dsimp; omega
    rw [hidx] at h1; linarith
  have hdisc (i : Fin n) : discrepancyValues H i =
      if h : (i : ℕ) / 2 < n / 2 then μ ⟨(i : ℕ) / 2, by omega⟩ else 0 := by
    rw [discrepancyValues_of_isHermitian hH i]
    split_ifs with h
    · have h1 := hμ_sym ⟨(i : ℕ) / 2, by omega⟩
      change (μ ⟨(i : ℕ) / 2, by omega⟩ - μ ⟨n - 1 - (i : ℕ) / 2, by omega⟩) / 2 = _
      rw [h1]; ring
    · rfl
  let d : Fin n → ℝ := fun i ↦ if (i : ℕ) / 2 < n / 2 then μ ⟨(i : ℕ) / 2, by omega⟩ else 0
  have hd_nonneg (i : Fin n) : 0 ≤ d i := by
    dsimp only [d]; split_ifs with h
    · exact hμ_nonneg ⟨(i : ℕ) / 2, by omega⟩ h
    · exact le_rfl
  have hd_anti : Antitone d := by
    intro i j hij; dsimp only [d]
    have hij' : (i : ℕ) / 2 ≤ (j : ℕ) / 2 := Nat.div_le_div_right (Fin.le_def.mp hij)
    by_cases hi : (i : ℕ) / 2 < n / 2 <;> by_cases hj : (j : ℕ) / 2 < n / 2
    · simp only [hi, hj, ↓reduceIte]
      exact hμ_anti (Fin.mk_le_mk.mpr hij')
    · simp only [hi, hj, ↓reduceIte]
      exact hμ_nonneg ⟨(i : ℕ) / 2, by omega⟩ hi
    · exact absurd (lt_of_le_of_lt hij' hj) hi
    · simp [hi, hj]
  have hspec := hH.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let π₁ : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans e
  let pairPermFun : Fin n → Fin n := fun i ↦
    if h : (i : ℕ) / 2 < n / 2 then
      if (i : ℕ) % 2 = 0 then ⟨(i : ℕ) / 2, by omega⟩
      else ⟨n - 1 - (i : ℕ) / 2, by omega⟩
    else ⟨n / 2, by omega⟩
  let pairPermInv : Fin n → Fin n := fun j ↦
    if h1 : (j : ℕ) < n / 2 then ⟨2 * (j : ℕ), by omega⟩
    else if h2 : n - 1 - (j : ℕ) < n / 2 then ⟨2 * (n - 1 - (j : ℕ)) + 1, by omega⟩
    else ⟨n - 1, by omega⟩
  let τ : Equiv.Perm (Fin n) :=
    { toFun := pairPermFun
      invFun := pairPermInv
      left_inv := fun i ↦ by
        ext; dsimp only [pairPermFun, pairPermInv]
        by_cases h1 : (i : ℕ) / 2 < n / 2
        · simp only [h1, ↓reduceDIte]
          by_cases hp : (i : ℕ) % 2 = 0
          · simp only [hp, ↓reduceIte, h1, ↓reduceDIte]; omega
          · have hlt : ¬ n - 1 - (i : ℕ) / 2 < n / 2 := by omega
            have hlt2 : n - 1 - (n - 1 - (i : ℕ) / 2) < n / 2 := by omega
            simp only [hp, ↓reduceIte, hlt, hlt2, ↓reduceDIte]; omega
        · have hodd : n % 2 = 1 := by omega
          have hnot1 : ¬ n / 2 < n / 2 := Nat.lt_irrefl _
          have hnot2 : ¬ n - 1 - n / 2 < n / 2 := by omega
          simp only [h1, hnot1, hnot2, ↓reduceDIte]; omega
      right_inv := fun j ↦ by
        ext; dsimp only [pairPermFun, pairPermInv]
        by_cases h1 : (j : ℕ) < n / 2
        · have hd : (2 * (j : ℕ)) / 2 < n / 2 := by omega
          have hm : (2 * (j : ℕ)) % 2 = 0 := by omega
          simp only [h1, ↓reduceDIte, hd, hm, ↓reduceIte]; omega
        · by_cases h2 : n - 1 - (j : ℕ) < n / 2
          · have hd : (2 * (n - 1 - (j : ℕ)) + 1) / 2 < n / 2 := by omega
            have hm : ¬ (2 * (n - 1 - (j : ℕ)) + 1) % 2 = 0 := by omega
            simp only [h1, h2, ↓reduceDIte, hd, hm, ↓reduceIte]; omega
          · have hodd : n % 2 = 1 := by omega
            have hd : ¬ (n - 1) / 2 < n / 2 := by omega
            simp only [h1, h2, ↓reduceDIte, hd]; omega }
  let σ : Equiv.Perm (Fin n) := τ.trans π₁.symm
  let P : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ if i = σ j then 1 else 0
  have hP : P ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, P, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [↓reduceIte, star_one, one_mul, σ.injective.eq_iff]
    · intro r _ hr; simp [hr]
    · intro h; exact absurd (Finset.mem_univ _) h
  let S : Matrix (Fin n) (Fin n) ℂ :=
    diagonal fun i : Fin n ↦ if (i : ℕ) / 2 < n / 2 ∧ (i : ℕ) % 2 = 1 then (-1 : ℂ) else 1
  have hS : S ∈ unitaryGroup (Fin n) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
    ext i j; simp only [S, diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_apply,
      Matrix.one_apply, Pi.star_apply]
    split_ifs <;> simp
  have hdiag_fac : diagonal (RCLike.ofReal ∘ hH.eigenvalues) =
      P * diagonal (fun i : Fin n ↦ (d i : ℂ)) * (S * Pᴴ) := by
    ext i j
    have h1 : (P * diagonal (fun r : Fin n ↦ (d r : ℂ))) i (σ.symm i) = (d (σ.symm i) : ℂ) := by
      simp [P, mul_diagonal]
    have h2 (r : Fin n) (hr : r ≠ σ.symm i) :
        (P * diagonal (fun s : Fin n ↦ (d s : ℂ))) i r = 0 := by
      have hne : i ≠ σ r := fun h ↦ hr (by rw [h, Equiv.symm_apply_apply])
      simp [P, mul_diagonal, hne]
    have h3 (r : Fin n) : (S * Pᴴ) r j =
        if j = σ r then (if (r : ℕ) / 2 < n / 2 ∧ (r : ℕ) % 2 = 1 then (-1 : ℂ) else 1)
        else 0 := by
      simp only [S, P, diagonal_mul, conjTranspose_apply, Matrix.of_apply]
      split_ifs <;> simp
    change diagonal (RCLike.ofReal ∘ hH.eigenvalues) i j =
      ∑ r : Fin n, (P * diagonal (fun s : Fin n ↦ (d s : ℂ))) i r * (S * Pᴴ) r j
    rw [Finset.sum_eq_single (σ.symm i) (fun r _ hr ↦ by rw [h2 r hr, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    rw [h1, h3, Equiv.apply_symm_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
      let k : Fin n := σ.symm i
      have hτk : τ k = π₁ i := by simp [σ, k]
      have heig : hH.eigenvalues i = μ (τ k) := by
        rw [hτk]
        simp [Matrix.IsHermitian.eigenvalues, μ, π₁, e]
      rw [heig]
      change ((μ (τ k) : ℝ) : ℂ) =
        (d k : ℂ) * if (k : ℕ) / 2 < n / 2 ∧ (k : ℕ) % 2 = 1 then (-1 : ℂ) else 1
      have hτ_apply : τ k = pairPermFun k := rfl
      rw [hτ_apply]
      dsimp only [d, pairPermFun]
      by_cases hk : (k : ℕ) / 2 < n / 2
      · by_cases hp : (k : ℕ) % 2 = 1
        · simp only [hk, hp, one_ne_zero, and_self, ↓reduceIte, ↓reduceDIte, mul_neg, mul_one]
          have hs := hμ_sym ⟨(k : ℕ) / 2, by omega⟩
          dsimp only at hs
          rw [hs, Complex.ofReal_neg]
        · have hp0 : (k : ℕ) % 2 = 0 := by omega
          simp only [hk, hp0, zero_ne_one, and_false, ↓reduceIte, ↓reduceDIte, mul_one]
      · have hodd : n % 2 = 1 := by omega
        simp only [hk, false_and, ↓reduceIte, ↓reduceDIte, hμ_mid hodd, Complex.ofReal_zero,
          zero_mul]
    · simp [hij, Ne.symm hij]
  let U : unitaryGroup (Fin n) ℂ := hH.eigenvectorUnitary * ⟨P, hP⟩
  let V : unitaryGroup (Fin n) ℂ := ⟨S, hS⟩ * star ⟨P, hP⟩ * star hH.eigenvectorUnitary
  have hSVD : H = (U : Matrix (Fin n) (Fin n) ℂ) * diagonal (fun i : Fin n ↦ (d i : ℂ)) *
      (V : Matrix (Fin n) (Fin n) ℂ) := by
    calc H = (hH.eigenvectorUnitary : Matrix _ _ ℂ) * diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
          (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by
            simpa [star_eq_conjTranspose] using hspec
      _ = (hH.eigenvectorUnitary : Matrix _ _ ℂ) * (P * diagonal (fun i ↦ (d i : ℂ)) * (S * Pᴴ)) *
          (hH.eigenvectorUnitary : Matrix _ _ ℂ)ᴴ := by rw [hdiag_fac]
      _ = (U : Matrix _ _ ℂ) * diagonal (fun i ↦ (d i : ℂ)) * (V : Matrix _ _ ℂ) := by
            simp [U, V, star_eq_conjTranspose, Matrix.mul_assoc]
  ext i
  rw [hdisc i, singularValuesVec_apply,
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary H d hd_nonneg hd_anti
      U V hSVD i]
  dsimp only [d]; split_ifs <;> rfl

/-- **Proposition 6.1** (`computation.tex`, lines 6--8): if $A \in M_n(\mathbb{C})$ is normal
with unitary diagonalization $U^* A U = \mathrm{diag}(\lambda)$ whose eigenvalues lie on a line
through the origin ($\forall i,\; (e^{i\theta} \lambda_i).\mathrm{im} = 0$) and are symmetric
about the origin ($\exists \pi \in S_n,\; \forall i,\; \lambda(\pi i) = -\lambda_i$), then
$\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$. -/
theorem discrepancyValues_eq_singularValuesVec_of_symmetric_collinear_eigs
    (A : Matrix (Fin n) (Fin n) ℂ) (U : unitaryGroup (Fin n) ℂ) (lam : Fin n → ℂ)
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    (θ : ℝ) (hcol : ∀ i : Fin n, (Complex.exp (Complex.I * (θ : ℂ)) * lam i).im = 0)
    (π : Equiv.Perm (Fin n)) (hsym : ∀ i : Fin n, lam (π i) = -lam i) :
    discrepancyValues A = singularValuesVec A := by
  let c : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hc_norm : ‖c‖ = 1 := by dsimp [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  let H : Matrix (Fin n) (Fin n) ℂ := c • A
  let r : Fin n → ℝ := fun i ↦ (c * lam i).re
  have hr_coe (i : Fin n) : (r i : ℂ) = c * lam i :=
    Complex.ext rfl (hcol i).symm
  have hH_diag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * H * (U : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ (r i : ℂ) := by
    calc U.1ᴴ * (c • A) * U.1 = c • (U.1ᴴ * A * U.1) := by simp
      _ = c • diagonal lam := by rw [hdiag]
      _ = diagonal fun i ↦ (r i : ℂ) := by ext i j; simp [diagonal_apply, hr_coe]
  have hH_herm : H.IsHermitian := by
    have hD : (diagonal fun i : Fin n ↦ (r i : ℂ)).IsHermitian := by
      rw [IsHermitian, diagonal_conjTranspose]; ext i j; simp [diagonal_apply, Complex.conj_ofReal]
    have hU1 : U.1 * U.1ᴴ = 1 := by simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self U
    have hHeq : H = U.1 * (diagonal fun i : Fin n ↦ (r i : ℂ)) * U.1ᴴ := by
      calc H = (U.1 * U.1ᴴ) * H * (U.1 * U.1ᴴ) := by rw [hU1, one_mul, mul_one]
        _ = U.1 * (U.1ᴴ * H * U.1) * U.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = U.1 * (diagonal fun i : Fin n ↦ (r i : ℂ)) * U.1ᴴ := by rw [hH_diag]
    rw [hHeq, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hD.eq, Matrix.mul_assoc]
  have hr_sym (i : Fin n) : r (π i) = -r i := by
    dsimp only [r]; rw [hsym i, mul_neg, Complex.neg_re]
  have hH_eig := isHermitian_eigenvalues₀_eq_of_unitary_diagonal hH_herm hH_diag
  have hH_sym : ∀ i : Fin n,
      hH_herm.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩ =
        -hH_herm.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ := by
    let σ : Equiv.Perm (Fin n) := Tuple.sortDesc r
    let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans (σ.trans π)
    have hperm : r ∘ τ = fun i : Fin n ↦ -r (σ i.rev) := by
      ext i; simp [τ, Function.comp_def, hr_sym]
    have hanti_τ : Antitone (r ∘ τ) := by
      rw [hperm]
      intro a b hab
      exact neg_le_neg (Tuple.antitone_sortDesc r (Fin.rev_le_rev.mpr hab))
    have huniq : r ∘ σ = r ∘ τ :=
      Tuple.unique_antitone (Tuple.antitone_sortDesc r) hanti_τ
    intro i
    have hidx :
        (⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩ : Fin (Fintype.card (Fin n))) =
          ⟨(i.rev : ℕ), by rw [Fintype.card_fin]; exact i.rev.isLt⟩ := by
      ext; simp [Fin.val_rev]; omega
    rw [hidx, hH_eig i.rev, hH_eig i]
    have hi : r (σ i) = -r (σ i.rev) := congr_fun (huniq.trans hperm) i
    linarith
  have hH_eq := discrepancyValues_eq_singularValuesVec_of_hermitian_symm hH_herm hH_sym
  calc discrepancyValues A = discrepancyValues H := by
        dsimp [H]; rw [discrepancyValues_smul, hc_norm, one_smul]
    _ = singularValuesVec H := hH_eq
    _ = singularValuesVec A := by
        dsimp [H]; rw [singularValuesVec_smul, hc_norm, one_smul]

/-- **Corollary 6.2 (Part 1)** (`computation.tex`, lines 9--16):
for any real skew-symmetric matrix $A_{\mathbb{R}} \in M_n(\mathbb{R})$ ($A_{\mathbb{R}}^T =
-A_{\mathbb{R}}$), its complexification satisfies $\boldsymbol{\delta}(A) = \boldsymbol{\sigma}(A)$.
-/
theorem discrepancyValues_of_real_skewSymm (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A) :
    discrepancyValues (A.map Complex.ofReal) = singularValuesVec (A.map Complex.ofReal) := by
  let Ac : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofReal
  let H : Matrix (Fin n) (Fin n) ℂ := Complex.I • Ac
  have hAc_tr : Acᵀ = -Ac := by
    ext i j
    have hij := congr_fun (congr_fun hA i) j
    simpa [Ac, transpose_apply] using congrArg Complex.ofReal hij
  have hH_tr : Hᵀ = -H := by
    simp [H, Matrix.transpose_smul, hAc_tr]
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian]; ext i j
    have hij := congr_fun (congr_fun hA i) j
    simp only [H, Ac, conjTranspose_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      RCLike.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    have : A j i = -A i j := by simpa [transpose_apply] using hij
    rw [this]; push_cast; ring
  have hnegH_herm : (-H).IsHermitian := by
    rw [IsHermitian, conjTranspose_neg, hH_herm.eq]
  have hchar : (-H).charpoly = H.charpoly := by
    rw [← hH_tr, Matrix.charpoly_transpose]
  have heigs_eq : hnegH_herm.eigenvalues₀ = hH_herm.eigenvalues₀ := by
    have h1 := hnegH_herm.sort_roots_charpoly_eq_eigenvalues₀
    have h2 := hH_herm.sort_roots_charpoly_eq_eigenvalues₀
    rw [hchar] at h1
    have hlist : List.ofFn hnegH_herm.eigenvalues₀ = List.ofFn hH_herm.eigenvalues₀ :=
      h1.symm.trans h2
    ext i
    have hget := congrArg (fun l : List ℝ ↦ l[i.val]?) hlist
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte] at hget
    exact Option.some.inj hget
  have hneg_diag : (hH_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * (-H) *
      (hH_herm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ ((-hH_herm.eigenvalues i : ℝ) : ℂ) := by
    have hspec := hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_apply] at hspec
    simp only [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose] at hspec
    calc hH_herm.eigenvectorUnitary.1ᴴ * (-H) * hH_herm.eigenvectorUnitary.1
        = -(hH_herm.eigenvectorUnitary.1ᴴ * H * hH_herm.eigenvectorUnitary.1) := by
          rw [Matrix.mul_neg, Matrix.neg_mul]
      _ = -(diagonal (RCLike.ofReal ∘ hH_herm.eigenvalues)) := by rw [hspec]
      _ = diagonal fun i ↦ ((-hH_herm.eigenvalues i : ℝ) : ℂ) := by
          ext i j; by_cases hij : i = j <;> simp [hij]
  have hneg_eig := isHermitian_eigenvalues₀_eq_of_unitary_diagonal hnegH_herm hneg_diag
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let π₁ : Fin n ≃ Fin n :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm.trans e
  have hμ_sym : ∀ i : Fin n,
      hH_herm.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩ =
        -hH_herm.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ := by
    let f : Fin n → ℝ := fun i ↦ -hH_herm.eigenvalues i
    let g : Fin n → ℝ := fun i ↦
      -hH_herm.eigenvalues₀ ⟨n - 1 - (i : ℕ), by rw [Fintype.card_fin]; omega⟩
    have hg_anti : Antitone g := fun a b hab ↦
      neg_le_neg (hH_herm.eigenvalues₀_antitone (Fin.mk_le_mk.mpr (by
        have := Fin.le_def.mp hab; omega)))
    let τ : Equiv.Perm (Fin n) := Fin.revPerm.trans π₁.symm
    have hf_perm : g = f ∘ τ := by
      ext i
      simp only [g, f, τ, Function.comp_def, Equiv.trans_apply, Matrix.IsHermitian.eigenvalues,
        π₁, e]
      refine congrArg (fun idx ↦ -hH_herm.eigenvalues₀ idx) ?_
      ext; simp [Fin.val_rev]; omega
    have hsort_eq : f ∘ Tuple.sortDesc f = g := by
      rw [hf_perm]
      exact Tuple.unique_antitone (Tuple.antitone_sortDesc f) (by rwa [← hf_perm])
    intro i
    have hi1 : hH_herm.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ =
        hnegH_herm.eigenvalues₀ ⟨i, by rw [Fintype.card_fin]; exact i.isLt⟩ :=
      (congr_fun heigs_eq _).symm
    have hi2 := hneg_eig i
    have hi3 : f (Tuple.sortDesc f i) = g i := congr_fun hsort_eq i
    dsimp only [g] at hi3
    linarith
  have hH_eq := discrepancyValues_eq_singularValuesVec_of_hermitian_symm hH_herm hμ_sym
  calc discrepancyValues Ac = discrepancyValues H := by
        simp [H, discrepancyValues_smul]
    _ = singularValuesVec H := hH_eq
    _ = singularValuesVec Ac := by
        simp [H, singularValuesVec_smul]

/-- **Corollary 6.2 (Part 2)** (`computation.tex`, lines 11--14):
for any two real symmetric matrices $A, B \in M_n(\mathbb{R})$, their commutator
$[A, B] = A B - B A$ satisfies $\boldsymbol{\delta}([A, B]) = \boldsymbol{\sigma}([A, B])$. -/
theorem discrepancyValues_commutator_of_real_isSymm (A B : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsSymm) (hB : B.IsSymm) :
    discrepancyValues ⁅A.map Complex.ofReal, B.map Complex.ofReal⁆ =
      singularValuesVec ⁅A.map Complex.ofReal, B.map Complex.ofReal⁆ := by
  have hskew : (A * B - B * A)ᵀ = -(A * B - B * A) := by
    rw [transpose_sub, transpose_mul, transpose_mul, hA.eq, hB.eq, neg_sub]
  have hcomm : ⁅A.map Complex.ofReal, B.map Complex.ofReal⁆ =
      (A * B - B * A).map Complex.ofReal := by
    rw [Ring.lie_def]
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum]
  rw [hcomm]
  exact discrepancyValues_of_real_skewSymm (A * B - B * A) hskew

end SymmetricCollinear

/-! ### 2. Section 6.1: Normal matrices, SOCP, smallest enclosing circle, and geometric median -/

section NormalCalculation
variable {n : ℕ}

/-- Unitary diagonalization reduction (`computation.tex`, line 21): if
$U^* A U = \mathrm{diag}(\lambda)$ with $U \in \mathbf{U}(n)$, then
$\|A\|_{(k)}^\delta = \|\mathrm{diag}(\lambda)\|_{(k)}^\delta$. -/
theorem discrepancyNorm_of_unitary_conj_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    (k : ℕ) : discrepancyNorm A k = discrepancyNorm (diagonal lam) k := by
  have h1 := discrepancyNorm_unitary_conj (star U) A k
  simpa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_conjTranspose, hdiag] using h1.symm

/-- Unitary diagonalization reduction (`computation.tex`, line 21): if
$U^* A U = \mathrm{diag}(\lambda)$ with $U \in \mathbf{U}(n)$, then
$\boldsymbol{\delta}(A) = \boldsymbol{\delta}(\mathrm{diag}(\lambda))$. -/
theorem discrepancyValues_of_unitary_conj_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam) :
    discrepancyValues A = discrepancyValues (diagonal lam) := by
  ext i
  simp [discrepancyValues_apply, discrepancyNorm_of_unitary_conj_diagonal hdiag]

/-- **Equation (6.1)** (`computation.tex`, lines 22--24): for a normal matrix with unitary
diagonalization $U^* A U = \mathrm{diag}(\lambda)$ and $k \le n$,
$\|A\|_{(k)}^\delta = \min_{\alpha \in \mathbb{C}} \max_{|s| = k} \sum_{i \in s}
|\lambda_i - \alpha|$. -/
theorem isLeast_discrepancyNorm_of_unitary_conj_diagonal {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    {k : ℕ} (hk : k ≤ n) :
    IsLeast
      (Set.range fun α : ℂ ↦
        sSup ((fun s : Finset (Fin n) ↦ ∑ i ∈ s, ‖lam i - α‖) '' {s | s.card = k}))
      (discrepancyNorm A k) := by
  rw [discrepancyNorm_of_unitary_conj_diagonal hdiag k]
  have hleast := isLeast_kyFanNorm_sub_smul (k := k) (diagonal lam)
  have hterm (α : ℂ) :
      kyFanNorm (diagonal lam - α • 1) k =
        sSup ((fun s : Finset (Fin n) ↦ ∑ i ∈ s, ‖lam i - α‖) '' {s | s.card = k}) := by
    have hsub : diagonal lam - α • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun i ↦ lam i - α := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [hsub]
    exact (isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α) hk).csSup_eq.symm
  simpa only [hterm] using hleast

/-- Feasible objective-value set for the normal-matrix SOCP formulation (eq. 6.2,
`computation.tex`, lines 26--34). -/
def normalDiscrepancySOCPValSet (lam : Fin n → ℂ) (k : ℕ) : Set ℝ :=
  {v | ∃ (α : ℂ) (q : ℝ) (u x : Fin n → ℝ),
    (∀ i, x i - q ≤ u i) ∧ (∀ i, ‖lam i - α‖ ≤ x i) ∧ (∀ i, 0 ≤ u i) ∧
      v = (∑ i : Fin n, u i) + (k : ℝ) * q}

theorem normalDiscrepancySOCPValSet_def (lam : Fin n → ℂ) (k : ℕ) :
    normalDiscrepancySOCPValSet lam k =
      {v | ∃ (α : ℂ) (q : ℝ) (u x : Fin n → ℝ),
        (∀ i, x i - q ≤ u i) ∧ (∀ i, ‖lam i - α‖ ≤ x i) ∧ (∀ i, 0 ≤ u i) ∧
          v = (∑ i : Fin n, u i) + (k : ℝ) * q} := by rfl

@[simp, grind =] theorem mem_normalDiscrepancySOCPValSet_iff {lam : Fin n → ℂ} {k : ℕ} {v : ℝ} :
    v ∈ normalDiscrepancySOCPValSet lam k ↔
      ∃ (α : ℂ) (q : ℝ) (u x : Fin n → ℝ),
        (∀ i, x i - q ≤ u i) ∧ (∀ i, ‖lam i - α‖ ≤ x i) ∧ (∀ i, 0 ≤ u i) ∧
          v = (∑ i : Fin n, u i) + (k : ℝ) * q := Iff.rfl

/-- **Equation (6.2) (SOCP representation)** (`computation.tex`, lines 26--34): for every
$\lambda : \mathrm{Fin}\;n \to \mathbb{C}$ and $k \le n$, the minimum of the SOCP objective
$\mathbf{1}_n^T u + k q$ over `normalDiscrepancySOCPValSet lam k` equals
$\|\mathrm{diag}(\lambda)\|_{(k)}^\delta$. -/
theorem isLeast_normalDiscrepancySOCPValSet (lam : Fin n → ℂ) {k : ℕ} (hk : k ≤ n) :
    IsLeast (normalDiscrepancySOCPValSet lam k) (discrepancyNorm (diagonal lam) k) := by
  have hleast := isLeast_kyFanNorm_sub_smul (k := k) (diagonal lam)
  refine ⟨?_, ?_⟩
  · obtain ⟨⟨α₀, hα₀⟩, _⟩ := hleast
    rw [mem_normalDiscrepancySOCPValSet_iff]
    let d : Fin n → ℝ := fun i ↦ ‖lam i - α₀‖
    have hsub : diagonal lam - α₀ • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun i ↦ lam i - α₀ := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases eq_or_ne k 0 with rfl | hk0
    · refine ⟨α₀, ∑ j : Fin n, d j, 0, d, ?_, fun _ ↦ le_rfl, fun _ ↦ le_rfl, ?_⟩
      · intro i
        have hle : d i ≤ ∑ j : Fin n, d j :=
          Finset.single_le_sum (f := d) (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
        simp only [Pi.zero_apply]; linarith
      · simp
    · let σ : Equiv.Perm (Fin n) := Tuple.sortDesc d
      let q : ℝ := d (σ ⟨k - 1, by omega⟩)
      let u : Fin n → ℝ := fun i ↦ max 0 (d i - q)
      refine ⟨α₀, q, u, d, fun i ↦ le_max_right _ _, fun _ ↦ le_rfl, fun i ↦ le_max_left _ _, ?_⟩
      have hkf : discrepancyNorm (diagonal lam) k = ∑ j : Fin k, d (σ ⟨j, by omega⟩) := by
        rw [← hα₀]; dsimp only; rw [hsub]
        have hgr := isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α₀) hk
        let s₀ : Finset (Fin n) :=
          (Finset.univ : Finset (Fin k)).map ((Fin.castLEEmb hk).trans σ.toEmbedding)
        have hs₀_card : s₀.card = k := by simp [s₀]
        have hs₀_sum : ∑ i ∈ s₀, ‖lam i - α₀‖ = ∑ j : Fin k, d (σ ⟨j, by omega⟩) := by
          simp [s₀, d]; rfl
        refine le_antisymm ?_ (hs₀_sum ▸ hgr.2 ⟨s₀, hs₀_card, rfl⟩)
        obtain ⟨s, hscard, hsval⟩ := hgr.1
        rw [← hsval]; dsimp only
        have hsum_le : ∑ i ∈ s, d i ≤ ∑ i : Fin n, u i + (k : ℝ) * q := by
          calc ∑ i ∈ s, d i
              = ∑ i ∈ s, (d i - q) + (k : ℝ) * q := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, hscard, nsmul_eq_mul]; ring
            _ ≤ ∑ i ∈ s, u i + (k : ℝ) * q :=
                add_le_add_left (Finset.sum_le_sum fun i _ ↦ le_max_right _ _) _
            _ ≤ ∑ i : Fin n, u i + (k : ℝ) * q :=
                add_le_add_left (Finset.sum_le_univ_sum_of_nonneg fun i ↦ le_max_left _ _) _
        have hu_eval : ∑ i : Fin n, u i + (k : ℝ) * q = ∑ j : Fin k, d (σ ⟨j, by omega⟩) := by
          rw [← Equiv.sum_comp σ u]
          let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
          have hsub_u : ∑ j : Fin n, u (σ j) = ∑ j ∈ S1, (d (σ j) - q) := by
            rw [← Finset.sum_subset (Finset.subset_univ S1)]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjlt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
              have hge : q ≤ d (σ j) := Tuple.antitone_sortDesc d (Fin.mk_le_mk.mpr (by omega))
              exact max_eq_right (sub_nonneg.mpr hge)
            · intro j _ hj
              have hjge : k ≤ (j : ℕ) := by
                by_contra hlt; exact hj (by simp [S1]; omega)
              have hle : d (σ j) ≤ q := Tuple.antitone_sortDesc d (Fin.mk_le_mk.mpr (by omega))
              exact max_eq_left (sub_nonpos.mpr hle)
          have hS1_eq : ∑ j ∈ S1, (d (σ j) - q) = ∑ j : Fin k, (d (σ ⟨j, by omega⟩) - q) := by
            symm
            refine Finset.sum_nbij (fun j : Fin k ↦ (⟨j, by omega⟩ : Fin n))
              (fun j _ ↦ by simp [S1, j.isLt])
              (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
              (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
              (fun _ _ ↦ rfl)
          rw [hsub_u, hS1_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; ring
        linarith
      rw [hkf]
      rw [← Equiv.sum_comp σ u]
      let S1 : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
      have hsub_u : ∑ j : Fin n, u (σ j) = ∑ j ∈ S1, (d (σ j) - q) := by
        rw [← Finset.sum_subset (Finset.subset_univ S1)]
        · refine Finset.sum_congr rfl fun j hj ↦ ?_
          have hjlt : (j : ℕ) < k := (Finset.mem_filter.mp hj).2
          have hge : q ≤ d (σ j) := Tuple.antitone_sortDesc d (Fin.mk_le_mk.mpr (by omega))
          exact max_eq_right (sub_nonneg.mpr hge)
        · intro j _ hj
          have hjge : k ≤ (j : ℕ) := by
            by_contra hlt; exact hj (by simp [S1]; omega)
          have hle : d (σ j) ≤ q := Tuple.antitone_sortDesc d (Fin.mk_le_mk.mpr (by omega))
          exact max_eq_left (sub_nonpos.mpr hle)
      have hS1_eq : ∑ j ∈ S1, (d (σ j) - q) = ∑ j : Fin k, (d (σ ⟨j, by omega⟩) - q) := by
        symm
        refine Finset.sum_nbij (fun j : Fin k ↦ (⟨j, by omega⟩ : Fin n))
          (fun j _ ↦ by simp [S1, j.isLt])
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, by ext; rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsub_u, hS1_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
  · rintro v hv
    obtain ⟨α, q, u, x, hxq, hdx, hu0, rfl⟩ := (mem_normalDiscrepancySOCPValSet_iff).mp hv
    have hle : discrepancyNorm (diagonal lam) k ≤ kyFanNorm (diagonal lam - α • 1) k :=
      hleast.2 ⟨α, rfl⟩
    have hsub : diagonal lam - α • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun i ↦ lam i - α := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [hsub] at hle
    obtain ⟨s, hscard, hsval⟩ := (isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α) hk).1
    rw [← hsval] at hle; dsimp only at hle
    refine hle.trans ?_
    calc ∑ i ∈ s, ‖lam i - α‖
        = ∑ i ∈ s, (‖lam i - α‖ - q) + (k : ℝ) * q := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, hscard, nsmul_eq_mul]; ring
      _ ≤ ∑ i ∈ s, u i + (k : ℝ) * q := add_le_add_left
          (Finset.sum_le_sum fun i _ ↦ (sub_le_sub_right (hdx i) q).trans (hxq i)) _
      _ ≤ (∑ i : Fin n, u i) + (k : ℝ) * q :=
          add_le_add_left (Finset.sum_le_univ_sum_of_nonneg hu0) _

/-- Radius of the smallest enclosing circle of a finite complex tuple
$\lambda : \mathrm{Fin}\;n \to \mathbb{C}$ (`computation.tex`, line 36, Figure 2). -/
def smallestEnclosingRadius (lam : Fin n → ℂ) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ ∃ α : ℂ, ∀ i : Fin n, ‖lam i - α‖ ≤ R}

theorem smallestEnclosingRadius_def (lam : Fin n → ℂ) :
    smallestEnclosingRadius lam =
      sInf {R : ℝ | 0 ≤ R ∧ ∃ α : ℂ, ∀ i : Fin n, ‖lam i - α‖ ≤ R} := by rfl

private lemma smallestEnclosingRadius_eq_discrepancyNorm_one {lam : Fin n → ℂ} (hn : 1 ≤ n) :
    discrepancyNorm (diagonal lam) 1 = smallestEnclosingRadius lam := by
  have hleast := isLeast_kyFanNorm_sub_smul (k := 1) (diagonal lam)
  have hmax_le (α : ℂ) (R : ℝ) :
      kyFanNorm (diagonal lam - α • 1) 1 ≤ R ↔ ∀ i : Fin n, ‖lam i - α‖ ≤ R := by
    have hsub : diagonal lam - α • (1 : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun i ↦ lam i - α := by
      ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [hsub]
    have hgr := isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α) hn
    constructor
    · intro h i
      exact (hgr.2 ⟨{i}, Finset.card_singleton i, by simp⟩).trans h
    · intro h
      obtain ⟨s, hs, hval⟩ := hgr.1
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hs
      rw [← hval]; simpa using h i
  have hS_bdd : BddBelow {R : ℝ | 0 ≤ R ∧ ∃ α : ℂ, ∀ i : Fin n, ‖lam i - α‖ ≤ R} :=
    ⟨0, fun _ h ↦ h.1⟩
  obtain ⟨⟨α₀, hα₀⟩, hmin⟩ := hleast
  have hmem : discrepancyNorm (diagonal lam) 1 ∈
      {R : ℝ | 0 ≤ R ∧ ∃ α : ℂ, ∀ i : Fin n, ‖lam i - α‖ ≤ R} :=
    ⟨discrepancyNorm_nonneg _ 1, α₀, (hmax_le α₀ _).mp hα₀.le⟩
  refine le_antisymm ?_ (csInf_le hS_bdd hmem)
  refine le_csInf ⟨_, hmem⟩ ?_
  rintro R ⟨_, α, hα⟩
  exact (hmin ⟨α, rfl⟩).trans ((hmax_le α R).mpr hα)

/-- **Smallest enclosing circle ($\delta_1 = R$)** (`computation.tex`, line 36, Figure 2): for a
normal matrix $A \in M_n(\mathbb{C})$ ($n \ge 1$) with eigenvalues $\lambda$,
$\delta_1(A)$ equals the radius of the smallest enclosing circle of $\lambda$. -/
theorem discrepancyValues_zero_eq_smallestEnclosingRadius {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    (hn : 1 ≤ n) :
    discrepancyValues A ⟨0, hn⟩ = smallestEnclosingRadius lam := by
  rw [discrepancyValues_apply, discrepancyNorm_zero_right, sub_zero,
    discrepancyNorm_of_unitary_conj_diagonal hdiag 1]
  exact smallestEnclosingRadius_eq_discrepancyNorm_one hn

/-- **Smallest enclosing circle ($\delta_2 = R$)** (`computation.tex`, line 36, Figure 2): for a
normal matrix $A \in M_n(\mathbb{C})$ ($n \ge 2$) with eigenvalues $\lambda$,
$\delta_2(A)$ also equals the radius of the smallest enclosing circle of $\lambda$. -/
theorem discrepancyValues_one_eq_smallestEnclosingRadius {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    (hn : 2 ≤ n) :
    discrepancyValues A ⟨1, hn⟩ = smallestEnclosingRadius lam := by
  have hR : discrepancyValues A ⟨0, by omega⟩ = smallestEnclosingRadius lam :=
    discrepancyValues_zero_eq_smallestEnclosingRadius hdiag (by omega)
  have hle : discrepancyValues A ⟨1, hn⟩ ≤ smallestEnclosingRadius lam :=
    (antitone_discrepancyValues A (Fin.mk_le_mk.mpr (by omega))).trans_eq hR
  refine le_antisymm hle ?_
  have hsum_eq : discrepancyNorm (diagonal lam) 2 =
      smallestEnclosingRadius lam + discrepancyValues A ⟨1, hn⟩ := by
    rw [← discrepancyNorm_of_unitary_conj_diagonal hdiag 2, ← hR]
    simp [discrepancyValues_apply]
  suffices h2R : 2 * smallestEnclosingRadius lam ≤ discrepancyNorm (diagonal lam) 2 by linarith
  obtain ⟨⟨α₀, hα₀⟩, _⟩ := isLeast_kyFanNorm_sub_smul (k := 2) (diagonal lam)
  rw [← hα₀]; dsimp only
  have hsub : diagonal lam - α₀ • (1 : Matrix (Fin n) (Fin n) ℂ) =
      diagonal fun i ↦ lam i - α₀ := by
    ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
  rw [hsub]
  let d : Fin n → ℝ := fun i ↦ ‖lam i - α₀‖
  let σ : Equiv.Perm (Fin n) := Tuple.sortDesc d
  let i₀ : Fin n := σ ⟨0, by omega⟩
  let i₁ : Fin n := σ ⟨1, hn⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by
    have := congrArg Fin.val (σ.injective h); simp at this
  have hpair_le : d i₀ + d i₁ ≤ kyFanNorm (diagonal fun i ↦ lam i - α₀) 2 := by
    have hgr := isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α₀) hn
    have hcard : ({i₀, i₁} : Finset (Fin n)).card = 2 := Finset.card_pair hi01
    have hsum := hgr.2 ⟨{i₀, i₁}, hcard, rfl⟩
    simpa [d, Finset.sum_pair hi01] using hsum
  suffices h2 : 2 * smallestEnclosingRadius lam ≤ d i₀ + d i₁ by exact h2.trans hpair_le
  by_contra hlt
  push Not at hlt
  have hd_ge (j : Fin n) : d j ≤ d i₀ := by
    have h := @Tuple.antitone_sortDesc n ℝ _ d ⟨0, by omega⟩ (σ.symm j)
      (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h2 : d (σ (σ.symm j)) ≤ d i₀ := h
    simpa using h2
  have hd_le1 (j : Fin n) (hj : j ≠ i₀) : d j ≤ d i₁ := by
    have hne : (σ.symm j : ℕ) ≠ 0 := fun h ↦ hj (by
      have : σ.symm j = ⟨0, by omega⟩ := Fin.ext h
      simpa [i₀] using congrArg σ this)
    have h := @Tuple.antitone_sortDesc n ℝ _ d ⟨1, hn⟩ (σ.symm j)
      (Fin.mk_le_mk.mpr (show 1 ≤ (σ.symm j : ℕ) by omega))
    have h2 : d (σ (σ.symm j)) ≤ d i₁ := h
    simpa using h2
  have hR_le_d0 : smallestEnclosingRadius lam ≤ d i₀ := by
    rw [smallestEnclosingRadius_def]
    refine csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨norm_nonneg _, α₀, fun j ↦ hd_ge j⟩
  have hgap : d i₁ < d i₀ := by linarith
  have hd0_pos : 0 < d i₀ := lt_of_le_of_lt (norm_nonneg _) hgap
  let t : ℝ := (d i₀ - d i₁) / 2
  have ht_pos : 0 < t := by dsimp [t]; linarith
  let α₁ : ℂ := α₀ + ((t / d i₀ : ℝ) : ℂ) * (lam i₀ - α₀)
  let R₁ : ℝ := (d i₀ + d i₁) / 2
  have hR1_nonneg : 0 ≤ R₁ := by
    dsimp [R₁]; linarith [norm_nonneg (lam i₀ - α₀), norm_nonneg (lam i₁ - α₀)]
  have hbound (j : Fin n) : ‖lam j - α₁‖ ≤ R₁ := by
    by_cases hj : j = i₀
    · subst hj
      have hdiff : lam i₀ - α₁ = (((1 - t / d i₀ : ℝ) : ℂ)) * (lam i₀ - α₀) := by
        dsimp only [α₁]; push_cast; ring
      have hcoef_nonneg : 0 ≤ 1 - t / d i₀ := by
        rw [sub_nonneg, div_le_one hd0_pos]; dsimp [t]; linarith [norm_nonneg (lam i₁ - α₀)]
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_nonneg]
      have heq : (1 - t / d i₀) * d i₀ = R₁ := by
        dsimp only [t, R₁]; field_simp [hd0_pos.ne']; ring
      exact heq.le
    · have hstep : lam j - α₁ = (lam j - α₀) - ((t / d i₀ : ℝ) : ℂ) * (lam i₀ - α₀) := by
        dsimp only [α₁]; ring
      have hshift_norm : ‖((t / d i₀ : ℝ) : ℂ) * (lam i₀ - α₀)‖ = t := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg ht_pos.le hd0_pos.le)]
        change t / d i₀ * d i₀ = t
        exact div_mul_cancel₀ t hd0_pos.ne'
      calc ‖lam j - α₁‖
          ≤ ‖lam j - α₀‖ + ‖((t / d i₀ : ℝ) : ℂ) * (lam i₀ - α₀)‖ := by
            rw [hstep]; exact norm_sub_le _ _
        _ = d j + t := by rw [hshift_norm]
        _ ≤ d i₁ + t := add_le_add_left (hd_le1 j hj) t
        _ = R₁ := by dsimp [t, R₁]; ring
  have hR_le_R1 : smallestEnclosingRadius lam ≤ R₁ := by
    rw [smallestEnclosingRadius_def]
    exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR1_nonneg, α₁, hbound⟩
  dsimp only [R₁] at hR_le_R1
  linarith

/-- **Geometric median characterization** (`computation.tex`, line 36): for a normal matrix with
unitary diagonalization $U^* A U = \mathrm{diag}(\lambda)$, a shift $\alpha_0 \in \mathbb{C}$
minimizes the nuclear norm $\|A - \alpha I_n\|_{(n)}$ if and only if $\alpha_0$ is a geometric
median of the eigenvalues $\lambda_0, \dots, \lambda_{n-1}$ in $\mathbb{C}$. -/
theorem isMinOn_kyFanNorm_n_iff_geometricMedian {A : Matrix (Fin n) (Fin n) ℂ}
    {U : unitaryGroup (Fin n) ℂ} {lam : Fin n → ℂ}
    (hdiag : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * A * (U : Matrix (Fin n) (Fin n) ℂ) = diagonal lam)
    (α₀ : ℂ) :
    IsMinOn (fun α : ℂ ↦ kyFanNorm (A - α • 1) n) Set.univ α₀ ↔
      IsMinOn (fun α : ℂ ↦ ∑ i : Fin n, ‖lam i - α‖) Set.univ α₀ := by
  have heq (α : ℂ) : kyFanNorm (A - α • 1) n = ∑ i : Fin n, ‖lam i - α‖ := by
    have hU : (U : Matrix (Fin n) (Fin n) ℂ)ᴴ * (A - α • 1) * (U : Matrix (Fin n) (Fin n) ℂ) =
        diagonal fun i ↦ lam i - α := by
      have hU1 : U.1ᴴ * U.1 = 1 := by
        simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self U
      calc U.1ᴴ * (A - α • 1) * U.1
          = U.1ᴴ * A * U.1 - α • (U.1ᴴ * U.1) := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one]
        _ = diagonal lam - α • 1 := by rw [hdiag, hU1]
        _ = diagonal fun i ↦ lam i - α := by
            ext i j; simp [diagonal_apply, Matrix.one_apply]; split_ifs <;> simp
    have hkf : kyFanNorm (A - α • 1) n = kyFanNorm (diagonal fun i ↦ lam i - α) n := by
      rw [← hU, kyFanNorm_mul_unitary,
        show U.1ᴴ = ((star U : unitaryGroup (Fin n) ℂ) : Matrix _ _ ℂ) by
          simp [Unitary.coe_star, star_eq_conjTranspose],
        kyFanNorm_unitary_mul]
    rw [hkf]
    obtain ⟨s, hscard, hsval⟩ := (isGreatest_kyFanNorm_diagonal (d := fun i ↦ lam i - α) le_rfl).1
    have hs_univ : s = Finset.univ := Finset.eq_univ_of_card s (by simpa using hscard)
    rw [← hsval, hs_univ]
  simp only [IsMinOn, IsMinFilter, Filter.eventually_principal, Set.mem_univ, forall_const, heq]

end NormalCalculation

end Papers.arxiv_2111_11855
