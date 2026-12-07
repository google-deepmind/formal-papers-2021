module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.DescBezoutMatrix
public import Papers.arxiv_2112_15370.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Companion, Shift, and Extended Subresultant Matrices

This module formalizes the coefficient-side matrix constructions, companion-matrix row
evaluation congruences, and root-to-coefficient equivalence matrix for multi-polynomial
subresultants from Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*
(`arXiv:2112.15370v4`), under standard Lean axioms:

- **Companion and shift matrices**: `companionOfPoly` (the $n \times n$ Frobenius companion matrix
  $C_A$ of $A \in K[X]$ scaled by $a_n^{-1}$, together with `companionOfPoly_map`) and
  `shiftSubmatrix` (the $h \times k$ polynomial shift matrix $X_{\delta, h}$, together with
  `vandermondeRow_mul_shiftSubmatrix` and `vandermondeRow_vecMul_shiftSubmatrix`).
- **Extended subresultant matrices**: `sylvesterRowEquiv`, `subresIdx`, `sylvesterSubresMatrix`
  ($M_\delta^{\mathrm{Sylvester}}$), `barnettSubresMatrix` ($M_\delta^{\mathrm{Barnett}}$), and
  `bezoutSubresMatrix` ($M_\delta^{\mathrm{B\acute{e}zout}}$).
- **Equivalent root-expression matrix**: `subresEquivMatrix`, together with
  `subresEquivMatrix_eq_bialternantMatrix`, `det_subresEquivMatrix_eq_det_numMatrix`, and
  `subresVandermondeQuot_mul_det_vandermonde_eq_det_equivMatrix`.
- **Companion-matrix row evaluation**: `dvd_vandermondeRow_mul_companionOfPoly_sub`,
  `dvd_vandermondeRow_mul_aeval_companionOfPoly_sub`, and
  `vandermondeRow_vecMul_aeval_companionOfPoly_of_isRoot`.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : `companionOfPoly`, `companionOfPoly_map`, `shiftSubmatrix`, and
  `Polynomial.descBezoutMatrix`.
- : `sylvesterSubresMatrix`, `barnettSubresMatrix`, and
  `bezoutSubresMatrix`.
- : `subresEquivMatrix`, `det_subresEquivMatrix_eq_det_numMatrix`, and
  `subresVandermondeQuot_mul_det_vandermonde_eq_det_equivMatrix`.
- , , and
  : `dvd_vandermondeRow_mul_companionOfPoly_sub`,
  `dvd_vandermondeRow_mul_aeval_companionOfPoly_sub`, and
  `vandermondeRow_vecMul_aeval_companionOfPoly_of_isRoot`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2112_15370

/-! ### Companion and shift matrices -/

/-- The $n \times n$ Frobenius companion matrix $C_A$ associated to a univariate polynomial
$A \in K[X]$ over a field $K$, normalized by the leading coefficient $a_n^{-1}$. -/
noncomputable def companionOfPoly {K : Type*} [Field K] (n : ℕ) (A : K[X]) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.companion n (Polynomial.C A.leadingCoeff⁻¹ * A)

/-- Definitional unfolding of `companionOfPoly`. -/
theorem companionOfPoly_def {K : Type*} [Field K] (n : ℕ) (A : K[X]) :
    companionOfPoly n A = Matrix.companion n (Polynomial.C A.leadingCoeff⁻¹ * A) :=
  (rfl)

/-- Entrywise evaluation of `companionOfPoly`. -/
@[simp, grind =]
theorem companionOfPoly_apply {K : Type*} [Field K] (n : ℕ) (A : K[X]) (i j : Fin n) :
    companionOfPoly n A i j =
      if j.1 + 1 < n then (if i.1 = j.1 + 1 then 1 else 0)
      else -(A.coeff i.1 / A.leadingCoeff) := by
  rw [companionOfPoly_def, Matrix.companion_apply, Polynomial.coeff_C_mul]
  simp only [div_eq_mul_inv, mul_comm]

/-- Compatibility of `companionOfPoly` with field homomorphisms $\varphi : K \to L$. -/
theorem companionOfPoly_map {K L : Type*} [Field K] [Field L] (φ : K →+* L)
    (n : ℕ) (A : K[X]) :
    (companionOfPoly n A).map φ = companionOfPoly n (A.map φ) := by
  rw [companionOfPoly_def, companionOfPoly_def, Matrix.companion_map, Polynomial.map_mul,
    Polynomial.map_C, map_inv₀, Polynomial.leadingCoeff_map]

/-- The $h \times k$ polynomial shift matrix $X_{\delta, h}$ having $X$ on the main diagonal
($r = c$), $-1$ on the first subdiagonal ($r = c + 1$), and $0$ elsewhere. -/
noncomputable def shiftSubmatrix {R : Type*} [CommRing R] (h k : ℕ) :
    Matrix (Fin h) (Fin k) R[X] :=
  Matrix.of fun r c ↦
    if r.1 = c.1 then Polynomial.X else if r.1 = c.1 + 1 then -1 else 0

/-- Definitional unfolding of `shiftSubmatrix`. -/
theorem shiftSubmatrix_def {R : Type*} [CommRing R] (h k : ℕ) :
    shiftSubmatrix (R := R) h k =
      Matrix.of fun r c ↦
        if r.1 = c.1 then Polynomial.X else if r.1 = c.1 + 1 then -1 else 0 :=
  (rfl)

/-- Entrywise evaluation of `shiftSubmatrix`. -/
@[simp, grind =]
theorem shiftSubmatrix_apply {R : Type*} [CommRing R] (h k : ℕ) (r : Fin h) (c : Fin k) :
    shiftSubmatrix (R := R) h k r c =
      if r.1 = c.1 then Polynomial.X else if r.1 = c.1 + 1 then -1 else 0 :=
  (rfl)

/-- Compatibility of `shiftSubmatrix` with induced polynomial ring homomorphisms. -/
theorem shiftSubmatrix_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (h k : ℕ) :
    (shiftSubmatrix (R := R) h k).map (Polynomial.mapRingHom φ) =
      shiftSubmatrix (R := S) h k := by
  ext r c
  rw [Matrix.map_apply, shiftSubmatrix_apply, shiftSubmatrix_apply]
  split_ifs <;> simp

/-- Left multiplication of column `c` of `shiftSubmatrix h k` (when `c.1 + 1 < h`) by the
Vandermonde power row $(1, \alpha, \dots, \alpha^{h-1})$ yields $\alpha^c (X - \alpha)$. -/
theorem vandermondeRow_mul_shiftSubmatrix {R : Type*} [CommRing R] {h k : ℕ}
    (α : R) {c : Fin k} (hc : c.1 + 1 < h) :
    ∑ r : Fin h, Polynomial.C (α ^ r.1) * shiftSubmatrix (R := R) h k r c =
      Polynomial.C (α ^ c.1) * (Polynomial.X - Polynomial.C α) := by
  let r₀ : Fin h := ⟨c.1, Nat.lt_of_succ_lt hc⟩
  let r₁ : Fin h := ⟨c.1 + 1, hc⟩
  have hne : r₁ ≠ r₀ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [r₀, r₁] at hv
    omega
  have hterm : ∀ r : Fin h, r ≠ r₀ → r ≠ r₁ →
      Polynomial.C (α ^ r.1) * shiftSubmatrix (R := R) h k r c = 0 := by
    intro r hr0 hr1
    have h0' : r.1 ≠ c.1 := fun h ↦ hr0 (Fin.ext h)
    have h1' : r.1 ≠ c.1 + 1 := fun h ↦ hr1 (Fin.ext h)
    rw [shiftSubmatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0'),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h1'), mul_zero]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀),
    ← Finset.add_sum_erase (Finset.univ.erase r₀) _
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩)]
  have hrest :
      ∑ r ∈ (Finset.univ.erase r₀).erase r₁,
        Polynomial.C (α ^ r.1) * shiftSubmatrix (R := R) h k r c = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at hr
    exact hterm r hr.2.1 hr.1
  have hr₀ : shiftSubmatrix (R := R) h k r₀ c = Polynomial.X := by
    rw [shiftSubmatrix_apply]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  have hr₁ : shiftSubmatrix (R := R) h k r₁ c = -1 := by
    rw [shiftSubmatrix_apply, ite_eq_right_iff.mpr (by dsimp [r₁]; omega)]
    exact ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)
  rw [hrest, add_zero, hr₀, hr₁]
  dsimp only [r₀, r₁]
  rw [pow_succ, Polynomial.C_mul]
  ring

/-- Vector-matrix product $\bar{\alpha} X_{\delta, h}$ for $k < h$ over $R[X]$. -/
theorem vandermondeRow_vecMul_shiftSubmatrix {R : Type*} [CommRing R] {h k : ℕ}
    (hk : k < h) (α : R) :
    Matrix.vandermondeRow h (Polynomial.C α) ᵥ* shiftSubmatrix (R := R) h k =
      fun c ↦ Polynomial.C (α ^ c.1) * (Polynomial.X - Polynomial.C α) := by
  refine funext fun c ↦ ?_
  rw [Matrix.vecMul, dotProduct]
  have hsum :
      ∑ r : Fin h,
          Matrix.vandermondeRow h (Polynomial.C α) r * shiftSubmatrix (R := R) h k r c =
        ∑ r : Fin h, Polynomial.C (α ^ r.1) * shiftSubmatrix (R := R) h k r c := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.vandermondeRow_apply, ← Polynomial.C_pow]
  rw [hsum]
  exact vandermondeRow_mul_shiftSubmatrix α (Nat.lt_of_le_of_lt c.2 hk)

/-! ### Extended subresultant matrices -/

/-- Row-block equivalence splitting `Fin (d₀ + δ₀)` into the $\delta_0$ top $F_0$-rows and the
$d_0$ subresultant rows indexed by `subresRowEquiv δ hδ`. -/
def sylvesterRowEquiv {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀) (δ₀ : ℕ) :
    Fin δ₀ ⊕ ((Σ i : Fin t, Fin (δ i)) ⊕ Fin (d₀ - ∑ i, δ i)) ≃ Fin (d₀ + δ₀) :=
  ((Equiv.sumCongr (Equiv.refl (Fin δ₀)) (subresRowEquiv δ hδ)).trans
    finSumFinEquiv).trans (finCongr (Nat.add_comm δ₀ d₀))

/-- Definitional unfolding of `sylvesterRowEquiv`. -/
theorem sylvesterRowEquiv_def {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (δ₀ : ℕ) :
    sylvesterRowEquiv δ hδ δ₀ =
      ((Equiv.sumCongr (Equiv.refl (Fin δ₀)) (subresRowEquiv δ hδ)).trans
        finSumFinEquiv).trans (finCongr (Nat.add_comm δ₀ d₀)) :=
  (rfl)

/-- Left-block evaluation of `sylvesterRowEquiv` on the top $\delta_0$ $F_0$-rows. -/
theorem sylvesterRowEquiv_inl {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (δ₀ : ℕ) (r : Fin δ₀) :
    sylvesterRowEquiv δ hδ δ₀ (Sum.inl r) =
      finCongr (Nat.add_comm δ₀ d₀) (Fin.castAdd d₀ r) :=
  (rfl)

/-- Right-block evaluation of `sylvesterRowEquiv` on the $d_0$ subresultant rows. -/
theorem sylvesterRowEquiv_inr {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (δ₀ : ℕ) (s : (Σ i : Fin t, Fin (δ i)) ⊕ Fin (d₀ - ∑ i, δ i)) :
    sylvesterRowEquiv δ hδ δ₀ (Sum.inr s) =
      finCongr (Nat.add_comm δ₀ d₀) (Fin.natAdd δ₀ (subresRowEquiv δ hδ s)) :=
  (rfl)

/-- Embeds a block row index `r : Fin (δ i)` into `Fin d₀` when $|\delta| \le d_0$. -/
def subresIdx {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (i : Fin t) (r : Fin (δ i)) : Fin d₀ :=
  ⟨r.1, Nat.lt_of_lt_of_le r.2
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩

/-- Definitional unfolding of `subresIdx`. -/
theorem subresIdx_def {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (i : Fin t) (r : Fin (δ i)) :
    subresIdx δ hδ i r =
      ⟨r.1, Nat.lt_of_lt_of_le r.2
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩ :=
  (rfl)

/-- Underlying natural-number index of `subresIdx`. -/
@[simp]
theorem subresIdx_val {t : ℕ} (δ : Fin t → ℕ) {d₀ : ℕ} (hδ : ∑ i, δ i ≤ d₀)
    (i : Fin t) (r : Fin (δ i)) :
    (subresIdx δ hδ i r).1 = r.1 :=
  (rfl)

/-- The extended Sylvester subresultant matrix $M_\delta^{\mathrm{Sylvester}} \in
K[X]^{(d_0 + \delta_0) \times (d_0 + \delta_0)}$ when $|\delta| \le d_0$. -/
noncomputable def sylvesterSubresMatrix {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    Matrix (Fin ((F 0).natDegree + (deltaZero F δ).toNat))
      (Fin ((F 0).natDegree + (deltaZero F δ).toNat)) K[X] :=
  Matrix.of fun row col ↦
    match (sylvesterRowEquiv δ hδ (deltaZero F δ).toNat).symm row with
    | Sum.inl r => Polynomial.C ((Polynomial.X ^ r.1 * F 0).coeff col.1)
    | Sum.inr (Sum.inl ⟨i, r⟩) => Polynomial.C ((Polynomial.X ^ r.1 * F i.succ).coeff col.1)
    | Sum.inr (Sum.inr r) =>
      shiftSubmatrix ((F 0).natDegree + (deltaZero F δ).toNat)
        ((F 0).natDegree - ∑ i, δ i) col r

/-- Definitional unfolding of `sylvesterSubresMatrix`. -/
theorem sylvesterSubresMatrix_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    sylvesterSubresMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (sylvesterRowEquiv δ hδ (deltaZero F δ).toNat).symm row with
        | Sum.inl r => Polynomial.C ((Polynomial.X ^ r.1 * F 0).coeff col.1)
        | Sum.inr (Sum.inl ⟨i, r⟩) => Polynomial.C ((Polynomial.X ^ r.1 * F i.succ).coeff col.1)
        | Sum.inr (Sum.inr r) =>
          shiftSubmatrix ((F 0).natDegree + (deltaZero F δ).toNat)
            ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-- Entrywise evaluation of `sylvesterSubresMatrix`. -/
@[simp, grind =]
theorem sylvesterSubresMatrix_apply {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree)
    (row col : Fin ((F 0).natDegree + (deltaZero F δ).toNat)) :
    sylvesterSubresMatrix F δ hδ row col =
      match (sylvesterRowEquiv δ hδ (deltaZero F δ).toNat).symm row with
      | Sum.inl r => Polynomial.C ((Polynomial.X ^ r.1 * F 0).coeff col.1)
      | Sum.inr (Sum.inl ⟨i, r⟩) => Polynomial.C ((Polynomial.X ^ r.1 * F i.succ).coeff col.1)
      | Sum.inr (Sum.inr r) =>
        shiftSubmatrix ((F 0).natDegree + (deltaZero F δ).toNat)
          ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-- The extended Barnett subresultant matrix $M_\delta^{\mathrm{Barnett}} \in
K[X]^{d_0 \times d_0}$ built from columns of $F_i(C_0)$ and the transpose of $X_{\delta, d_0}$. -/
noncomputable def barnettSubresMatrix {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    Matrix (Fin (F 0).natDegree) (Fin (F 0).natDegree) K[X] :=
  Matrix.of fun row col ↦
    match (subresRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ =>
      Polynomial.C
        (Polynomial.aeval (companionOfPoly (F 0).natDegree (F 0)) (F i.succ) col
          ⟨r.1, Nat.lt_of_lt_of_le r.2
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩)
    | Sum.inr r =>
      shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r

/-- Definitional unfolding of `barnettSubresMatrix`. -/
theorem barnettSubresMatrix_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    barnettSubresMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ =>
          Polynomial.C
            (Polynomial.aeval (companionOfPoly (F 0).natDegree (F 0)) (F i.succ) col
              ⟨r.1, Nat.lt_of_lt_of_le r.2
                ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ i)).trans hδ)⟩)
        | Sum.inr r =>
          shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-- Entrywise evaluation of `barnettSubresMatrix`. -/
@[simp, grind =]
theorem barnettSubresMatrix_apply {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) (row col : Fin (F 0).natDegree) :
    barnettSubresMatrix F δ hδ row col =
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Polynomial.C
          (Polynomial.aeval (companionOfPoly (F 0).natDegree (F 0)) (F i.succ) col
            ⟨r.1, Nat.lt_of_lt_of_le r.2
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩)
      | Sum.inr r =>
        shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-- The extended Bézout subresultant matrix $M_\delta^{\mathrm{B\acute{e}zout}} \in
K[X]^{d_0 \times d_0}$ built from columns of $\mathrm{Bez}_{d_0}(F_0, F_i)$ and the transpose
of $X_{\delta, d_0}$. -/
noncomputable def bezoutSubresMatrix {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    Matrix (Fin (F 0).natDegree) (Fin (F 0).natDegree) K[X] :=
  Matrix.of fun row col ↦
    match (subresRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ =>
      Polynomial.C
        (Polynomial.descBezoutMatrix (F 0).natDegree (F 0) (F i.succ) col
          ⟨r.1, Nat.lt_of_lt_of_le r.2
            ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩)
    | Sum.inr r =>
      shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r

/-- Definitional unfolding of `bezoutSubresMatrix`. -/
theorem bezoutSubresMatrix_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) :
    bezoutSubresMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ =>
          Polynomial.C
            (Polynomial.descBezoutMatrix (F 0).natDegree (F 0) (F i.succ) col
              ⟨r.1, Nat.lt_of_lt_of_le r.2
                ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_univ i)).trans hδ)⟩)
        | Sum.inr r =>
          shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-- Entrywise evaluation of `bezoutSubresMatrix`. -/
@[simp, grind =]
theorem bezoutSubresMatrix_apply {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (δ : Fin t → ℕ) (hδ : ∑ i, δ i ≤ (F 0).natDegree) (row col : Fin (F 0).natDegree) :
    bezoutSubresMatrix F δ hδ row col =
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Polynomial.C
          (Polynomial.descBezoutMatrix (F 0).natDegree (F 0) (F i.succ) col
            ⟨r.1, Nat.lt_of_lt_of_le r.2
              ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hδ)⟩)
      | Sum.inr r =>
        shiftSubmatrix (F 0).natDegree ((F 0).natDegree - ∑ i, δ i) col r :=
  (rfl)

/-! ### Equivalent root-expression matrix -/

/-- The reduced $d_0 \times d_0$ root-expression matrix over `MvPolynomial (Fin d₀) R[X]` whose
top $|\delta|$ rows have entries $\alpha_c^r F_{i+1}(\alpha_c)$ and whose bottom $d_0 - |\delta|$
rows have entries $\alpha_c^r (X - \alpha_c)$. -/
noncomputable def subresEquivMatrix {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    Matrix (Fin (F 0).natDegree) (Fin (F 0).natDegree)
      (MvPolynomial (Fin (F 0).natDegree) R[X]) :=
  Matrix.of fun row col ↦
    match (subresRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ =>
      MvPolynomial.X col ^ r.1 *
        Polynomial.aeval (MvPolynomial.X col) ((F i.succ).map Polynomial.C)
    | Sum.inr r =>
      MvPolynomial.X col ^ r.1 * (MvPolynomial.C Polynomial.X - MvPolynomial.X col)

/-- Definitional unfolding of `subresEquivMatrix`. -/
theorem subresEquivMatrix_def {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresEquivMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ =>
          MvPolynomial.X col ^ r.1 *
            Polynomial.aeval (MvPolynomial.X col) ((F i.succ).map Polynomial.C)
        | Sum.inr r =>
          MvPolynomial.X col ^ r.1 * (MvPolynomial.C Polynomial.X - MvPolynomial.X col) :=
  (rfl)

/-- Entrywise evaluation of `subresEquivMatrix`. -/
@[simp, grind =]
theorem subresEquivMatrix_apply {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    (row col : Fin (F 0).natDegree) :
    subresEquivMatrix F δ hδ row col =
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        MvPolynomial.X col ^ r.1 *
          Polynomial.aeval (MvPolynomial.X col) ((F i.succ).map Polynomial.C)
      | Sum.inr r =>
        MvPolynomial.X col ^ r.1 * (MvPolynomial.C Polynomial.X - MvPolynomial.X col) :=
  (rfl)

/-- Equality between `subresEquivMatrix` and `TauCeti.bialternantMatrix (subresRowPolys F δ hδ)`. -/
theorem subresEquivMatrix_eq_bialternantMatrix {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresEquivMatrix F δ hδ = TauCeti.bialternantMatrix (subresRowPolys F δ hδ) := by
  refine Matrix.ext fun row col ↦ ?_
  rw [subresEquivMatrix_apply, TauCeti.bialternantMatrix_apply]
  obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
  subst hs
  rcases s with ⟨i, r⟩ | r
  · rw [Equiv.symm_apply_apply, subresRowPolys_inl, map_mul, map_pow, Polynomial.aeval_X,
      mul_comm]
  · rw [Equiv.symm_apply_apply, subresRowPolys_inr]
    dsimp only
    simp only [map_sub, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
      MvPolynomial.algebraMap_eq, pow_succ', mul_sub]
    rw [mul_comm (MvPolynomial.X col ^ r.1) (MvPolynomial.C Polynomial.X),
      mul_comm (MvPolynomial.X col) (MvPolynomial.X col ^ r.1)]

/-- The $d_0 \times d_0$ reduced root matrix `subresEquivMatrix F δ hδ` has the same determinant
as the $(d_0 + 1) \times (d_0 + 1)$ numerator matrix `subresNumMatrix F δ hδ`. -/
theorem det_subresEquivMatrix_eq_det_numMatrix {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (subresEquivMatrix F δ hδ).det = (subresNumMatrix F δ hδ).det := by
  rw [subresEquivMatrix_eq_bialternantMatrix, ← Polynomial.vandermondeQuot_mul_det_vandermonde,
    ← subresVandermondeQuot_def, subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix]

/-- Universal Vandermonde identity for `subresEquivMatrix`: multiplying `subresVandermondeQuot`
by the Vandermonde determinant equals `(subresEquivMatrix F δ hδ).det`. -/
theorem subresVandermondeQuot_mul_det_vandermonde_eq_det_equivMatrix {R : Type*} [CommRing R]
    {t : ℕ} (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresVandermondeQuot F δ hδ *
        (Matrix.vandermonde
          (MvPolynomial.X : Fin (F 0).natDegree → MvPolynomial (Fin (F 0).natDegree) R[X])).det =
      (subresEquivMatrix F δ hδ).det := by
  rw [subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix,
    det_subresEquivMatrix_eq_det_numMatrix]

/-! ### Companion-matrix row evaluation -/

/-- Row-evaluation congruence for `companionOfPoly`: when $A \ne 0$ and $\deg A \ge 1$, every
entry of $\bar{X} C_A - X \bar{X}$ is divisible by $A$ in $K[X]$. -/
theorem dvd_vandermondeRow_mul_companionOfPoly_sub {K : Type*} [Field K]
    {A : K[X]} (hA : A ≠ 0) (hn : 1 ≤ A.natDegree) (j : Fin A.natDegree) :
    A ∣ ((Matrix.vandermondeRow A.natDegree (Polynomial.X : K[X]) ᵥ*
        (companionOfPoly A.natDegree A).map Polynomial.C) j -
      Polynomial.X * Matrix.vandermondeRow A.natDegree (Polynomial.X : K[X]) j) := by
  let u : Kˣ := Units.mk0 A.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hu : A.coeff A.natDegree = u := rfl
  have hcomp : companionOfPoly A.natDegree A =
      Matrix.companion A.natDegree (Polynomial.C (↑u⁻¹ : K) * A) := rfl
  rw [hcomp]
  exact Matrix.dvd_vandermondeRow_mul_companion_sub hn hu Polynomial.degree_le_natDegree j

/-- Polynomial row-evaluation congruence for `companionOfPoly`: for every $H \in K[X]$, every
entry of $\bar{X} H(C_A) - H(X) \bar{X}$ is divisible by $A$ in $K[X]$. -/
theorem dvd_vandermondeRow_mul_aeval_companionOfPoly_sub {K : Type*} [Field K]
    {A : K[X]} (hA : A ≠ 0) (hn : 1 ≤ A.natDegree) (H : K[X]) (j : Fin A.natDegree) :
    A ∣ ((Matrix.vandermondeRow A.natDegree (Polynomial.X : K[X]) ᵥ*
        (Polynomial.aeval (companionOfPoly A.natDegree A) H).map Polynomial.C) j -
      H * Matrix.vandermondeRow A.natDegree (Polynomial.X : K[X]) j) := by
  let u : Kˣ := Units.mk0 A.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hu : A.coeff A.natDegree = u := rfl
  have hcomp : companionOfPoly A.natDegree A =
      Matrix.companion A.natDegree (Polynomial.C (↑u⁻¹ : K) * A) := rfl
  rw [hcomp]
  exact Matrix.dvd_vandermondeRow_mul_aeval_companion_sub hn hu Polynomial.degree_le_natDegree H j

/-- Left-eigenvector identity for `companionOfPoly`: at any root $\alpha \in K$ of $A$, the
Vandermonde row vector $\bar{\alpha}$ satisfies $\bar{\alpha} H(C_A) = H(\alpha) \bar{\alpha}$. -/
theorem vandermondeRow_vecMul_aeval_companionOfPoly_of_isRoot {K : Type*} [Field K]
    {A : K[X]} (hA : A ≠ 0) (hn : 1 ≤ A.natDegree) {α : K} (hα : A.IsRoot α) (H : K[X]) :
    Matrix.vandermondeRow A.natDegree α ᵥ* Polynomial.aeval (companionOfPoly A.natDegree A) H =
      H.eval α • Matrix.vandermondeRow A.natDegree α := by
  let u : Kˣ := Units.mk0 A.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hA)
  have hu : A.coeff A.natDegree = u := rfl
  have hcomp : companionOfPoly A.natDegree A =
      Matrix.companion A.natDegree (Polynomial.C (↑u⁻¹ : K) * A) := rfl
  rw [hcomp]
  exact Matrix.vandermondeRow_vecMul_aeval_companion_of_isRoot hn hu
    Polynomial.degree_le_natDegree hα H

end Papers.arxiv_2112_15370

end
