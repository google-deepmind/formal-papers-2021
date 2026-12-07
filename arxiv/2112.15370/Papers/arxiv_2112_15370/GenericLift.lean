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

public import Papers.arxiv_2112_15370.MatrixDefs
public import Papers.arxiv_2112_15370.RootSubresultant

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Generic Polynomial Lift and Vandermonde Cancellation

This module provides the generic split-polynomial lift over `MvPolynomial (Fin d₀) K` used to
prove the Sylvester-, Barnett-, and Bézout-type coefficient formulas for multi-polynomial
subresultants without assuming distinct roots of $F_0$, from Hoon Hong and Jing Yang,
*Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`), under standard Lean
axioms:

- **Generic split lift**: `genericBasePoly` replacing $F_0$ by $a_{0, d_0} \prod_c (X - \alpha_c)$
  over $K[\alpha_0, \dots, \alpha_{d_0 - 1}]$, and `genericTuple` lifting the remaining polynomials
  $F_1, \dots, F_t$ via constant coefficients, together with evaluation specializations
  `map_eval_genericBasePoly` and `map_eval_genericTuple`.
- **Generic Vandermonde cancellation**: `genericSubresQuot`, `genericEquivMatrix`,
  `genericVandermondeTranspose`, `det_genericVandermondeTranspose`,
  `genericSubresQuot_mul_vandermonde_eq_det_genericEquivMatrix`, and
  `generic_cancel_vandermonde_and_eval`, canceling the regular Vandermonde determinant before
  specializing $\alpha$ to the roots of $F_0$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : generic root-lifting and Vandermonde-regularity cancellation
  infrastructure underlying the Sylvester, Barnett, and Bézout coefficient formulas.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2112_15370

/-! ### Generic polynomial lift and shared matrix helpers -/

/-- A nonzero `ℕ`-valued tuple on `Fin t` has coordinate sum at least `1`. -/
theorem one_le_sum_of_ne_zero {t : ℕ} {δ : Fin t → ℕ} (hδ_ne : δ ≠ 0) :
    1 ≤ ∑ i : Fin t, δ i := by
  have hex : ∃ i : Fin t, δ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hδ_ne (funext h)
  obtain ⟨i, _⟩ := hex
  have hle : δ i ≤ ∑ j : Fin t, δ j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

private lemma isRegular_C {B : Type*} [CommRing B] {r : B} (hr : IsRegular r) :
    IsRegular (Polynomial.C r) := by
  rw [Commute.isRegular_iff (Commute.all (Polynomial.C r))]
  intro p q hpq
  dsimp only at hpq
  have hdiff : Polynomial.C r * (p - q) = 0 := by rw [mul_sub, sub_eq_zero, hpq]
  ext k
  have hcoeff := congrArg (fun f : B[X] ↦ f.coeff k) hdiff
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, ← mul_zero r] at hcoeff
  have hk : (p - q).coeff k = 0 := hr.left hcoeff
  rw [Polynomial.coeff_sub, sub_eq_zero] at hk
  exact hk

/-- Generic split polynomial $a_{0, d_0} \prod_{c=0}^{d_0-1} (X - \alpha_c)$ over
`MvPolynomial (Fin F₀.natDegree) K` lifting a nonzero univariate polynomial $F_0 \in K[X]$. -/
noncomputable def genericBasePoly {K : Type*} [Field K] (F₀ : K[X]) :
    (MvPolynomial (Fin F₀.natDegree) K)[X] :=
  Polynomial.C (MvPolynomial.C F₀.leadingCoeff) *
    ∏ c : Fin F₀.natDegree, (Polynomial.X - Polynomial.C (MvPolynomial.X c))

/-- Definitional unfolding of `genericBasePoly`. -/
theorem genericBasePoly_def {K : Type*} [Field K] (F₀ : K[X]) :
    genericBasePoly F₀ =
      Polynomial.C (MvPolynomial.C F₀.leadingCoeff) *
        ∏ c : Fin F₀.natDegree, (Polynomial.X - Polynomial.C (MvPolynomial.X c)) :=
  (rfl)

/-- Generic polynomial tuple replacing $F_0$ by `genericBasePoly (F 0)` and lifting
$F_1, \dots, F_t$ into `(MvPolynomial (Fin (F 0).natDegree) K)[X]`. -/
noncomputable def genericTuple {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) :
    Fin (t + 1) → (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
  Fin.cases (genericBasePoly (F 0)) fun i ↦ (F i.succ).map MvPolynomial.C

/-- Definitional unfolding of `genericTuple`. -/
theorem genericTuple_def {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    genericTuple F =
      Fin.cases (genericBasePoly (F 0)) fun i ↦ (F i.succ).map MvPolynomial.C :=
  (rfl)

/-- Evaluation of `genericTuple` at the base index `0`. -/
@[simp]
theorem genericTuple_zero {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) :
    genericTuple F 0 = genericBasePoly (F 0) :=
  (rfl)

/-- Evaluation of `genericTuple` at a successor index `i.succ`. -/
@[simp]
theorem genericTuple_succ {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X])
    (i : Fin t) :
    genericTuple F i.succ = (F i.succ).map MvPolynomial.C :=
  (rfl)

/-- Degree preservation for `genericBasePoly` when $F_0 \ne 0$. -/
theorem genericBasePoly_natDegree {K : Type*} [Field K] {F₀ : K[X]} (hF₀ : F₀ ≠ 0) :
    (genericBasePoly F₀).natDegree = F₀.natDegree := by
  let B := MvPolynomial (Fin F₀.natDegree) K
  have hlc : (MvPolynomial.C F₀.leadingCoeff : B) ≠ 0 := by
    simp [Polynomial.leadingCoeff_ne_zero.mpr hF₀]
  have hmonic :
      (∏ c : Fin F₀.natDegree, (Polynomial.X - Polynomial.C (MvPolynomial.X c)) : B[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C (MvPolynomial.X c)
  have hmul :
      (Polynomial.C (MvPolynomial.C F₀.leadingCoeff)).leadingCoeff *
          (∏ c : Fin F₀.natDegree,
            (Polynomial.X - Polynomial.C (MvPolynomial.X c)) : B[X]).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, hmonic.leadingCoeff, mul_one]
    exact hlc
  rw [genericBasePoly_def, Polynomial.natDegree_mul' hmul, Polynomial.natDegree_C, zero_add,
    Polynomial.natDegree_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C _]
  simp

/-- Leading coefficient of `genericBasePoly F₀`. -/
theorem genericBasePoly_leadingCoeff {K : Type*} [Field K] (F₀ : K[X]) :
    (genericBasePoly F₀).leadingCoeff = MvPolynomial.C F₀.leadingCoeff := by
  let B := MvPolynomial (Fin F₀.natDegree) K
  have hmonic :
      (∏ c : Fin F₀.natDegree, (Polynomial.X - Polynomial.C (MvPolynomial.X c)) : B[X]).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun c _ ↦ Polynomial.monic_X_sub_C (MvPolynomial.X c)
  rw [genericBasePoly_def, Polynomial.leadingCoeff_mul_monic hmonic, Polynomial.leadingCoeff_C]

/-- Degree-`F₀.natDegree` coefficient of `genericBasePoly F₀` when $F_0 \ne 0$. -/
theorem genericBasePoly_coeff_natDegree {K : Type*} [Field K] {F₀ : K[X]} (hF₀ : F₀ ≠ 0) :
    (genericBasePoly F₀).coeff F₀.natDegree = MvPolynomial.C F₀.leadingCoeff := by
  have hdeg := genericBasePoly_natDegree hF₀
  conv_lhs => arg 2; rw [← hdeg]
  rw [Polynomial.coeff_natDegree, genericBasePoly_leadingCoeff]

/-- Every generic variable $\alpha_c$ is a root of `genericBasePoly F₀`. -/
theorem genericBasePoly_eval_X {K : Type*} [Field K] (F₀ : K[X]) (c : Fin F₀.natDegree) :
    (genericBasePoly F₀).eval (MvPolynomial.X c) = 0 := by
  rw [genericBasePoly_def, Polynomial.eval_mul, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_univ c) (by simp), mul_zero]

private lemma map_univ_list_getElem {α : Type*} :
    ∀ (l : List α) {n : ℕ} (hn : l.length = n),
      Finset.univ.val.map (fun k : Fin n ↦ l[k.1]'(hn ▸ k.2)) = (l : Multiset α)
  | [], 0, _ => by simp
  | [], n + 1, hn => by simp at hn
  | a :: l, 0, hn => by simp at hn
  | a :: l, n + 1, hn => by
    have hn' : l.length = n := by simpa using hn
    have huniv :
        (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
      ext x
      refine Fin.cases ?_ ?_ x <;> simp
    have hnotmem : (0 : Fin (n + 1)) ∉ Finset.univ.image Fin.succ := by simp
    rw [huniv, Finset.insert_val_of_notMem hnotmem,
      Finset.image_val_of_injOn (Fin.succ_injective n).injOn,
      Multiset.map_cons, Multiset.map_map]
    simp [map_univ_list_getElem l hn']

/-- Specializing `genericBasePoly F₀` at the splitting roots `rootTupleOfSplits` recovers $F_0$. -/
theorem map_eval_genericBasePoly {K : Type*} [Field K] [IsAlgClosed K] (F₀ : K[X]) :
    (genericBasePoly F₀).map (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits F₀))) =
      F₀ := by
  let α := rootTupleOfSplits (IsAlgClosed.splits F₀)
  rw [genericBasePoly_def, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod]
  simp only [MvPolynomial.eval_C, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    MvPolynomial.eval_X]
  have hmap : Finset.univ.val.map α = F₀.roots := by
    have hlen : F₀.roots.toList.length = F₀.natDegree := by
      rw [Multiset.length_toList, (IsAlgClosed.splits F₀).natDegree_eq_card_roots]
    have h1 :
        Finset.univ.val.map α =
          Finset.univ.val.map
            (fun k : Fin F₀.natDegree ↦ F₀.roots.toList[k.1]'(by rw [hlen]; exact k.2)) :=
      rfl
    rw [h1, map_univ_list_getElem F₀.roots.toList hlen, Multiset.coe_toList]
  have hprod :
      ∏ c : Fin F₀.natDegree, (Polynomial.X - Polynomial.C (α c)) =
        (F₀.roots.map (fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
    rw [← hmap, Multiset.map_map, Function.comp_def, Finset.prod_map_val]
  rw [hprod]
  exact ((IsAlgClosed.splits F₀).eq_prod_roots).symm

/-- Specializing `genericTuple F` at the splitting roots of $F_0$ recovers $F$. -/
theorem map_eval_genericTuple {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (j : Fin (t + 1)) :
    (genericTuple F j).map
        (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))) = F j := by
  refine Fin.cases (map_eval_genericBasePoly (F 0)) (fun i ↦ ?_) j
  rw [genericTuple_succ, Polynomial.map_map]
  have hid : (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))).comp
      MvPolynomial.C = RingHom.id K := by
    ext x
    simp
  rw [hid, Polynomial.map_id]

/-- Generic subresultant quotient evaluated at the indeterminate root variables $\alpha_c$ over
`MvPolynomial (Fin d₀) K`. -/
noncomputable def genericSubresQuot {K : Type*} [CommRing K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
  let φ : K[X] →+* (MvPolynomial (Fin (F 0).natDegree) K)[X] :=
    Polynomial.mapRingHom MvPolynomial.C
  MvPolynomial.eval (fun c : Fin (F 0).natDegree ↦ Polynomial.C (MvPolynomial.X c))
    (MvPolynomial.map φ (subresVandermondeQuot F δ hδ))

/-- Definitional unfolding of `genericSubresQuot`. -/
theorem genericSubresQuot_def {K : Type*} [CommRing K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    genericSubresQuot F δ hδ =
      MvPolynomial.eval (fun c : Fin (F 0).natDegree ↦ Polynomial.C (MvPolynomial.X c))
        (MvPolynomial.map (Polynomial.mapRingHom MvPolynomial.C)
          (subresVandermondeQuot F δ hδ)) :=
  (rfl)

/-- The generic $d_0 \times d_0$ equivalent root matrix over `(MvPolynomial (Fin d₀) K)[X]`. -/
noncomputable def genericEquivMatrix {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    Matrix (Fin (F 0).natDegree) (Fin (F 0).natDegree)
      ((MvPolynomial (Fin (F 0).natDegree) K)[X]) :=
  Matrix.of fun row col ↦
    match (subresRowEquiv δ hδ).symm row with
    | Sum.inl ⟨i, r⟩ =>
      Polynomial.C
        (MvPolynomial.X col ^ r.1 *
          ((genericTuple F i.succ).eval (MvPolynomial.X col)))
    | Sum.inr r =>
      Polynomial.C (MvPolynomial.X col ^ r.1) *
        (Polynomial.X - Polynomial.C (MvPolynomial.X col))

/-- Definitional unfolding of `genericEquivMatrix`. -/
theorem genericEquivMatrix_def {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    genericEquivMatrix F δ hδ =
      Matrix.of fun row col ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl ⟨i, r⟩ =>
          Polynomial.C
            (MvPolynomial.X col ^ r.1 *
              ((genericTuple F i.succ).eval (MvPolynomial.X col)))
        | Sum.inr r =>
          Polynomial.C (MvPolynomial.X col ^ r.1) *
            (Polynomial.X - Polynomial.C (MvPolynomial.X col)) :=
  (rfl)

/-- Entrywise evaluation of `genericEquivMatrix`. -/
@[simp]
theorem genericEquivMatrix_apply {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (row col : Fin (F 0).natDegree) :
    genericEquivMatrix F δ hδ row col =
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Polynomial.C
          (MvPolynomial.X col ^ r.1 *
            ((genericTuple F i.succ).eval (MvPolynomial.X col)))
      | Sum.inr r =>
        Polynomial.C (MvPolynomial.X col ^ r.1) *
          (Polynomial.X - Polynomial.C (MvPolynomial.X col)) :=
  (rfl)

/-- Transpose of the generic Vandermonde matrix over `(MvPolynomial (Fin d₀) K)[X]`. -/
noncomputable def genericVandermondeTranspose {K : Type*} [CommRing K] (d₀ : ℕ) :
    Matrix (Fin d₀) (Fin d₀) ((MvPolynomial (Fin d₀) K)[X]) :=
  (Matrix.vandermonde
    (fun c : Fin d₀ ↦
      (Polynomial.C (MvPolynomial.X c) : (MvPolynomial (Fin d₀) K)[X]))).transpose

/-- Definitional unfolding of `genericVandermondeTranspose`. -/
theorem genericVandermondeTranspose_def {K : Type*} [CommRing K] (d₀ : ℕ) :
    genericVandermondeTranspose (K := K) d₀ =
      (Matrix.vandermonde
        (fun c : Fin d₀ ↦
          (Polynomial.C (MvPolynomial.X c) : (MvPolynomial (Fin d₀) K)[X]))).transpose :=
  (rfl)

/-- Entrywise evaluation of `genericVandermondeTranspose`. -/
@[simp]
theorem genericVandermondeTranspose_apply {K : Type*} [CommRing K] (d₀ : ℕ)
    (r c : Fin d₀) :
    genericVandermondeTranspose (K := K) d₀ r c =
      (Polynomial.C (MvPolynomial.X c : MvPolynomial (Fin d₀) K)) ^ r.1 := by
  rw [genericVandermondeTranspose_def, Matrix.transpose_apply, Matrix.vandermonde_apply]

/-- Determinant of `genericVandermondeTranspose d₀` as a constant polynomial. -/
theorem det_genericVandermondeTranspose {K : Type*} [CommRing K] (d₀ : ℕ) :
    (genericVandermondeTranspose (K := K) d₀).det =
      Polynomial.C
        (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) K)).det := by
  rw [genericVandermondeTranspose_def, Matrix.det_transpose, RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Specializing `genericSubresQuot` at `rootTupleOfSplits` yields the root evaluation of
`subresVandermondeQuot`. -/
theorem map_eval_genericSubresQuot {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (genericSubresQuot F δ hδ).map
        (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))) =
      MvPolynomial.eval
        (fun c ↦ Polynomial.C (rootTupleOfSplits (IsAlgClosed.splits (F 0)) c))
        (subresVandermondeQuot F δ hδ) := by
  let d₀ : ℕ := (F 0).natDegree
  let α := rootTupleOfSplits (IsAlgClosed.splits (F 0))
  let ev : MvPolynomial (Fin d₀) K →+* K := MvPolynomial.eval α
  let φ : K[X] →+* (MvPolynomial (Fin d₀) K)[X] := Polynomial.mapRingHom MvPolynomial.C
  let lhsHom : MvPolynomial (Fin d₀) K[X] →+* K[X] :=
    (Polynomial.mapRingHom ev).comp
      ((MvPolynomial.eval (fun c : Fin d₀ ↦ Polynomial.C (MvPolynomial.X c))).comp
        (MvPolynomial.map φ))
  let rhsHom : MvPolynomial (Fin d₀) K[X] →+* K[X] :=
    MvPolynomial.eval (fun c : Fin d₀ ↦ Polynomial.C (α c))
  have hcomp : lhsHom = rhsHom := by
    refine MvPolynomial.ringHom_ext (fun p ↦ ?_) (fun c ↦ ?_)
    · have hid : ev.comp MvPolynomial.C = RingHom.id K := by
        ext x
        simp [ev]
      simp only [lhsHom, rhsHom, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C,
        Polynomial.coe_mapRingHom]
      change (p.map MvPolynomial.C).map ev = p
      rw [Polynomial.map_map, hid, Polynomial.map_id]
    · simp [lhsHom, rhsHom, ev]
  rw [genericSubresQuot_def]
  exact RingHom.congr_fun hcomp (subresVandermondeQuot F δ hδ)

/-- Multiplying `genericSubresQuot` by the generic Vandermonde determinant gives
`(genericEquivMatrix F δ hδ).det`. -/
theorem genericSubresQuot_mul_vandermonde_eq_det_genericEquivMatrix
    {K : Type*} [Field K] {t : ℕ} (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    genericSubresQuot F δ hδ *
        Polynomial.C
          (Matrix.vandermonde
            (MvPolynomial.X : Fin (F 0).natDegree → MvPolynomial (Fin (F 0).natDegree) K)).det =
      (genericEquivMatrix F δ hδ).det := by
  let d₀ : ℕ := (F 0).natDegree
  let B := MvPolynomial (Fin d₀) K
  let φ : K[X] →+* B[X] := Polynomial.mapRingHom MvPolynomial.C
  have hmap :
      MvPolynomial.map φ (subresVandermondeQuot F δ hδ) =
        Polynomial.vandermondeQuot (fun row ↦ (subresRowPolys F δ hδ row).map φ) := by
    rw [subresVandermondeQuot_def, Polynomial.map_vandermondeQuot]
  have heval := Polynomial.eval_vandermondeQuot_mul_det_vandermonde
    (fun row ↦ (subresRowPolys F δ hδ row).map φ)
    (fun c : Fin d₀ ↦ Polynomial.C (MvPolynomial.X c))
  have hvand :
      (Matrix.vandermonde (fun c : Fin d₀ ↦ (Polynomial.C (MvPolynomial.X c) : B[X]))).det =
        Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp
  have hmat :
      (Matrix.of fun row col ↦
          ((subresRowPolys F δ hδ row).map φ).eval (Polynomial.C (MvPolynomial.X col))) =
        genericEquivMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.of_apply, genericEquivMatrix_apply]
    obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
    subst hs
    rw [Equiv.symm_apply_apply]
    rcases s with ⟨i, r⟩ | r
    · rw [subresRowPolys_inl, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_map, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
      have hcomp : φ.comp Polynomial.C = Polynomial.C.comp MvPolynomial.C := by
        ext x
        simp [φ]
      rw [hcomp, Polynomial.eval_map, ← Polynomial.hom_eval₂, ← Polynomial.eval_map,
        ← genericTuple_succ]
      dsimp only
      rw [← Polynomial.C_pow, ← Polynomial.C_mul, mul_comm (MvPolynomial.X col ^ r.1)]
    · rw [subresRowPolys_inr]
      dsimp only
      have hφX : φ Polynomial.X = Polynomial.X := by simp [φ]
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, hφX, Polynomial.C_pow]
      ring
  rw [genericSubresQuot_def]
  change MvPolynomial.eval (fun c : Fin d₀ ↦ Polynomial.C (MvPolynomial.X c))
      (MvPolynomial.map φ (subresVandermondeQuot F δ hδ)) * _ = _
  rw [hmap, ← hvand, heval, hmat]

/-- Cancels the regular generic Vandermonde determinant and specializes the polynomial identity
at `rootTupleOfSplits (IsAlgClosed.splits (F 0))`. -/
theorem generic_cancel_vandermonde_and_eval {K : Type*} [Field K] [IsAlgClosed K]
    {t : ℕ} (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree)
    {lhs : (MvPolynomial (Fin (F 0).natDegree) K)[X]}
    {factor : (MvPolynomial (Fin (F 0).natDegree) K)[X]}
    (heq :
      lhs *
          Polynomial.C
            (Matrix.vandermonde
              (MvPolynomial.X : Fin (F 0).natDegree →
                MvPolynomial (Fin (F 0).natDegree) K)).det =
        factor * (genericEquivMatrix F δ hδ).det) :
    lhs.map (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))) =
      factor.map (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))) *
        MvPolynomial.eval
          (fun c ↦ Polynomial.C (rootTupleOfSplits (IsAlgClosed.splits (F 0)) c))
          (subresVandermondeQuot F δ hδ) := by
  let d₀ : ℕ := (F 0).natDegree
  rw [← genericSubresQuot_mul_vandermonde_eq_det_genericEquivMatrix F δ hδ, ← mul_assoc] at heq
  have hreg :
      IsRightRegular
        (Polynomial.C
          (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) K)).det) :=
    (isRegular_C (Matrix.isRegular_det_vandermonde_X (B := K) d₀)).right
  have hm := congrArg
    (Polynomial.map (MvPolynomial.eval (rootTupleOfSplits (IsAlgClosed.splits (F 0)))))
    (hreg heq)
  rw [Polynomial.map_mul, map_eval_genericSubresQuot F δ hδ] at hm
  exact hm

end Papers.arxiv_2112_15370

end
