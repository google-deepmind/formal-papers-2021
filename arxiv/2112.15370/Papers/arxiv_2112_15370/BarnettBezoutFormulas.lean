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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2112_15370.SylvesterFormula

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Barnett- and Bézout-Type Coefficient Formulas and Worked Example

This module formalizes the Barnett-type and Bézout-type determinantal expressions for
multi-polynomial subresultants $S_\delta(F)$ together with the worked $S_{(2,1)}$ example from
Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials* (`arXiv:2112.15370v4`),
under standard Lean axioms:

- `thm_coefficients_barnett`: for $\delta \ne 0$ and $|\delta| \le d_0$,
  $S_\delta(F) = a_{0, d_0}^{\delta_0} \det M_\delta^{\mathrm{Barnett}}$.
- `thm_coefficients_bezout`: when additionally $\deg F_i \le \deg F_0$ for all $i \ge 1$,
  $S_\delta(F) = a_{0, d_0}^{\delta_0 - |\delta|} \det M_\delta^{\mathrm{B\acute{e}zout}}$.
- `example_subresultantPoly_two_one`: explicit verification of $\delta_0 = 1$ and all three
  determinantal formulas for $S_{(2,1)}(F_0, F_1, F_2)$ with $\deg F_0 = 4$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
-  (parts 2 and 3): `thm_coefficients_barnett` and
  `thm_coefficients_bezout`.
- Worked example for $S_{(2,1)}$: `example_subresultantPoly_two_one`.

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped BigOperators Polynomial Matrix

namespace Papers.arxiv_2112_15370

/-! ### Barnett and Bézout determinantal formulas -/

/-- Barnett-type determinantal expression for $S_\delta(F)$ when $\delta \ne 0$ and
$|\delta| \le d_0$: $S_\delta(F) = a_{0, d_0}^{\delta_0} \det M_\delta^{\mathrm{Barnett}}$. -/
theorem thm_coefficients_barnett {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (hδ_ne : δ ≠ 0) :
    subresultantPoly F δ =
      Polynomial.C ((F 0).leadingCoeff ^ deltaZero F δ) *
        (barnettSubresMatrix F δ hδ).det := by
  let d₀ : ℕ := (F 0).natDegree
  let B := MvPolynomial (Fin d₀) K
  let α := rootTupleOfSplits (IsAlgClosed.splits (F 0))
  let ev : B →+* K := MvPolynomial.eval α
  have hd_sum : 1 ≤ ∑ i : Fin t, δ i := one_le_sum_of_ne_zero hδ_ne
  have hd_pos : 1 ≤ d₀ := le_trans hd_sum hδ
  have hlc : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
  let u : Bˣ :=
    ⟨MvPolynomial.C (F 0).leadingCoeff, MvPolynomial.C (F 0).leadingCoeff⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hlc, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hlc, map_one]⟩
  let F0Gen : B[X] := genericBasePoly (F 0)
  let FGen : Fin (t + 1) → B[X] := genericTuple F
  let C0Gen : Matrix (Fin d₀) (Fin d₀) B :=
    Matrix.companion d₀ (Polynomial.C (↑u⁻¹ : B) * F0Gen)
  let M_bar : Matrix (Fin d₀) (Fin d₀) B[X] :=
    Matrix.of fun row col ↦
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Polynomial.C (Polynomial.aeval C0Gen (FGen i.succ) col (subresIdx δ hδ i r))
      | Sum.inr r => shiftSubmatrix d₀ (d₀ - ∑ i, δ i) col r
  let V_t := genericVandermondeTranspose (K := K) d₀
  have hF0Gen_coeff : F0Gen.coeff d₀ = ↑u := genericBasePoly_coeff_natDegree hF₀
  have hF0Gen_deg : F0Gen.degree ≤ (d₀ : ℕ) := by
    change F0Gen.degree ≤ ((F 0).natDegree : WithBot ℕ)
    rw [← genericBasePoly_natDegree hF₀]
    exact Polynomial.degree_le_natDegree
  have hmul : M_bar * V_t = genericEquivMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.mul_apply, genericEquivMatrix_apply]
    obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
    subst hs
    rw [Equiv.symm_apply_apply]
    rcases s with ⟨i, r⟩ | r
    · have heig := Matrix.vandermondeRow_vecMul_aeval_companion_of_isRoot hd_pos hF0Gen_coeff
        hF0Gen_deg (genericBasePoly_eval_X (F 0) col) (FGen i.succ)
      have hcoord := congrFun heig (subresIdx δ hδ i r)
      rw [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul,
        Matrix.vandermondeRow_apply] at hcoord
      have hsum :
          ∑ k : Fin d₀, M_bar (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) k * V_t k col =
            Polynomial.C
              (∑ k : Fin d₀,
                MvPolynomial.X col ^ k.1 *
                  Polynomial.aeval C0Gen (FGen i.succ) k (subresIdx δ hδ i r)) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [M_bar, V_t]
        rw [Matrix.of_apply, Equiv.symm_apply_apply, genericVandermondeTranspose_apply,
          ← Polynomial.C_pow, ← Polynomial.C_mul, mul_comm (MvPolynomial.X col ^ k.1)]
      rw [hsum]
      congr 1
      change (∑ k : Fin d₀,
          Matrix.vandermondeRow d₀ (MvPolynomial.X col) k *
            Polynomial.aeval C0Gen (FGen i.succ) k (subresIdx δ hδ i r)) = _
      dsimp only [FGen]
      rw [hcoord, mul_comm, subresIdx_val]
    · have hsum :
          ∑ k : Fin d₀, M_bar (subresRowEquiv δ hδ (Sum.inr r)) k * V_t k col =
            ∑ k : Fin d₀,
              Polynomial.C (MvPolynomial.X col ^ k.1) *
                shiftSubmatrix (R := B) d₀ (d₀ - ∑ i, δ i) k r := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [M_bar, V_t]
        rw [Matrix.of_apply, Equiv.symm_apply_apply, genericVandermondeTranspose_apply,
          ← Polynomial.C_pow, mul_comm]
      have hr : r.1 < d₀ - ∑ i, δ i := r.2
      have hrc : r.1 + 1 < d₀ := by omega
      rw [hsum]
      exact vandermondeRow_mul_shiftSubmatrix (MvPolynomial.X col) hrc
  have hmain :
      M_bar.det *
          Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det =
        1 * (genericEquivMatrix F δ hδ).det := by
    rw [one_mul, ← det_genericVandermondeTranspose d₀, ← Matrix.det_mul, hmul]
  have hev := generic_cancel_vandermonde_and_eval F δ hδ hmain
  rw [Polynomial.map_one, one_mul] at hev
  have hC_map : C0Gen.map ev = companionOfPoly d₀ (F 0) := by
    dsimp only [C0Gen]
    rw [Matrix.companion_map, Polynomial.map_mul, Polynomial.map_C,
      map_eval_genericBasePoly (F 0), companionOfPoly_def]
    congr 2
    simp only [map_units_inv, Polynomial.C_inj, inv_inj]
    dsimp only [u, ev]
    rw [MvPolynomial.eval_C]
  have haeval_map :
      ∀ (i : Fin t) (col j : Fin d₀),
        ev (Polynomial.aeval C0Gen (FGen i.succ) col j) =
          Polynomial.aeval (companionOfPoly d₀ (F 0)) (F i.succ) col j := by
    intro i col j
    have h1 :
        (Polynomial.aeval C0Gen (FGen i.succ)).map ev =
          Polynomial.aeval (companionOfPoly d₀ (F 0)) (F i.succ) := by
      have hcomm :
          (algebraMap K (Matrix (Fin d₀) (Fin d₀) K)).comp ev =
            (RingHom.mapMatrix ev).comp (algebraMap B (Matrix (Fin d₀) (Fin d₀) B)) := by
        refine RingHom.ext fun b ↦ Matrix.ext fun r c ↦ ?_
        simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
          Matrix.algebraMap_matrix_apply, Algebra.algebraMap_self, RingHom.id_apply,
          apply_ite ev, map_zero]
      have h2 := Polynomial.map_aeval_eq_aeval_map hcomm (FGen i.succ) C0Gen
      simp_rw [RingHom.mapMatrix_apply] at h2
      rw [hC_map, map_eval_genericTuple F i.succ] at h2
      exact h2
    have h1' := congrFun (congrFun h1 col) j
    rw [Matrix.map_apply] at h1'
    exact h1'
  have hM_map : M_bar.map (Polynomial.mapRingHom ev) = barnettSubresMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.map_apply, barnettSubresMatrix_apply]
    dsimp only [M_bar]
    rw [Matrix.of_apply]
    rcases (subresRowEquiv δ hδ).symm row with ⟨i, r⟩ | r
    · simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, haeval_map]
      dsimp only [d₀]
      rw [subresIdx_def]
    · have hsm := congrFun (congrFun (shiftSubmatrix_map ev d₀ (d₀ - ∑ i, δ i)) col) r
      simpa only [Matrix.map_apply] using hsm
  have hdet : M_bar.det.map ev = (barnettSubresMatrix F δ hδ).det := by
    have h := RingHom.map_det (Polynomial.mapRingHom ev) M_bar
    rw [RingHom.mapMatrix_apply, hM_map, Polynomial.coe_mapRingHom] at h
    exact h
  rw [hdet] at hev
  rw [subresultantPoly_def, subresultantPolyOfRoots_eq_zpow_mul F δ hδ α, ← hev]

private noncomputable def bezoutLeftBlock {K : Type*} [CommRing K] (d₀ : ℕ) (k : ℕ) :
    Matrix (Fin k) (Fin k) ((MvPolynomial (Fin d₀) K)[X]) :=
  Matrix.of fun r k' ↦
    if k'.1 ≤ r.1 then
      Polynomial.C
        ((-1 : MvPolynomial (Fin d₀) K) ^ (r.1 - k'.1) *
          (Finset.univ.val.map (MvPolynomial.X : Fin d₀ → MvPolynomial (Fin d₀) K)).esymm
            (r.1 - k'.1))
    else 0

private lemma det_bezoutLeftFactor {K : Type*} [CommRing K] {t d₀ : ℕ}
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ d₀) :
    ((Matrix.fromBlocks
        (Matrix.blockDiagonal' fun i : Fin t ↦ bezoutLeftBlock (K := K) d₀ (δ i))
        0 0 1).reindex (subresRowEquiv δ hδ) (subresRowEquiv δ hδ)).det = 1 := by
  rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one,
    (Matrix.blockTriangular_blockDiagonal' _).det_fintype]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  let e_sq : Fin (δ i) ≃ {p : Σ j : Fin t, Fin (δ j) // Sigma.fst p = i} :=
    { toFun := fun r ↦ ⟨⟨i, r⟩, rfl⟩
      invFun := fun p ↦ Fin.cast (congrArg δ p.2) p.1.2
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨j, r⟩, h⟩ ↦ by cases h; rfl }
  have hsq :
      ((Matrix.blockDiagonal' fun j : Fin t ↦ bezoutLeftBlock (K := K) d₀ (δ j)).toSquareBlock
          Sigma.fst i).reindex e_sq.symm e_sq.symm =
        bezoutLeftBlock (K := K) d₀ (δ i) := by
    refine Matrix.ext fun r k ↦ ?_
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
      Matrix.toSquareBlock_def, Matrix.of_apply]
    dsimp only [e_sq, Equiv.coe_fn_mk]
    exact Matrix.blockDiagonal'_apply_eq
      (fun j : Fin t ↦ bezoutLeftBlock (K := K) d₀ (δ j)) i r k
  rw [← Matrix.det_reindex_self e_sq.symm, hsq]
  have hlow : (bezoutLeftBlock (K := K) d₀ (δ i)).IsLowerTriangular := by
    intro r k hrk
    have hrk' : r.1 < k.1 := hrk
    dsimp only [bezoutLeftBlock]
    rw [Matrix.of_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_le_of_gt hrk'))]
  rw [Matrix.det_of_isLowerTriangular _ hlow]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  simp [bezoutLeftBlock]

/-- Bézout-type determinantal expression for $S_\delta(F)$ when $\delta \ne 0$,
$|\delta| \le d_0$, and $\deg F_i \le \deg F_0$ for all $i \ge 1$:
$S_\delta(F) = a_{0, d_0}^{\delta_0 - |\delta|} \det M_\delta^{\mathrm{B\acute{e}zout}}$. -/
theorem thm_coefficients_bezout {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0)
    (hdeg : ∀ i : Fin t, (F i.succ).natDegree ≤ (F 0).natDegree)
    (δ : Fin t → ℕ) (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (hδ_ne : δ ≠ 0) :
    subresultantPoly F δ =
      Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F δ - ∑ i : Fin t, (δ i : ℤ))) *
        (bezoutSubresMatrix F δ hδ).det := by
  let d₀ : ℕ := (F 0).natDegree
  let m : ℕ := ∑ i : Fin t, δ i
  let B := MvPolynomial (Fin d₀) K
  let α := rootTupleOfSplits (IsAlgClosed.splits (F 0))
  let ev : B →+* K := MvPolynomial.eval α
  have hd_sum : 1 ≤ m := one_le_sum_of_ne_zero hδ_ne
  have hd_pos : 1 ≤ d₀ := le_trans hd_sum hδ
  have hlc : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
  let F0Gen : B[X] := genericBasePoly (F 0)
  let FGen : Fin (t + 1) → B[X] := genericTuple F
  let M_bez : Matrix (Fin d₀) (Fin d₀) B[X] :=
    Matrix.of fun row col ↦
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl ⟨i, r⟩ =>
        Polynomial.C
          (Polynomial.descBezoutMatrix d₀ F0Gen (FGen i.succ) col (subresIdx δ hδ i r))
      | Sum.inr r => shiftSubmatrix d₀ (d₀ - m) col r
  let V_t := genericVandermondeTranspose (K := K) d₀
  let e_symm : ℕ → B := fun k ↦ (Finset.univ.val.map (MvPolynomial.X : Fin d₀ → B)).esymm k
  let L : Matrix (Fin d₀) (Fin d₀) B[X] :=
    (Matrix.fromBlocks
      (Matrix.blockDiagonal' fun i : Fin t ↦ bezoutLeftBlock (K := K) d₀ (δ i))
      0 0 1).reindex (subresRowEquiv δ hδ) (subresRowEquiv δ hδ)
  let D : Matrix (Fin d₀) (Fin d₀) B[X] :=
    Matrix.diagonal fun row ↦
      match (subresRowEquiv δ hδ).symm row with
      | Sum.inl _ => Polynomial.C (MvPolynomial.C (F 0).leadingCoeff)
      | Sum.inr _ => 1
  have hL_det : L.det = 1 := det_bezoutLeftFactor (K := K) δ hδ
  have hD_det :
      D.det = Polynomial.C (MvPolynomial.C ((F 0).leadingCoeff ^ m)) := by
    dsimp only [D]
    rw [Matrix.det_diagonal]
    have hprod := Fintype.prod_equiv (subresRowEquiv δ hδ)
      (fun s ↦
        match s with
        | Sum.inl _ => Polynomial.C (MvPolynomial.C (F 0).leadingCoeff)
        | Sum.inr _ => (1 : B[X]))
      (fun row ↦
        match (subresRowEquiv δ hδ).symm row with
        | Sum.inl _ => Polynomial.C (MvPolynomial.C (F 0).leadingCoeff)
        | Sum.inr _ => (1 : B[X]))
      (fun s ↦ by rw [Equiv.symm_apply_apply])
    rw [← hprod, Fintype.prod_sum_type, Finset.prod_const_one, mul_one, Finset.prod_const,
      Finset.card_univ, Fintype.card_sigma]
    simp_rw [Fintype.card_fin]
    change Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) ^ m = _
    rw [← Polynomial.C_pow, ← map_pow]
  have hFGen_deg : ∀ i : Fin t, (FGen i.succ).degree ≤ (d₀ : ℕ) := by
    intro i
    have hle : (FGen i.succ).natDegree ≤ d₀ := by
      refine le_trans ?_ (hdeg i)
      dsimp only [FGen]
      rw [genericTuple_succ]
      exact Polynomial.natDegree_map_le
    exact le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hle)
  have hF0Gen_eq :
      F0Gen = Polynomial.C (MvPolynomial.C (F 0).leadingCoeff) *
        ∏ k : Fin d₀, (Polynomial.X - Polynomial.C (MvPolynomial.X k)) :=
    genericBasePoly_def (F 0)
  have hmul : M_bez * V_t = L * (D * genericEquivMatrix F δ hδ) := by
    refine Matrix.ext fun row col ↦ ?_
    obtain ⟨s, hs⟩ := (subresRowEquiv δ hδ).surjective row
    subst hs
    have hR :
        (L * (D * genericEquivMatrix F δ hδ)) (subresRowEquiv δ hδ s) col =
          ∑ s' : (Σ i : Fin t, Fin (δ i)) ⊕ Fin (d₀ - m),
            L (subresRowEquiv δ hδ s) (subresRowEquiv δ hδ s') *
              (D (subresRowEquiv δ hδ s') (subresRowEquiv δ hδ s') *
                genericEquivMatrix F δ hδ (subresRowEquiv δ hδ s') col) := by
      rw [Matrix.mul_apply, ← Fintype.sum_equiv (subresRowEquiv δ hδ)
        (fun s' ↦ L (subresRowEquiv δ hδ s) (subresRowEquiv δ hδ s') *
          (D * genericEquivMatrix F δ hδ) (subresRowEquiv δ hδ s') col)
        (fun row' ↦ L (subresRowEquiv δ hδ s) row' * (D * genericEquivMatrix F δ hδ) row' col)
        (fun _ ↦ rfl)]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      dsimp only [D]
      rw [Matrix.diagonal_mul, Matrix.diagonal_apply_eq]
    rcases s with ⟨i, r⟩ | r
    · have hL_entry :
          ∀ s' : (Σ j : Fin t, Fin (δ j)) ⊕ Fin (d₀ - m),
            L (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) (subresRowEquiv δ hδ s') =
              match s' with
              | Sum.inl ⟨j, k⟩ =>
                if h : i = j then
                  if k.1 ≤ r.1 then
                    Polynomial.C ((-1 : B) ^ (r.1 - k.1) * e_symm (r.1 - k.1))
                  else 0
                else 0
              | Sum.inr _ => 0 := by
        intro s'
        dsimp only [L]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        rcases s' with ⟨j, k⟩ | k
        · rw [Matrix.fromBlocks_apply₁₁, Matrix.blockDiagonal'_apply]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceDIte, bezoutLeftBlock, Matrix.of_apply]
            rfl
          · dsimp only
            rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hij),
              dite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
        · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      rw [hR, Fintype.sum_sum_type]
      simp_rw [hL_entry, zero_mul, Finset.sum_const_zero, add_zero]
      have hsplit :
          ∑ p : Σ j : Fin t, Fin (δ j),
              (if h : i = p.1 then
                if p.2.1 ≤ r.1 then
                  Polynomial.C ((-1 : B) ^ (r.1 - p.2.1) * e_symm (r.1 - p.2.1))
                else 0
              else 0) *
                (D (subresRowEquiv δ hδ (Sum.inl p)) (subresRowEquiv δ hδ (Sum.inl p)) *
                  genericEquivMatrix F δ hδ (subresRowEquiv δ hδ (Sum.inl p)) col) =
            ∑ k : Fin (δ i),
              (if k.1 ≤ r.1 then
                Polynomial.C
                  ((-1 : B) ^ (r.1 - k.1) * e_symm (r.1 - k.1) *
                    (MvPolynomial.C (F 0).leadingCoeff *
                      (MvPolynomial.X col ^ k.1 * (FGen i.succ).eval (MvPolynomial.X col))))
              else 0) := by
        rw [Fintype.sum_sigma, Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp only [↓reduceDIte]
          split_ifs with hkr
          · dsimp only [D, FGen]
            rw [Matrix.diagonal_apply_eq, genericEquivMatrix_apply, Equiv.symm_apply_apply]
            dsimp only
            rw [← Polynomial.C_mul, ← Polynomial.C_mul]
          · rw [zero_mul]
        · intro j _ hji
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), zero_mul]
        · intro hi
          exact absurd (Finset.mem_univ i) hi
      rw [hsplit]
      have hrange :
          (∑ k : Fin (δ i),
              if k.1 ≤ r.1 then
                Polynomial.C
                  ((-1 : B) ^ (r.1 - k.1) * e_symm (r.1 - k.1) *
                    (MvPolynomial.C (F 0).leadingCoeff *
                      (MvPolynomial.X col ^ k.1 * (FGen i.succ).eval (MvPolynomial.X col))))
              else 0) =
            Polynomial.C
              ((-1 : B) ^ r.1 * MvPolynomial.C (F 0).leadingCoeff *
                (FGen i.succ).eval (MvPolynomial.X col) *
                ∑ k ∈ Finset.range (r.1 + 1),
                  (-1 : B) ^ k * e_symm (r.1 - k) * MvPolynomial.X col ^ k) := by
        have hfin :
            (∑ k : Fin (δ i),
                if k.1 ≤ r.1 then
                  Polynomial.C
                    ((-1 : B) ^ (r.1 - k.1) * e_symm (r.1 - k.1) *
                      (MvPolynomial.C (F 0).leadingCoeff *
                        (MvPolynomial.X col ^ k.1 * (FGen i.succ).eval (MvPolynomial.X col))))
                else 0) =
              ∑ k : Fin (δ i),
                if k.1 < r.1 + 1 then
                  Polynomial.C
                    ((-1 : B) ^ (r.1 - k.1) * e_symm (r.1 - k.1) *
                      (MvPolynomial.C (F 0).leadingCoeff *
                        (MvPolynomial.X col ^ k.1 * (FGen i.succ).eval (MvPolynomial.X col))))
                else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          congr 1
          exact propext Nat.le_iff_lt_add_one
        have hfilt :
            Finset.filter (fun k ↦ k < r.1 + 1) (Finset.range (δ i)) =
              Finset.range (r.1 + 1) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_range]
          have hr_lt : r.1 < δ i := r.2
          omega
        rw [hfin, Fin.sum_univ_eq_sum_range (n := δ i)
            (fun k ↦
              if k < r.1 + 1 then
                Polynomial.C
                  ((-1 : B) ^ (r.1 - k) * e_symm (r.1 - k) *
                    (MvPolynomial.C (F 0).leadingCoeff *
                      (MvPolynomial.X col ^ k * (FGen i.succ).eval (MvPolynomial.X col))))
              else 0),
          ← Finset.sum_filter, hfilt, ← map_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_range] at hk
        have hkr : k ≤ r.1 := Nat.lt_succ_iff.mp hk
        have hsgn : (-1 : B) ^ (r.1 - k) = (-1 : B) ^ r.1 * (-1 : B) ^ k := by
          have hadd : r.1 + k = (r.1 - k) + 2 * k := by omega
          calc
            (-1 : B) ^ (r.1 - k)
              = (-1 : B) ^ (r.1 - k) * ((-1 : B) ^ 2) ^ k := by simp
            _ = (-1 : B) ^ ((r.1 - k) + 2 * k) := by rw [← pow_mul, ← pow_add]
            _ = (-1 : B) ^ (r.1 + k) := by rw [hadd]
            _ = (-1 : B) ^ r.1 * (-1 : B) ^ k := pow_add (-1 : B) r.1 k
        rw [hsgn]
        ring
      rw [hrange]
      have hL_lhs :
          (M_bez * V_t) (subresRowEquiv δ hδ (Sum.inl ⟨i, r⟩)) col =
            Polynomial.C
              (((fun k : Fin d₀ ↦ MvPolynomial.X col ^ k.1) ᵥ*
                Polynomial.descBezoutMatrix d₀ F0Gen (FGen i.succ))
                  (subresIdx δ hδ i r)) := by
        rw [Matrix.mul_apply, Matrix.vecMul, dotProduct, map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [M_bez, V_t]
        rw [Matrix.of_apply, Equiv.symm_apply_apply, genericVandermondeTranspose_apply,
          ← Polynomial.C_pow, ← Polynomial.C_mul, mul_comm (MvPolynomial.X col ^ k.1)]
      have hvec := Polynomial.vecMul_descBezoutMatrix_eq_esymm hF0Gen_eq (hFGen_deg i) col
        (subresIdx δ hδ i r)
      have halt := Polynomial.esymm_erase_eq_sum_alt (MvPolynomial.X : Fin d₀ → B) col
        (subresIdx δ hδ i r).1 (subresIdx δ hδ i r).2
      rw [hL_lhs, hvec, halt, subresIdx_val]
    · have hL_entry :
          ∀ s' : (Σ j : Fin t, Fin (δ j)) ⊕ Fin (d₀ - m),
            L (subresRowEquiv δ hδ (Sum.inr r)) (subresRowEquiv δ hδ s') =
              match s' with
              | Sum.inl _ => 0
              | Sum.inr k => if r = k then 1 else 0 := by
        intro s'
        dsimp only [L]
        rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
          Equiv.symm_apply_apply]
        rcases s' with ⟨j, k⟩ | k
        · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
      rw [hR, Fintype.sum_sum_type]
      simp_rw [hL_entry, zero_mul, Finset.sum_const_zero, zero_add]
      rw [Finset.sum_eq_single r]
      · dsimp only [D]
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul, Matrix.diagonal_apply_eq,
          Equiv.symm_apply_apply, one_mul, Matrix.mul_apply, genericEquivMatrix_apply,
          Equiv.symm_apply_apply]
        have hsum :
            ∑ k : Fin d₀, M_bez (subresRowEquiv δ hδ (Sum.inr r)) k * V_t k col =
              ∑ k : Fin d₀, Polynomial.C (MvPolynomial.X col ^ k.1) *
                shiftSubmatrix (R := B) d₀ (d₀ - m) k r := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp only [M_bez, V_t]
          rw [Matrix.of_apply, Equiv.symm_apply_apply, genericVandermondeTranspose_apply,
            ← Polynomial.C_pow, mul_comm]
        have hr : r.1 < d₀ - m := r.2
        have hrc : r.1 + 1 < d₀ := by omega
        rw [hsum]
        exact vandermondeRow_mul_shiftSubmatrix (MvPolynomial.X col) hrc
      · intro k _ hkr
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkr.symm), zero_mul]
      · intro hr
        exact absurd (Finset.mem_univ r) hr
  have hmain :
      M_bez.det *
          Polynomial.C (Matrix.vandermonde (MvPolynomial.X : Fin d₀ → B)).det =
        Polynomial.C (MvPolynomial.C ((F 0).leadingCoeff ^ m)) *
          (genericEquivMatrix F δ hδ).det := by
    rw [← det_genericVandermondeTranspose d₀, ← Matrix.det_mul, hmul, Matrix.det_mul,
      Matrix.det_mul, hL_det, hD_det, one_mul]
  have hev := generic_cancel_vandermonde_and_eval F δ hδ hmain
  have hM_map : M_bez.map (Polynomial.mapRingHom ev) = bezoutSubresMatrix F δ hδ := by
    refine Matrix.ext fun row col ↦ ?_
    rw [Matrix.map_apply, bezoutSubresMatrix_apply]
    dsimp only [M_bez]
    rw [Matrix.of_apply]
    rcases (subresRowEquiv δ hδ).symm row with ⟨i, r⟩ | r
    · have hbez :
          (Polynomial.descBezoutMatrix d₀ F0Gen (FGen i.succ)).map ev =
            Polynomial.descBezoutMatrix d₀ (F 0) (F i.succ) := by
        rw [Polynomial.descBezoutMatrix_map, map_eval_genericBasePoly (F 0),
          map_eval_genericTuple F i.succ]
      have hbez_entry := congrFun (congrFun hbez col) (subresIdx δ hδ i r)
      rw [Matrix.map_apply] at hbez_entry
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_C]
      rw [hbez_entry]
      dsimp only [d₀]
      rw [subresIdx_def]
    · have hsm := congrFun (congrFun (shiftSubmatrix_map ev d₀ (d₀ - m)) col) r
      simpa only [Matrix.map_apply] using hsm
  have hdet : M_bez.det.map ev = (bezoutSubresMatrix F δ hδ).det := by
    have h := RingHom.map_det (Polynomial.mapRingHom ev) M_bez
    rw [RingHom.mapMatrix_apply, hM_map, Polynomial.coe_mapRingHom] at h
    exact h
  have hpow_map :
      (Polynomial.C (MvPolynomial.C ((F 0).leadingCoeff ^ m)) : B[X]).map ev =
        Polynomial.C ((F 0).leadingCoeff ^ m) := by
    rw [Polynomial.map_C]
    dsimp only [ev]
    rw [MvPolynomial.eval_C]
  rw [hdet, hpow_map] at hev
  have hev_zpow :
      (bezoutSubresMatrix F δ hδ).det =
        Polynomial.C ((F 0).leadingCoeff ^ (m : ℤ)) *
          MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ) := by
    simpa only [zpow_natCast] using hev
  rw [subresultantPoly_def, subresultantPolyOfRoots_eq_zpow_mul F δ hδ α]
  have hmul_zpow :
      Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F δ - ∑ i : Fin t, (δ i : ℤ))) *
          (bezoutSubresMatrix F δ hδ).det =
        Polynomial.C ((F 0).leadingCoeff ^ deltaZero F δ) *
          MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ) := by
    rw [hev_zpow, ← mul_assoc, ← Polynomial.C_mul, ← zpow_add₀ hlc]
    have hexp :
        deltaZero F δ - ∑ i : Fin t, (δ i : ℤ) + (m : ℤ) = deltaZero F δ := by
      dsimp only [m]
      push_cast
      ring
    rw [hexp]
  exact hmul_zpow.symm

/-! ### Worked example for $S_{(2,1)}$ -/

/-- Degree and leading-coefficient helper for a quartic polynomial with nonzero $X^4$ term. -/
theorem natDegree_add_lt_four_aux {K : Type*} [Field K]
    (a₄ a₃ a₂ a₁ a₀ : K) (ha₄ : a₄ ≠ 0) :
    let F₀ : K[X] :=
      Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
        Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
    F₀.natDegree = 4 ∧ F₀.leadingCoeff = a₄ := by
  intro F₀
  let lead : K[X] := Polynomial.C a₄ * Polynomial.X ^ 4
  let tail : K[X] :=
    Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hlc_ne :
      (Polynomial.C a₄ : K[X]).leadingCoeff * (Polynomial.X ^ 4 : K[X]).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, Polynomial.monic_X_pow 4, mul_one]
    exact ha₄
  have hlead_deg : lead.natDegree = 4 := by
    dsimp [lead]
    rw [Polynomial.natDegree_mul' hlc_ne, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_X_pow]
  have hlead_lc : lead.leadingCoeff = a₄ := by
    dsimp [lead]
    rw [Polynomial.leadingCoeff_mul' hlc_ne, Polynomial.leadingCoeff_C,
      Polynomial.monic_X_pow 4, mul_one]
  have htail : tail.natDegree < 4 := by
    dsimp [tail]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a₃ 3) (by decide)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a₂ 2) (by decide)
    · exact lt_of_le_of_lt
        ((Polynomial.natDegree_C_mul_le a₁ Polynomial.X).trans Polynomial.natDegree_X_le)
        (by decide)
  have hF₀ : F₀ = tail + lead := by
    dsimp [F₀, tail, lead]
    ring
  rw [hF₀]
  have hdeg : (tail + lead).natDegree = 4 := by
    rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt (hlead_deg ▸ htail), hlead_deg]
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
    Polynomial.coeff_eq_zero_of_natDegree_lt htail, zero_add, ← hlead_deg,
    ← Polynomial.leadingCoeff, hlead_lc]

private lemma natDegree_cubic_aux {K : Type*} [Field K] (a₃ a₂ a₁ a₀ : K) (ha₃ : a₃ ≠ 0) :
    (Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
      Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀).natDegree = 3 := by
  let lead : K[X] := Polynomial.C a₃ * Polynomial.X ^ 3
  let tail : K[X] :=
    Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀
  have hlc_ne :
      (Polynomial.C a₃ : K[X]).leadingCoeff * (Polynomial.X ^ 3 : K[X]).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_C, Polynomial.monic_X_pow 3, mul_one]
    exact ha₃
  have hlead_deg : lead.natDegree = 3 := by
    dsimp [lead]
    rw [Polynomial.natDegree_mul' hlc_ne, Polynomial.natDegree_C, zero_add,
      Polynomial.natDegree_X_pow]
  have htail : tail.natDegree < 3 := by
    dsimp [tail]
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ (by simp))
    refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a₂ 2) (by decide)
    · exact lt_of_le_of_lt
        ((Polynomial.natDegree_C_mul_le a₁ Polynomial.X).trans Polynomial.natDegree_X_le)
        (by decide)
  have heq :
      Polynomial.C a₃ * Polynomial.X ^ 3 + Polynomial.C a₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ = tail + lead := by
    dsimp [tail, lead]
    ring
  rw [heq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (hlead_deg ▸ htail), hlead_deg]

/-- Worked example: for $F = (F_0, F_1, F_2)$ with $\deg F_0 = 4$ ($a_{04} \ne 0$),
$\deg F_1 = 3$ ($a_{13} \ne 0$), $\deg F_2 \le 2$, and $\delta = (2, 1)$, we have $\delta_0 = 1$
and $S_{(2,1)}(F) = \det M_{(2,1)}^{\mathrm{Sylvester}} = a_{04} \det M_{(2,1)}^{\mathrm{Barnett}}
= a_{04}^{-2} \det M_{(2,1)}^{\mathrm{B\acute{e}zout}}$. -/
theorem example_subresultantPoly_two_one {K : Type*} [Field K] [IsAlgClosed K]
    (a₀₄ a₀₃ a₀₂ a₀₁ a₀₀ a₁₃ a₁₂ a₁₁ a₁₀ a₂₂ a₂₁ a₂₀ : K)
    (ha₀₄ : a₀₄ ≠ 0) (ha₁₃ : a₁₃ ≠ 0) :
    let F₀ : K[X] :=
      Polynomial.C a₀₄ * Polynomial.X ^ 4 + Polynomial.C a₀₃ * Polynomial.X ^ 3 +
        Polynomial.C a₀₂ * Polynomial.X ^ 2 + Polynomial.C a₀₁ * Polynomial.X + Polynomial.C a₀₀
    let F₁ : K[X] :=
      Polynomial.C a₁₃ * Polynomial.X ^ 3 + Polynomial.C a₁₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁₁ * Polynomial.X + Polynomial.C a₁₀
    let F₂ : K[X] :=
      Polynomial.C a₂₂ * Polynomial.X ^ 2 + Polynomial.C a₂₁ * Polynomial.X + Polynomial.C a₂₀
    let F : Fin 3 → K[X] := ![F₀, F₁, F₂]
    let δ : Fin 2 → ℕ := ![2, 1]
    have hδ : ∑ i : Fin 2, δ i ≤ (F 0).natDegree := by
      have h4 := (natDegree_add_lt_four_aux a₀₄ a₀₃ a₀₂ a₀₁ a₀₀ ha₀₄).1
      have hsum : ∑ i : Fin 2, δ i = 3 := by simp [δ, Fin.sum_univ_two]
      change ∑ i : Fin 2, δ i ≤ F₀.natDegree
      rw [hsum, h4]
      decide
    deltaZero F δ = 1 ∧
      subresultantPoly F δ = (sylvesterSubresMatrix F δ hδ).det ∧
      subresultantPoly F δ = Polynomial.C a₀₄ * (barnettSubresMatrix F δ hδ).det ∧
      subresultantPoly F δ = Polynomial.C (a₀₄ ^ (-2 : ℤ)) * (bezoutSubresMatrix F δ hδ).det := by
  intro F₀ F₁ F₂ F δ hδ
  have ⟨hdeg₀, hlc₀⟩ := natDegree_add_lt_four_aux a₀₄ a₀₃ a₀₂ a₀₁ a₀₀ ha₀₄
  have hdeg₁ : (F 1).natDegree = 3 := natDegree_cubic_aux a₁₃ a₁₂ a₁₁ a₁₀ ha₁₃
  have hdeg₂ : (F 2).natDegree ≤ 2 := by
    change F₂.natDegree ≤ 2
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (Polynomial.natDegree_C_mul_X_pow_le a₂₂ 2)
      (le_trans ((Polynomial.natDegree_C_mul_le a₂₁ Polynomial.X).trans Polynomial.natDegree_X_le)
        (by decide)))
  have hF₀ : F 0 ≠ 0 := by
    intro h
    have h4 : (F 0).natDegree = 4 := hdeg₀
    rw [h, Polynomial.natDegree_zero] at h4
    omega
  have hδ_ne : δ ≠ 0 := by
    intro h
    have h2 : δ 0 = 2 := rfl
    rw [h] at h2
    simp at h2
  have hsum : ∑ i : Fin 2, δ i = 3 := by simp [δ, Fin.sum_univ_two]
  have hsum_int : ∑ i : Fin 2, (δ i : ℤ) = 3 := by simp [δ, Fin.sum_univ_two]
  have hdz : deltaZero F δ = 1 := by
    apply le_antisymm
    · rw [deltaZero_le_iff, hsum_int, Fin.forall_fin_two]
      refine ⟨by omega, ?_, ?_⟩
      · have hF0 : (F 0).natDegree = 4 := hdeg₀
        have hF1 : (F (0 : Fin 2).succ).natDegree = 3 := hdeg₁
        have hd0 : δ 0 = 2 := rfl
        omega
      · have hF0 : (F 0).natDegree = 4 := hdeg₀
        have hF2 : (F (1 : Fin 2).succ).natDegree ≤ 2 := hdeg₂
        have hd1 : δ 1 = 1 := rfl
        omega
    · have hle := le_deltaZero_succ F δ 0
      have hF0 : (F 0).natDegree = 4 := hdeg₀
      have hF1 : (F (0 : Fin 2).succ).natDegree = 3 := hdeg₁
      have hd0 : δ 0 = 2 := rfl
      omega
  have hdeg_le : ∀ i : Fin 2, (F i.succ).natDegree ≤ (F 0).natDegree := by
    intro i
    rcases i with ⟨_ | _ | n, hn⟩
    · have hF0 : (F 0).natDegree = 4 := hdeg₀
      have hF1 : (F 1).natDegree = 3 := hdeg₁
      change (F 1).natDegree ≤ (F 0).natDegree
      omega
    · have hF0 : (F 0).natDegree = 4 := hdeg₀
      have hF2 : (F 2).natDegree ≤ 2 := hdeg₂
      change (F 2).natDegree ≤ (F 0).natDegree
      omega
    · omega
  refine ⟨hdz, ?_, ?_, ?_⟩
  · have hsyl := thm_coefficients_sylvester_of_nonneg F hF₀ δ hδ hδ_ne (by rw [hdz]; decide)
    have hF0 : (F 0).natDegree = 4 := hdeg₀
    have hone : (-1 : K[X]) ^ ((F 0).natDegree * (deltaZero F δ).toNat) = 1 := by
      rw [hF0, hdz]
      norm_num
    rw [hone, one_mul] at hsyl
    exact hsyl
  · have hbar := thm_coefficients_barnett F hF₀ δ hδ hδ_ne
    have hlcF : (F 0).leadingCoeff = a₀₄ := hlc₀
    rw [hlcF, hdz, zpow_one] at hbar
    exact hbar
  · have hbez := thm_coefficients_bezout F hF₀ hdeg_le δ hδ hδ_ne
    have hlcF : (F 0).leadingCoeff = a₀₄ := hlc₀
    have hexp : deltaZero F δ - ∑ i : Fin 2, (δ i : ℤ) = -2 := by
      rw [hdz, hsum_int]
      norm_num
    rw [hlcF, hexp] at hbez
    exact hbez

/-- Joint non-vacuity witness for `thm_coefficients_sylvester_of_nonneg`,
`thm_coefficients_barnett`, and `thm_coefficients_bezout` over `AlgebraicClosure ℚ`. -/
theorem nonvacuity_coefficients_algebraicClosure_rat :
    let K := AlgebraicClosure ℚ
    let F₀ : K[X] := Polynomial.X ^ 4 + Polynomial.X + 1
    let F₁ : K[X] := Polynomial.X ^ 3 + Polynomial.X + 1
    let F₂ : K[X] := Polynomial.X ^ 2 + 1
    let F : Fin 3 → K[X] := ![F₀, F₁, F₂]
    let δ : Fin 2 → ℕ := ![2, 1]
    F 0 ≠ 0 ∧ (∀ i : Fin 2, (F i.succ).natDegree ≤ (F 0).natDegree) ∧
      ∃ hδ : ∑ i : Fin 2, δ i ≤ (F 0).natDegree,
        δ ≠ 0 ∧ 0 ≤ deltaZero F δ ∧ deltaZero F δ = 1 ∧
          subresultantPoly F δ = (sylvesterSubresMatrix F δ hδ).det ∧
          subresultantPoly F δ = (barnettSubresMatrix F δ hδ).det ∧
          subresultantPoly F δ = (bezoutSubresMatrix F δ hδ).det := by
  intro K F₀ F₁ F₂ F δ
  have hF0_eq : F₀ = Polynomial.C (1 : K) * Polynomial.X ^ 4 + Polynomial.C 0 * Polynomial.X ^ 3 +
      Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
    dsimp [F₀]; simp
  have hF1_eq : F₁ = Polynomial.C (1 : K) * Polynomial.X ^ 3 + Polynomial.C 0 * Polynomial.X ^ 2 +
      Polynomial.C 1 * Polynomial.X + Polynomial.C 1 := by
    dsimp [F₁]; simp
  have hF2_eq : F₂ = Polynomial.C (1 : K) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
      Polynomial.C 1 := by
    dsimp [F₂]; simp
  have h4 := natDegree_add_lt_four_aux (1 : K) 0 0 1 1 one_ne_zero
  dsimp only at h4
  have hdeg₀ : (F 0).natDegree = 4 := by
    change F₀.natDegree = 4
    rw [hF0_eq]
    exact h4.1
  have hlc₀ : (F 0).leadingCoeff = 1 := by
    change F₀.leadingCoeff = 1
    rw [hF0_eq]
    exact h4.2
  have hdeg₁ : (F 1).natDegree = 3 := by
    change F₁.natDegree = 3
    rw [hF1_eq]
    exact natDegree_cubic_aux (1 : K) 0 1 1 one_ne_zero
  have hdeg₂ : (F 2).natDegree ≤ 2 := by
    change F₂.natDegree ≤ 2
    rw [hF2_eq]
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp))
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      (Polynomial.natDegree_C_mul_X_pow_le (1 : K) 2) (by simp))
  have hF₀_ne : F 0 ≠ 0 := by
    intro h0; rw [h0, Polynomial.natDegree_zero] at hdeg₀; omega
  have hdeg_le : ∀ i : Fin 2, (F i.succ).natDegree ≤ (F 0).natDegree := by
    intro i; fin_cases i
    · change (F 1).natDegree ≤ (F 0).natDegree; omega
    · change (F 2).natDegree ≤ (F 0).natDegree; omega
  have hδ : ∑ i : Fin 2, δ i ≤ (F 0).natDegree := by
    have hsum : ∑ i : Fin 2, δ i = 3 := by simp [δ, Fin.sum_univ_two]
    rw [hsum, hdeg₀]
    decide
  have hδ_ne : δ ≠ 0 := by
    intro h0; have := congrFun h0 0; simp [δ] at this
  have hsum_int : ∑ i : Fin 2, (δ i : ℤ) = 3 := by simp [δ, Fin.sum_univ_two]
  have hdz : deltaZero F δ = 1 := by
    apply le_antisymm
    · rw [deltaZero_le_iff, hsum_int, Fin.forall_fin_two]
      refine ⟨by omega, ?_, ?_⟩
      · have hF0 : (F 0).natDegree = 4 := hdeg₀
        have hF1 : (F (0 : Fin 2).succ).natDegree = 3 := hdeg₁
        have hd0 : δ 0 = 2 := rfl
        omega
      · have hF0 : (F 0).natDegree = 4 := hdeg₀
        have hF2 : (F (1 : Fin 2).succ).natDegree ≤ 2 := hdeg₂
        have hd1 : δ 1 = 1 := rfl
        omega
    · have hle := le_deltaZero_succ F δ 0
      have hF0 : (F 0).natDegree = 4 := hdeg₀
      have hF1 : (F (0 : Fin 2).succ).natDegree = 3 := hdeg₁
      have hd0 : δ 0 = 2 := rfl
      omega
  have h0 : 0 ≤ deltaZero F δ := by rw [hdz]; decide
  have hsyl := thm_coefficients_sylvester_of_nonneg F hF₀_ne δ hδ hδ_ne h0
  have hsyl_sgn : (-1 : K[X]) ^ ((F 0).natDegree * (deltaZero F δ).toNat) = 1 := by
    rw [hdeg₀, hdz]
    norm_num
  rw [hsyl_sgn, one_mul] at hsyl
  have hbar := thm_coefficients_barnett F hF₀_ne δ hδ hδ_ne
  rw [hlc₀, one_zpow, Polynomial.C_1, one_mul] at hbar
  have hbez := thm_coefficients_bezout F hF₀_ne hdeg_le δ hδ hδ_ne
  rw [hlc₀, one_zpow, Polynomial.C_1, one_mul] at hbez
  exact ⟨hF₀_ne, hdeg_le, hδ, hδ_ne, h0, hdz, hsyl, hbar, hbez⟩

end Papers.arxiv_2112_15370

end
