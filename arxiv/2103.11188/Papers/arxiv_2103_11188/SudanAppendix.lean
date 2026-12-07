module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabella Panaccione, "Attaining Sudan's
   decoding radius with no genus penalty for algebraic geometry codes", arXiv:2103.11188 (v2),
   https://arxiv.org/abs/2103.11188. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_11188.Defs

import Mathlib.Tactic.FinCases

/-!
# Appendix A: Decoding Radius of Sudan's Algorithm and Modified Linear System

This module formalizes Appendix A (`\label{appendixSudan}`, `ms.tex:1024–1053`) of Isabella
Panaccione, *"Attaining Sudan's decoding radius with no genus penalty for algebraic geometry
codes"* (`arXiv:2103.11188v2`).

## Main declarations

- `Papers.arxiv_2103_11188.sudanOriginalPoly`,
  `Papers.arxiv_2103_11188.sudanOriginalEvalMap`: bivariate interpolation polynomial
  `Q(Y) = ∑_{i=0}^ℓ Q_i Y^i` with `Q_i ∈ L(F₀ - i • G)` and its evaluation map at `{(P_j, y_j)}`.
- `Papers.arxiv_2103_11188.sudanOriginal_nontrivial_of_radius_bound`: existence of a nonzero
  original Sudan solution under `\label{rayon_base_m=1}` (`ms.tex:1037`).
- `Papers.arxiv_2103_11188.sudanModifiedPoly`,
  `Papers.arxiv_2103_11188.sudanModifiedEvalMap`,
  `Papers.arxiv_2103_11188.sudanModified_to_original`: modified Sudan polynomial
  `Q̃(Y) = ∑_{i=0}^{ℓ-1} Q̃_i Y^i` with `Q̃_i ∈ L(F₀ - (i + 1) • G)` vanishing on error
  positions `I = {j | e j ≠ 0}`, and factorization `Q(Y) = (Y - f_c) Q̃(Y)` solving the
  original system (`ms.tex:1040–1049`).
- `Papers.arxiv_2103_11188.sudanModified_nontrivial_of_radius_bound`,
  `Papers.arxiv_2103_11188.sudan_radius_comparison`: improved modified Sudan decoding radius
  (`ms.tex:1051`) and algebraic comparison with `\label{rayon_base_m=1}`, `ms.tex:494`, and
  `\label{dec_rad}` (`ms.tex:904`).

## Source correspondence

- `ms.tex` (`arXiv:2103.11188v2`):
  - Appendix A (`ms.tex:1024–1053`):
    `sudanOriginalPoly`, `sudanOriginalEvalMap`, `sudanOriginal_nontrivial_of_radius_bound`,
    `sudanModifiedPoly`, `sudanModifiedEvalMap`, `sudanModified_to_original`,
    `sudanModified_nontrivial_of_radius_bound`.
  - Section 3 (`ms.tex:494`) and Section 4 (`ms.tex:904`): `sudan_radius_comparison`.

## Formalization Notes

None in Appendix A (`ms.tex:1024–1053`). For `ℓ = 2`, `ms.tex:494` writes the slightly stricter
conservative formula `(2n - 3 deg G - 2)/3 - (2/3)g`, which implies the `ℓ = 2` instance of
`ms.tex:1051`.
-/

public section

namespace Papers.arxiv_2103_11188

open scoped BigOperators
open Polynomial TauCeti TauCeti.AlgebraicGeometry TauCeti.Divisor

section AppendixSudan

variable {k F ι : Type*} [Field k] [Field F] [Algebra k F]

/-- Subtracting a multiple of a divisor avoiding `P` preserves vanishing on `P`. -/
private lemma coeff_sub_nsmul_eq_zero {P : ι → Place k F} {A B : Divisor k F}
    (hA : ∀ j, A.coeff (P j) = 0) (hB : ∀ j, B.coeff (P j) = 0) (m : ℕ) (j : ι) :
    (A - m • B).coeff (P j) = 0 := by
  rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hA j, hB j, mul_zero, sub_zero]

private lemma goppaEvalLinearMap_congr_val {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1)
    {A B : Divisor k F} (hA : ∀ j, A.coeff (P j) = 0) (hB : ∀ j, B.coeff (P j) = 0)
    (a : riemannRochSpace A) (b : riemannRochSpace B) (hab : a.1 = b.1) (j : ι) :
    goppaEvalLinearMap hP hA a j = goppaEvalLinearMap hP hB b j := by
  rw [goppaEvalLinearMap_apply, goppaEvalLinearMap_apply]
  exact congrArg ((P j).evalAtRational (hP j)) (Subtype.ext hab)

private lemma two_mul_sum_range_eq (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
    ring

/-! ### Part 1: Original Sudan System (`ms.tex:1030–1038`) -/

/-- Bivariate interpolation polynomial `Q(Y) = ∑_{i=0}^ℓ Q_i Y^i ∈ F[Y]` associated to a family
`Q : (i : Fin (ℓ + 1)) → L(F₀ - i • G)` (`ms.tex:1030`). -/
noncomputable def sudanOriginalPoly {F₀ G : Divisor k F} {ℓ : ℕ}
    (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) : Polynomial F :=
  ∑ i : Fin (ℓ + 1), Polynomial.C (Q i).1 * Polynomial.X ^ i.1

/-- Unapplied definitional equality for `sudanOriginalPoly`. -/
theorem sudanOriginalPoly_def {F₀ G : Divisor k F} {ℓ : ℕ}
    (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) :
    sudanOriginalPoly Q =
      ∑ i : Fin (ℓ + 1), Polynomial.C (Q i).1 * Polynomial.X ^ i.1 :=
  (rfl)

@[simp]
theorem sudanOriginalPoly_coeff {F₀ G : Divisor k F} {ℓ : ℕ}
    (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) (i : Fin (ℓ + 1)) :
    (sudanOriginalPoly Q).coeff i.1 = (Q i).1 := by
  rw [sudanOriginalPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hmi
    simp [Fin.val_inj.ne.mpr hmi.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem sudanOriginalPoly_eq_zero_iff {F₀ G : Divisor k F} {ℓ : ℕ}
    (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) :
    sudanOriginalPoly Q = 0 ↔ Q = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun p : Polynomial F ↦ p.coeff i.1) h
    simpa [sudanOriginalPoly_coeff Q i] using hc
  · subst h; simp [sudanOriginalPoly]

/-- Linear system `(Q_0, ..., Q_ℓ) ↦ (Q(P_j, y_j))_{j : ι}` for the original Sudan problem
(`ms.tex:1033–1035`). -/
noncomputable def sudanOriginalEvalMap {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1)
    {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0)
    (y : ι → k) (ℓ : ℕ) :
    ((i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) →ₗ[k] (ι → k) where
  toFun Q j :=
    ∑ i : Fin (ℓ + 1),
      goppaEvalLinearMap hP
        (fun r ↦ by rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hF₀ r, hG r,
          mul_zero, sub_zero])
        (Q i) j * y j ^ i.1
  map_add' Q₁ Q₂ := by
    ext j
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a Q := by
    ext j
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem sudanOriginalEvalMap_apply {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1)
    {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0)
    (y : ι → k) (ℓ : ℕ) (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) (j : ι) :
    sudanOriginalEvalMap hP hF₀ hG y ℓ Q j =
      ∑ i : Fin (ℓ + 1),
        goppaEvalLinearMap hP
          (fun r ↦ by rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hF₀ r, hG r,
            mul_zero, sub_zero])
          (Q i) j * y j ^ i.1 :=
  (rfl)

/-- **Original Sudan decoding radius (`\label{rayon_base_m=1}`, `ms.tex:1035–1038`)**:
when `deg F₀ = n - t - 1` and `2(ℓ + 1)t ≤ 2nℓ - ℓ(ℓ + 1) deg G - 2 - 2(ℓ + 1)g`, the number
of unknowns `∑_{i=0}^ℓ ℓ(F₀ - iG)` strictly exceeds `n`, yielding a nonzero polynomial `Q`
solving `(i)–(ii)`. -/
theorem sudanOriginal_nontrivial_of_radius_bound [Fintype ι] (hF : IsFunctionField k F)
    {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1) {F₀ G : Divisor k F}
    (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0) (y : ι → k) {ℓ t : ℕ}
    (hF₀deg : F₀.degree = (Fintype.card ι : ℤ) - (t : ℤ) - 1)
    (hrad : 2 * ((ℓ : ℤ) + 1) * (t : ℤ) ≤
      2 * (Fintype.card ι : ℤ) * (ℓ : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 -
        2 * ((ℓ : ℤ) + 1) * (genus k F : ℤ)) :
    (Fintype.card ι : ℤ) < ∑ i : Fin (ℓ + 1), ((F₀ - i.1 • G).dim : ℤ) ∧
      ∃ Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G),
        Q ≠ 0 ∧ sudanOriginalPoly Q ≠ 0 ∧
          Q ∈ LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ) := by
  have hrr_sum :
      ∑ i : Fin (ℓ + 1),
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - (i.1 : ℤ) * G.degree) ≤
        ∑ i : Fin (ℓ + 1), ((F₀ - i.1 • G).dim : ℤ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrr := degree_sub_genus_add_one_le_dim hF (F₀ - i.1 • G)
    rw [map_sub, map_nsmul, nsmul_eq_mul, hF₀deg] at hrr
    omega
  have hsum_eval :
      ∑ i : Fin (ℓ + 1),
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - (i.1 : ℤ) * G.degree) =
        ((ℓ : ℤ) + 1) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) -
          (∑ i ∈ Finset.range (ℓ + 1), (i : ℤ)) * G.degree := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_succ, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range]
  have h2sum := two_mul_sum_range_eq (ℓ + 1)
  have hcast : ((ℓ + 1 : ℕ) : ℤ) * (((ℓ + 1 : ℕ) : ℤ) - 1) = ((ℓ : ℤ) + 1) * (ℓ : ℤ) := by
    push_cast; ring
  rw [hcast] at h2sum
  have h2_sum_eval :
      2 * ∑ i : Fin (ℓ + 1),
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - (i.1 : ℤ) * G.degree) =
        2 * ((ℓ : ℤ) + 1) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) -
          (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree := by
    rw [hsum_eval, mul_sub, mul_assoc]
    linear_combination -G.degree * h2sum
  have hlt : (Fintype.card ι : ℤ) < ∑ i : Fin (ℓ + 1), ((F₀ - i.1 • G).dim : ℤ) := by
    linarith
  have hfin_dom : FiniteDimensional k ((i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) :=
    have _ := fun i : Fin (ℓ + 1) ↦ finiteDimensional_riemannRochSpace hF (F₀ - i.1 • G)
    inferInstance
  have hdim_dom :
      Module.finrank k ((i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)) =
        ∑ i : Fin (ℓ + 1), (F₀ - i.1 • G).dim := by
    have _ := fun i : Fin (ℓ + 1) ↦ finiteDimensional_riemannRochSpace hF (F₀ - i.1 • G)
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Divisor.dim_def (F₀ - i.1 • G)).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker (sudanOriginalEvalMap hP hF₀ hG y ℓ)
  have hrange : Module.finrank k (LinearMap.range (sudanOriginalEvalMap hP hF₀ hG y ℓ)) ≤
      Fintype.card ι :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fintype_fun_eq_card k)
  have hker_pos : 0 < Module.finrank k (LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ)) := by
    have hlt_nat : Fintype.card ι < ∑ i : Fin (ℓ + 1), (F₀ - i.1 • G).dim := by exact_mod_cast hlt
    omega
  have hker_ne : LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨Q, hQmem, hQ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  exact ⟨hlt, Q, hQ0, (sudanOriginalPoly_eq_zero_iff Q).ne.mpr hQ0, hQmem⟩

/-! ### Part 2: Modified Sudan System and Lifting (`ms.tex:1040–1052`) -/

/-- Bivariate factor polynomial `Q̃(Y) = ∑_{i=0}^{ℓ-1} Q̃_i Y^i ∈ F[Y]` associated to a family
`Q̃ : (i : Fin ℓ) → L(F₀ - (i + 1) • G)` (`ms.tex:1044`). -/
noncomputable def sudanModifiedPoly {F₀ G : Divisor k F} {ℓ : ℕ}
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) : Polynomial F :=
  ∑ i : Fin ℓ, Polynomial.C (Qt i).1 * Polynomial.X ^ i.1

/-- Unapplied definitional equality for `sudanModifiedPoly`. -/
theorem sudanModifiedPoly_def {F₀ G : Divisor k F} {ℓ : ℕ}
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) :
    sudanModifiedPoly Qt = ∑ i : Fin ℓ, Polynomial.C (Qt i).1 * Polynomial.X ^ i.1 :=
  (rfl)

@[simp]
theorem sudanModifiedPoly_coeff {F₀ G : Divisor k F} {ℓ : ℕ}
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) (i : Fin ℓ) :
    (sudanModifiedPoly Qt).coeff i.1 = (Qt i).1 := by
  rw [sudanModifiedPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro m _ hmi
    simp [Fin.val_inj.ne.mpr hmi.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem sudanModifiedPoly_eq_zero_iff {F₀ G : Divisor k F} {ℓ : ℕ}
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) :
    sudanModifiedPoly Qt = 0 ↔ Qt = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ Subtype.ext ?_, fun h ↦ ?_⟩
  · have hc := congrArg (fun p : Polynomial F ↦ p.coeff i.1) h
    simpa [sudanModifiedPoly_coeff Qt i] using hc
  · subst h; simp [sudanModifiedPoly]

/-- Linear system `(Q̃_0, ..., Q̃_{ℓ-1}) ↦ (Q̃(P_j, y_j))_{j ∈ supp(e)}` for the modified Sudan
problem (`ms.tex:1046–1049`). -/
noncomputable def sudanModifiedEvalMap {P : ι → Place k F}
    (hP : ∀ j, (P j).degree = 1) {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0)
    (hG : ∀ j, G.coeff (P j) = 0) (e y : ι → k) (ℓ : ℕ) :
    ((i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) →ₗ[k] ({j : ι // e j ≠ 0} → k) where
  toFun Qt j :=
    ∑ i : Fin ℓ,
      goppaEvalLinearMap hP
        (fun r ↦ by rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hF₀ r, hG r,
          mul_zero, sub_zero])
        (Qt i) j.1 * y j.1 ^ i.1
  map_add' Qt₁ Qt₂ := by
    ext j
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  map_smul' a Qt := by
    ext j
    simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem sudanModifiedEvalMap_apply {P : ι → Place k F}
    (hP : ∀ j, (P j).degree = 1) {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0)
    (hG : ∀ j, G.coeff (P j) = 0) (e y : ι → k) (ℓ : ℕ)
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) (j : {j : ι // e j ≠ 0}) :
    sudanModifiedEvalMap hP hF₀ hG e y ℓ Qt j =
      ∑ i : Fin ℓ,
        goppaEvalLinearMap hP
          (fun r ↦ by rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_nsmul, hF₀ r, hG r,
            mul_zero, sub_zero])
          (Qt i) j.1 * y j.1 ^ i.1 :=
  (rfl)

/-- **Modified-to-original Sudan bridge (`ms.tex:1040–1049`)**: given `fc ∈ L(G)` evaluating to
`c` and `y = c + e`, multiplying any modified candidate `Q̃(Y)` by `Y - f_c` produces an explicit
original candidate `Q(Y) = (Y - f_c) Q̃(Y)` with `Q_i ∈ L(F₀ - iG)`. Moreover, `Q̃ ≠ 0` gives
`Q ≠ 0`, and if `Q̃` vanishes at `(P_j, y_j)` for all `j ∈ supp(e)`, then `Q` vanishes at
`(P_j, y_j)` for all `j : ι`. -/
theorem sudanModified_to_original {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1)
    {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0)
    {fc : riemannRochSpace G} {y c e : ι → k} (hfc : goppaEvalLinearMap hP hG fc = c)
    (hy : y = c + e) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) :
    ∃ Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G),
      sudanOriginalPoly Q = (Polynomial.X - Polynomial.C fc.1) * sudanModifiedPoly Qt ∧
      (Qt ≠ 0 → Q ≠ 0 ∧ sudanOriginalPoly Q ≠ 0) ∧
      (Qt ∈ LinearMap.ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ) →
        Q ∈ LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ)) := by
  have hGmul : ∀ (i : Fin ℓ),
      fc.1 * (Qt i).1 ∈ riemannRochSpace (F₀ - i.1 • G) := fun i ↦ by
    have hdiv : G + (F₀ - (i.1 + 1) • G) = F₀ - i.1 • G := by
      rw [add_nsmul, one_nsmul]; abel
    exact hdiv ▸ mul_mem_riemannRochSpace_add fc.2 (Qt i).2
  let Qcoeff : ℕ → F := fun i ↦
    (if h0 : 0 < i ∧ i - 1 < ℓ then (Qt ⟨i - 1, h0.2⟩).1 else 0) -
      (if h1 : i < ℓ then fc.1 * (Qt ⟨i, h1⟩).1 else 0)
  have hQmem : ∀ i : Fin (ℓ + 1), Qcoeff i.1 ∈ riemannRochSpace (F₀ - i.1 • G) := by
    intro i
    dsimp only [Qcoeff]
    refine sub_mem ?_ ?_
    · split_ifs with h0
      · have hsub : i.1 - 1 + 1 = i.1 := by omega
        simpa [hsub] using (Qt ⟨i.1 - 1, h0.2⟩).2
      · exact zero_mem _
    · split_ifs with h1
      · exact hGmul ⟨i.1, h1⟩
      · exact zero_mem _
  let Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G) := fun i ↦ ⟨Qcoeff i.1, hQmem i⟩
  have hpoly_eq :
      sudanOriginalPoly Q = (Polynomial.X - Polynomial.C fc.1) * sudanModifiedPoly Qt := by
    have hprod :
        (Polynomial.X - Polynomial.C fc.1) * sudanModifiedPoly Qt =
          ∑ i : Fin ℓ, Polynomial.C (Qt i).1 * Polynomial.X ^ (i.1 + 1) -
            ∑ i : Fin ℓ, Polynomial.C (fc.1 * (Qt i).1) * Polynomial.X ^ i.1 := by
      rw [sub_mul, sudanModifiedPoly_def, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_comm Polynomial.X (Polynomial.C (Qt i).1), mul_assoc, ← pow_succ']
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, ← map_mul]
    rw [hprod]
    ext n
    rw [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hn : n < ℓ + 1
    · rw [sudanOriginalPoly_coeff Q ⟨n, hn⟩]
      dsimp only [Q, Qcoeff]
      congr 1
      · split_ifs with h0
        · rw [Finset.sum_eq_single ⟨n - 1, h0.2⟩]
          · simp [show n - 1 + 1 = n by omega]
          · intro i _ hi
            have h0_1 : 0 < n := h0.1
            have hne : n ≠ i.1 + 1 := fun heq ↦ hi (Fin.ext (by dsimp; omega))
            simp [hne]
          · intro hi
            exact absurd (Finset.mem_univ _) hi
        · symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : n ≠ i.1 + 1 := by omega
          simp [hne]
      · split_ifs with h1
        · rw [Finset.sum_eq_single ⟨n, h1⟩]
          · simp
          · intro i _ hi
            have hne : n ≠ i.1 := fun heq ↦ hi (Fin.ext heq.symm)
            simp [hne]
          · intro hi
            exact absurd (Finset.mem_univ _) hi
        · symm
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hne : n ≠ i.1 := by omega
          simp [hne]
    · rw [sudanOriginalPoly_def, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_zero (fun i _ ↦ by simp [show n ≠ i.1 by omega]),
        Finset.sum_eq_zero (fun i _ ↦ by simp [show n ≠ i.1 + 1 by omega]),
        Finset.sum_eq_zero (fun i _ ↦ by simp [show n ≠ i.1 by omega]), sub_zero]
  have hnz : Qt ≠ 0 → Q ≠ 0 ∧ sudanOriginalPoly Q ≠ 0 := by
    intro hQt0
    have hmp0 : sudanModifiedPoly Qt ≠ 0 := (sudanModifiedPoly_eq_zero_iff Qt).ne.mpr hQt0
    have hop0 : sudanOriginalPoly Q ≠ 0 := by
      rw [hpoly_eq]
      exact mul_ne_zero (Polynomial.X_sub_C_ne_zero fc.1) hmp0
    exact ⟨(sudanOriginalPoly_eq_zero_iff Q).ne.mp hop0, hop0⟩
  have hker : Qt ∈ LinearMap.ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ) →
      Q ∈ LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ) := by
    intro hQt_ker
    rw [LinearMap.mem_ker] at hQt_ker ⊢
    ext j
    rw [Pi.zero_apply, sudanOriginalEvalMap_apply]
    have hsplit_eval :
        (y j - c j) *
            ∑ i : Fin ℓ,
              goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j *
                y j ^ i.1 =
          ∑ i : Fin ℓ,
              goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j *
                y j ^ (i.1 + 1) -
            ∑ i : Fin ℓ,
              (c j *
                goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j) *
                y j ^ i.1 := by
      rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [pow_succ]; ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    have hev_prod : ∀ i : Fin ℓ,
        goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG i.1)
            ⟨fc.1 * (Qt i).1, hGmul i⟩ j =
          c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j := by
      intro i
      have hdiv : G + (F₀ - (i.1 + 1) • G) = F₀ - i.1 • G := by
        rw [add_nsmul, one_nsmul]; abel
      have hdiv_c : ∀ r, (G + (F₀ - (i.1 + 1) • G)).coeff (P r) = 0 := fun r ↦ by
        rw [hdiv]; exact coeff_sub_nsmul_eq_zero hF₀ hG i.1 r
      have hm := goppaEvalLinearMap_mul hP hG (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1))
        hdiv_c fc (Qt i)
      have hm_j := congrFun hm j
      rw [Pi.mul_apply, hfc] at hm_j
      exact (goppaEvalLinearMap_congr_val hP (coeff_sub_nsmul_eq_zero hF₀ hG i.1) hdiv_c
        ⟨fc.1 * (Qt i).1, hGmul i⟩
        ⟨fc.1 * (Qt i).1, mul_mem_riemannRochSpace_add fc.2 (Qt i).2⟩ rfl j).trans hm_j.symm
    have hev0 : goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG 0) (Q 0) j =
        -(c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG 1) (Qt ⟨0, hℓ⟩) j) := by
      let negProd : riemannRochSpace (F₀ - (⟨0, hℓ⟩ : Fin ℓ).1 • G) :=
        -⟨fc.1 * (Qt ⟨0, hℓ⟩).1, hGmul ⟨0, hℓ⟩⟩
      have hQ0 : (Q 0).1 = negProd.1 := by
        change Qcoeff (0 : Fin (ℓ + 1)).1 = -(fc.1 * (Qt ⟨0, hℓ⟩).1)
        have hℓ0 : 0 < ℓ := hℓ
        simp [Qcoeff, hℓ0]
      refine (goppaEvalLinearMap_congr_val hP
        (coeff_sub_nsmul_eq_zero hF₀ hG (0 : Fin (ℓ + 1)).1)
        (coeff_sub_nsmul_eq_zero hF₀ hG (⟨0, hℓ⟩ : Fin ℓ).1) (Q 0) negProd hQ0 j).trans ?_
      change goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (⟨0, hℓ⟩ : Fin ℓ).1)
        (-⟨fc.1 * (Qt ⟨0, hℓ⟩).1, hGmul ⟨0, hℓ⟩⟩) j = _
      rw [map_neg, Pi.neg_apply, hev_prod ⟨0, hℓ⟩]
    have hev_succ : ∀ i : Fin ℓ,
        goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG i.succ.1) (Q i.succ) j =
          goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j -
            if hsucc : i.1 + 1 < ℓ then
              c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1 + 1))
                (Qt ⟨i.1 + 1, hsucc⟩) j
            else 0 := by
      intro i
      by_cases hsucc : i.1 + 1 < ℓ
      · let prodSub : riemannRochSpace (F₀ - (i.1 + 1) • G) :=
          ⟨fc.1 * (Qt ⟨i.1 + 1, hsucc⟩).1, hGmul ⟨i.1 + 1, hsucc⟩⟩
        let Qdiff : riemannRochSpace (F₀ - (i.1 + 1) • G) := Qt i - prodSub
        have hQi_val : (Q i.succ).1 = Qdiff.1 := by
          change Qcoeff (i.1 + 1) = (Qt i).1 - fc.1 * (Qt ⟨i.1 + 1, hsucc⟩).1
          simp [Qcoeff, hsucc]
        refine (goppaEvalLinearMap_congr_val hP
          (coeff_sub_nsmul_eq_zero hF₀ hG i.succ.1)
          (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Q i.succ) Qdiff hQi_val j).trans ?_
        rw [map_sub, Pi.sub_apply]
        split_ifs
        congr 1
        exact hev_prod ⟨i.1 + 1, hsucc⟩
      · have hQi_val : (Q i.succ).1 = (Qt i).1 := by
          change Qcoeff (i.1 + 1) = (Qt i).1
          simp [Qcoeff, hsucc]
        refine (goppaEvalLinearMap_congr_val hP
          (coeff_sub_nsmul_eq_zero hF₀ hG i.succ.1)
          (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Q i.succ) (Qt i) hQi_val j).trans ?_
        split_ifs
        rw [sub_zero]
    have hsum_eq :
        ∑ i : Fin (ℓ + 1),
            goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG i.1) (Q i) j * y j ^ i.1 =
          (y j - c j) *
            ∑ i : Fin ℓ,
              goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j *
                y j ^ i.1 := by
      have h0pow : y j ^ (0 : Fin (ℓ + 1)).1 = 1 := by simp only [Fin.val_zero, pow_zero]
      have hev0' :
          goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (0 : Fin (ℓ + 1)).1) (Q 0) j =
            -(c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG 1) (Qt ⟨0, hℓ⟩) j) :=
        hev0
      have hsum_succ :
          ∑ i : Fin ℓ,
              goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG i.succ.1) (Q i.succ) j *
                y j ^ i.succ.1 =
            ∑ i : Fin ℓ,
              (goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j -
                if hsucc : i.1 + 1 < ℓ then
                  c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1 + 1))
                    (Qt ⟨i.1 + 1, hsucc⟩) j
                else 0) * y j ^ (i.1 + 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hev_succ i, Fin.val_succ]
      rw [Fin.sum_univ_succ, h0pow, mul_one, hev0', hsum_succ, hsplit_eval]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      let g : ℕ → k := fun n ↦
        if hn : n < ℓ then
          (c j *
            goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (n + 1)) (Qt ⟨n, hn⟩) j) *
            y j ^ n
        else 0
      have hm : ℓ - 1 + 1 = ℓ := Nat.sub_add_cancel hℓ
      have hC_eq :
          ∑ i : Fin ℓ,
              (c j *
                goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j) *
                y j ^ i.1 =
            ∑ n ∈ Finset.range (ℓ - 1), g (n + 1) + g 0 := by
        have hterm :
            ∑ i : Fin ℓ,
                (c j *
                  goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1)) (Qt i) j) *
                  y j ^ i.1 =
              ∑ i : Fin ℓ, g i.1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [g]
          split_ifs with hi
          · rfl
          · exact absurd i.2 hi
        rw [hterm, Fin.sum_univ_eq_sum_range g]
        conv_lhs => rw [← hm, Finset.sum_range_succ']
      have hB_eq :
          ∑ i : Fin ℓ,
              (if hsucc : i.1 + 1 < ℓ then
                c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1 + 1))
                  (Qt ⟨i.1 + 1, hsucc⟩) j
              else 0) * y j ^ (i.1 + 1) =
            ∑ n ∈ Finset.range (ℓ - 1), g (n + 1) := by
        have hterm :
            ∑ i : Fin ℓ,
                (if hsucc : i.1 + 1 < ℓ then
                  c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG (i.1 + 1 + 1))
                    (Qt ⟨i.1 + 1, hsucc⟩) j
                else 0) * y j ^ (i.1 + 1) =
              ∑ i : Fin ℓ, g (i.1 + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hsucc : i.1 + 1 < ℓ <;> simp [g, hsucc]
        rw [hterm, Fin.sum_univ_eq_sum_range (fun n ↦ g (n + 1))]
        conv_lhs => rw [← hm, Finset.sum_range_succ]
        have hg_top : g (ℓ - 1 + 1) = 0 := by
          dsimp only [g]
          split_ifs with htop
          · omega
          · rfl
        rw [hg_top, add_zero]
      have hg0 :
          g 0 = c j * goppaEvalLinearMap hP (coeff_sub_nsmul_eq_zero hF₀ hG 1) (Qt ⟨0, hℓ⟩) j := by
        dsimp only [g]
        split_ifs with h0
        · rw [pow_zero, mul_one]
        · exact absurd hℓ h0
      rw [hC_eq, hB_eq, hg0]
      ring
    rw [hsum_eq]
    by_cases hej : e j = 0
    · have hyc : y j - c j = 0 := by rw [hy, Pi.add_apply, hej, add_zero, sub_self]
      rw [hyc, zero_mul]
    · have hqj := congrFun hQt_ker ⟨j, hej⟩
      rw [sudanModifiedEvalMap_apply, Pi.zero_apply] at hqj
      rw [hqj, mul_zero]
  exact ⟨Q, hpoly_eq, hnz, hker⟩

/-- **Modified Sudan decoding radius (`ms.tex:1049–1052`)**:
when `deg F₀ = n - t - 1`, `IsReceivedWord (goppaEvalCode hP hG) y c e t`, `1 ≤ ℓ`, and
`2(ℓ + 1)t ≤ 2nℓ - ℓ(ℓ + 1) deg G - 2 - 2ℓg`, the modified system has `t < ∑_{i=1}^ℓ ℓ(F₀ - iG)`,
producing a nonzero modified solution `Q̃` and hence a nonzero lifted original Sudan solution
`Q(Y) = (Y - f_c) Q̃(Y)` solving `(i)–(ii)`. -/
theorem sudanModified_nontrivial_of_radius_bound [Fintype ι] [DecidableEq k]
    (hF : IsFunctionField k F) {P : ι → Place k F} (hP : ∀ j, (P j).degree = 1)
    {F₀ G : Divisor k F} (hF₀ : ∀ j, F₀.coeff (P j) = 0) (hG : ∀ j, G.coeff (P j) = 0)
    {y c e : ι → k} {ℓ t : ℕ} (hℓ : 1 ≤ ℓ)
    (hy : IsReceivedWord (goppaEvalCode hP hG) y c e t)
    (hF₀deg : F₀.degree = (Fintype.card ι : ℤ) - (t : ℤ) - 1)
    (hrad : 2 * ((ℓ : ℤ) + 1) * (t : ℤ) ≤
      2 * (Fintype.card ι : ℤ) * (ℓ : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree - 2 -
        2 * (ℓ : ℤ) * (genus k F : ℤ)) :
    (t : ℤ) < ∑ i : Fin ℓ, ((F₀ - (i.1 + 1) • G).dim : ℤ) ∧
      ∃ (Qt : (i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)),
        Qt ≠ 0 ∧ sudanModifiedPoly Qt ≠ 0 ∧
        Qt ∈ LinearMap.ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ) ∧
        ∃ (fc : riemannRochSpace G)
          (Q : (i : Fin (ℓ + 1)) → riemannRochSpace (F₀ - i.1 • G)),
          goppaEvalLinearMap hP hG fc = c ∧
          sudanOriginalPoly Q = (Polynomial.X - Polynomial.C fc.1) * sudanModifiedPoly Qt ∧
          Q ≠ 0 ∧ sudanOriginalPoly Q ≠ 0 ∧
          Q ∈ LinearMap.ker (sudanOriginalEvalMap hP hF₀ hG y ℓ) := by
  rcases isReceivedWord_iff.mp hy with ⟨hc, hwt, hyce⟩
  obtain ⟨fc, hfc⟩ := mem_goppaEvalCode_iff.mp hc
  have hrr_sum :
      ∑ i : Fin ℓ,
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - ((i.1 : ℤ) + 1) * G.degree) ≤
        ∑ i : Fin ℓ, ((F₀ - (i.1 + 1) • G).dim : ℤ) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hrr := degree_sub_genus_add_one_le_dim hF (F₀ - (i.1 + 1) • G)
    rw [map_sub, map_nsmul, nsmul_eq_mul, hF₀deg, Nat.cast_succ] at hrr
    omega
  have hsum_eval :
      ∑ i : Fin ℓ,
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - ((i.1 : ℤ) + 1) * G.degree) =
        (ℓ : ℤ) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) -
          (∑ i ∈ Finset.range ℓ, ((i : ℤ) + 1)) * G.degree := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (f := fun i : ℕ ↦ (i : ℤ) + 1)]
  have h2sum_plus : 2 * ∑ i ∈ Finset.range ℓ, ((i : ℤ) + 1) = (ℓ : ℤ) * ((ℓ : ℤ) + 1) := by
    have h1 := two_mul_sum_range_eq ℓ
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      mul_add]
    linarith
  have h2_sum_eval :
      2 * ∑ i : Fin ℓ,
          (((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) - ((i.1 : ℤ) + 1) * G.degree) =
        2 * (ℓ : ℤ) * ((Fintype.card ι : ℤ) - (t : ℤ) - (genus k F : ℤ)) -
          (ℓ : ℤ) * ((ℓ : ℤ) + 1) * G.degree := by
    rw [hsum_eval, mul_sub, mul_assoc]
    linear_combination -G.degree * h2sum_plus
  have hlt : (t : ℤ) < ∑ i : Fin ℓ, ((F₀ - (i.1 + 1) • G).dim : ℤ) := by
    linarith
  have hfin_dom : FiniteDimensional k ((i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) :=
    have _ := fun i : Fin ℓ ↦ finiteDimensional_riemannRochSpace hF (F₀ - (i.1 + 1) • G)
    inferInstance
  have hdim_dom :
      Module.finrank k ((i : Fin ℓ) → riemannRochSpace (F₀ - (i.1 + 1) • G)) =
        ∑ i : Fin ℓ, (F₀ - (i.1 + 1) • G).dim := by
    have _ := fun i : Fin ℓ ↦ finiteDimensional_riemannRochSpace hF (F₀ - (i.1 + 1) • G)
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (Divisor.dim_def (F₀ - (i.1 + 1) • G)).symm
  have hcard_supp : Fintype.card {j : ι // e j ≠ 0} = t := by
    rw [Fintype.card_subtype, ← hwt, support_card_eq_hammingNorm]
  have hrn := LinearMap.finrank_range_add_finrank_ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ)
  have hrange : Module.finrank k (LinearMap.range (sudanModifiedEvalMap hP hF₀ hG e y ℓ)) ≤ t :=
    (Submodule.finrank_le _).trans_eq ((Module.finrank_fintype_fun_eq_card k).trans hcard_supp)
  have hker_pos : 0 < Module.finrank k (LinearMap.ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ)) := by
    have hlt_nat : t < ∑ i : Fin ℓ, (F₀ - (i.1 + 1) • G).dim := by exact_mod_cast hlt
    omega
  have hker_ne : LinearMap.ker (sudanModifiedEvalMap hP hF₀ hG e y ℓ) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hker_pos
    exact Nat.lt_irrefl 0 hker_pos
  obtain ⟨Qt, hQt_mem, hQt0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨Q, hpoly, hnz, hker⟩ := sudanModified_to_original hP hF₀ hG hfc hyce hℓ Qt
  obtain ⟨hQ0, hop0⟩ := hnz hQt0
  exact ⟨hlt, Qt, hQt0, (sudanModifiedPoly_eq_zero_iff Qt).ne.mpr hQt0, hQt_mem,
    fc, Q, hfc, hpoly, hQ0, hop0, hker hQt_mem⟩

/-- Algebraic radius comparisons (`ms.tex:494, 904, 1037, 1051`):
1. Original Sudan's bound (`ms.tex:1037`) implies Modified Sudan's bound (`ms.tex:1051`), saving
   `g / (ℓ + 1)`.
2. For `ℓ = 2`, the conservative bound `3t ≤ 2n - 3 dG - 2 - 2g` (`ms.tex:494`) implies the
   `ℓ = 2` modified Sudan bound (`ms.tex:1051`).
3. For `1 ≤ g`, Modified Sudan's bound (`ms.tex:1051`) implies the power-decoding radius bound
   (`ms.tex:904`), whose genus-free bound matches Sudan's formula without `-ℓg / (ℓ + 1)`. -/
theorem sudan_radius_comparison {ℓ : ℕ} (n g dG t : ℤ) (hg : 0 ≤ g) :
    (2 * ((ℓ : ℤ) + 1) * t ≤
        2 * n * (ℓ : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 - 2 * ((ℓ : ℤ) + 1) * g →
      2 * ((ℓ : ℤ) + 1) * t ≤
        2 * n * (ℓ : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 - 2 * (ℓ : ℤ) * g) ∧
    (3 * t ≤ 2 * n - 3 * dG - 2 - 2 * g →
      2 * ((2 : ℤ) + 1) * t ≤
        2 * n * 2 - 2 * ((2 : ℤ) + 1) * dG - 2 - 2 * 2 * g) ∧
    (1 ≤ g →
      2 * ((ℓ : ℤ) + 1) * t ≤
        2 * n * (ℓ : ℤ) - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 - 2 * (ℓ : ℤ) * g →
      2 * ((ℓ : ℤ) + 1) * t ≤
        2 * (ℓ : ℤ) * n - (ℓ : ℤ) * ((ℓ : ℤ) + 1) * dG - 2 * (ℓ : ℤ)) := by
  refine ⟨fun h ↦ by linarith, fun h ↦ by omega, fun hg1 h ↦ ?_⟩
  have hℓg : (ℓ : ℤ) ≤ (ℓ : ℤ) * g := le_mul_of_one_le_right (Nat.cast_nonneg ℓ) hg1
  linarith

end AppendixSudan

end Papers.arxiv_2103_11188
