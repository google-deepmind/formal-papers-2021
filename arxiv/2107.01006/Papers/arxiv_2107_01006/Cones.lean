module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2107_01006.Defs
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic

import PaperLib.FieldTheory.IsAlgClosed.Projective
import Mathlib.Algebra.CharP.IntermediateField

/-!
# Quadratic and Cubic Cones, Resultant Bounds, and Bounded-Degree Towers

This module proves the projective/cone intersection lemmas of G. N. Chebotarev's 1954 paper
"On the Problem of Resolvents" (`arXiv:2107.01006v2`) under standard Lean axioms:

- `AdmitsDegTower`, `.le`, `.trans`, `.mono`, `.to_admitsParamResolvent`: bounded-degree
  separable monic extension towers and resolvent lifting.
- `natDegree_resultant_le`: Sylvester degree bound `(resultant f g m n).natDegree ≤ m * n`.
- `exists_common_zero_three_vars`: nonzero common zero of two positive-degree 3-variable
  homogeneous forms over a tower of degree `≤ d₁ * d₂`.
- `lemma1_isAlgClosed`, `lemma1_tower`: Lemma 1 (`main.tex`
  lines 307–315) on `r`-dimensional common totally isotropic subspaces for `m ≥ 3r` (`deg ≤ 4`).
- `lemma2_isAlgClosed`, `lemma2_tower`: Lemma 2 (`main.tex` lines 317–347) on `2`-dimensional
  subspaces inside a homogeneous cubic cone for `m ≥ 5` (`deg ≤ 6`).

## Formalization notes

See `README.md#formalization-notes`. Lemmas 2.1 and 2.2 are proved directly on homogeneous
cone subspaces rather than affine dehomogenizations, with separability via minimal polynomials.
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial

section DegTower

/-- Finite tower of intermediate fields inside `Ω / k`, adjoining at each step a root of a monic
separable polynomial of degree between `1` and `D`. -/
inductive AdmitsDegTower (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] (D : ℕ) :
    IntermediateField k Ω → IntermediateField k Ω → Prop
  | refl (M : IntermediateField k Ω) : AdmitsDegTower k D M M
  | step {M M' : IntermediateField k Ω} {g : M[X]} (hg_mon : g.Monic) (hg_sep : g.Separable)
      (hg_pos : 1 ≤ g.natDegree) (hg_le : g.natDegree ≤ D) (β : Ω)
      (hβ : Polynomial.aeval β g = 0)
      (hrest : AdmitsDegTower k D (M ⊔ IntermediateField.adjoin k {β}) M') :
      AdmitsDegTower k D M M'

/-- Every bounded-degree tower `M ⟶ M'` induces an inclusion `M ≤ M'`. -/
theorem AdmitsDegTower.le {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {D : ℕ}
    {M M' : IntermediateField k Ω} (h : AdmitsDegTower k D M M') : M ≤ M' := by
  induction h with
  | refl => exact le_rfl
  | step _ _ _ _ _ _ _ ih => exact le_sup_left.trans ih

/-- Concatenation of bounded-degree towers. -/
theorem AdmitsDegTower.trans {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {D : ℕ}
    {M₁ M₂ M₃ : IntermediateField k Ω} (h₁₂ : AdmitsDegTower k D M₁ M₂)
    (h₂₃ : AdmitsDegTower k D M₂ M₃) : AdmitsDegTower k D M₁ M₃ := by
  induction h₁₂ with
  | refl => exact h₂₃
  | step hg_mon hg_sep hg_pos hg_le β hβ _ ih =>
    exact AdmitsDegTower.step hg_mon hg_sep hg_pos hg_le β hβ (ih h₂₃)

/-- Monotonicity of bounded-degree towers in the degree bound `D`. -/
theorem AdmitsDegTower.mono {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] {D₁ D₂ : ℕ}
    (hD : D₁ ≤ D₂) {M M' : IntermediateField k Ω} (h : AdmitsDegTower k D₁ M M') :
    AdmitsDegTower k D₂ M M' := by
  induction h with
  | refl M => exact AdmitsDegTower.refl M
  | step hg_mon hg_sep hg_pos hg_le β hβ _ ih =>
    exact AdmitsDegTower.step hg_mon hg_sep hg_pos (hg_le.trans hD) β hβ ih

/-- Lifts an `s`-parameter resolvent across a bounded-degree tower whenever every monic separable
step of degree at most `D` admits an `s`-parameter resolvent. -/
theorem AdmitsDegTower.to_admitsParamResolvent {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {D s : ℕ} {M M' : IntermediateField k Ω} (h : AdmitsDegTower k D M M')
    (hstep : ∀ {M₁ : IntermediateField k Ω} {g : M₁[X]},
      g.Monic → g.Separable → 1 ≤ g.natDegree → g.natDegree ≤ D →
        AdmitsParamResolvent k s M₁ g)
    {f : M[X]}
    (hf : AdmitsParamResolvent k s M' (f.map (IntermediateField.inclusion h.le).toRingHom)) :
    AdmitsParamResolvent k s M f := by
  induction h with
  | refl M =>
    have hid : (IntermediateField.inclusion (le_refl M)).toRingHom = RingHom.id M := rfl
    rwa [hid, Polynomial.map_id] at hf
  | @step M M' g hg_mon hg_sep hg_pos hg_le β hβ hrest ih =>
    let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {β}
    let f₁ : M₁[X] := f.map (IntermediateField.inclusion le_sup_left).toRingHom
    have hmap : f.map (IntermediateField.inclusion (le_sup_left.trans hrest.le)).toRingHom =
        f₁.map (IntermediateField.inclusion hrest.le).toRingHom := by
      rw [Polynomial.map_map]; rfl
    exact AdmitsParamResolvent.adjoin_root hg_mon hg_sep hg_pos
      (hstep hg_mon hg_sep hg_pos hg_le) β hβ (ih (hmap ▸ hf))

private lemma step_of_aeval_zero {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [Algebra k Ω]
    {D : ℕ} {M : IntermediateField k Ω} {g : M[X]} (hg0 : g ≠ 0) (hdeg : g.natDegree ≤ D)
    (β : Ω) (hβ : Polynomial.aeval β g = 0) :
    AdmitsDegTower k D M (M ⊔ IntermediateField.adjoin k {β}) := by
  have hlc : g.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hg0)
  have hg_mon : (C g.leadingCoeff⁻¹ * g).Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul hlc, coeff_C_mul, ← leadingCoeff,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg0)]
  have hβint : IsIntegral M β := ⟨_, hg_mon, by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_C]
    change algebraMap M Ω g.leadingCoeff⁻¹ * Polynomial.aeval β g = 0
    rw [hβ, mul_zero]⟩
  exact AdmitsDegTower.step (minpoly.monic hβint) (minpoly.irreducible hβint).separable
    (minpoly.natDegree_pos hβint)
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd M β hβ) hg0).trans hdeg)
    β (minpoly.aeval M β) (AdmitsDegTower.refl _)

private lemma exists_tower_root_of_pos_deg {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {D : ℕ} {M : IntermediateField k Ω} {g : M[X]}
    (hg1 : 1 ≤ g.natDegree) (hdeg : g.natDegree ≤ D) :
    ∃ (β : Ω) (_ : AdmitsDegTower k D M (M ⊔ IntermediateField.adjoin k {β})),
      Polynomial.aeval β g = 0 ∧ β ∈ (M ⊔ IntermediateField.adjoin k {β}) := by
  have hdeg' : (g.map (algebraMap M Ω)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap M Ω).injective]
    exact (Polynomial.natDegree_pos_iff_degree_pos.mp hg1).ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root (g.map (algebraMap M Ω)) hdeg'
  have haev : Polynomial.aeval β g = 0 := by
    simpa [Polynomial.IsRoot, Polynomial.eval_map_algebraMap] using hβ
  exact ⟨β, step_of_aeval_zero (Polynomial.ne_zero_of_natDegree_gt (n := 0) hg1) hdeg β haev,
    haev, (le_sup_right (a := M)) (IntermediateField.subset_adjoin k {β} rfl)⟩

end DegTower

section ResultantDegree

/-- **Sylvester degree bound**: if `f, g : R[X][X]` satisfy `(f.coeff i).natDegree ≤ m - i` for
`i ≤ m` and `(g.coeff j).natDegree ≤ n - j` for `j ≤ n`, then `(resultant f g m n).natDegree ≤
m * n`. -/
theorem natDegree_resultant_le {R : Type*} [CommRing R] (f g : R[X][X]) (m n : ℕ)
    (hf_deg : ∀ i ≤ m, (f.coeff i).natDegree ≤ m - i)
    (hg_deg : ∀ j ≤ n, (g.coeff j).natDegree ≤ n - j) :
    (Polynomial.resultant f g m n).natDegree ≤ m * n := by
  let M := Polynomial.sylvester f g m n
  let colW : Fin (m + n) → ℕ := fun j ↦ if (j : ℕ) < m then n + (j : ℕ) else (j : ℕ)
  let rowW : Fin (m + n) → ℕ := fun i ↦ (i : ℕ)
  have hsum_w : ∑ j : Fin (m + n), colW j = m * n + ∑ i : Fin (m + n), rowW i := by
    rw [Fin.sum_univ_add, Fin.sum_univ_add]
    have hL : ∑ j₁ : Fin m, colW (Fin.castAdd n j₁) = m * n + ∑ j₁ : Fin m, (j₁ : ℕ) := by
      have hc : ∑ j₁ : Fin m, colW (Fin.castAdd n j₁) = ∑ j₁ : Fin m, (n + (j₁ : ℕ)) :=
        Finset.sum_congr rfl fun j₁ _ ↦ by simp [colW, j₁.2]
      rw [hc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
    have hR : ∑ j₁ : Fin n, colW (Fin.natAdd m j₁) = ∑ j₁ : Fin n, (m + (j₁ : ℕ)) :=
      Finset.sum_congr rfl fun j₁ _ ↦ by simp [colW]
    rw [hL, hR]; simp only [rowW, Fin.val_castAdd, Fin.val_natAdd]; ring
  have hentry : ∀ i j : Fin (m + n), M i j ≠ 0 →
      rowW i ≤ colW j ∧ (M i j).natDegree ≤ colW j - rowW i := by
    intro i j hnz
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left,
        Set.mem_Icc] at hnz ⊢
      split_ifs at hnz with hij
      · simp only [hij, and_self, ↓reduceIte, colW, rowW, Fin.val_castAdd, j₁.2]
        have hle := hg_deg ((i : ℕ) - (j₁ : ℕ)) (by omega); exact ⟨by omega, by omega⟩
      · exact False.elim (hnz rfl)
    | right j₁ =>
      simp only [M, Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right,
        Set.mem_Icc] at hnz ⊢
      split_ifs at hnz with hij
      · have hnot : ¬ (m + (j₁ : ℕ) < m) := by omega
        simp only [hij, and_self, ↓reduceIte, colW, rowW, Fin.val_natAdd, hnot]
        have hle := hf_deg ((i : ℕ) - (j₁ : ℕ)) (by omega); exact ⟨by omega, by omega⟩
      · exact False.elim (hnz rfl)
  rw [Polynomial.resultant, Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  have hsign : ∀ p : R[X], (Equiv.Perm.sign σ • p).natDegree ≤ p.natDegree := fun p ↦ by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;> simp [hσ]
  refine (hsign _).trans ?_
  change (∏ j : Fin (m + n), M (σ j) j).natDegree ≤ m * n
  by_cases hzero : ∃ j : Fin (m + n), M (σ j) j = 0
  · obtain ⟨j, hj⟩ := hzero
    have hprod : (∏ i : Fin (m + n), M (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hprod, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · push Not at hzero
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hprod_le : ∑ j, (M (σ j) j).natDegree ≤ ∑ j, (colW j - rowW (σ j)) :=
      Finset.sum_le_sum fun j _ ↦ (hentry (σ j) j (hzero j)).2
    have hadd_sum : ∑ j, (colW j - rowW (σ j)) + ∑ j, rowW (σ j) = ∑ j, colW j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hentry (σ j) j (hzero j)).1
    have hperm_row : ∑ j, rowW (σ j) = ∑ i, rowW i := Equiv.sum_comp σ rowW
    omega

end ResultantDegree

section ThreeVars

private lemma eval_map_vec {M₁ M₂ : Type*} [CommRing M₁] [CommRing M₂] (ι : M₁ →+* M₂)
    {m : ℕ} (P : MvPolynomial (Fin m) M₁) (z : Fin m → M₁) :
    MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = ι (MvPolynomial.eval z P) := by
  let φ : MvPolynomial (Fin m) M₁ →+* M₂ := MvPolynomial.eval₂Hom ι (fun i ↦ ι (z i))
  have hL : MvPolynomial.eval (fun i ↦ ι (z i)) (P.map ι) = φ P := by
    rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_map, RingHom.id_comp]
    rfl
  have hR : ι (MvPolynomial.eval z P) = φ P := by
    change ι (MvPolynomial.eval₂ (RingHom.id M₁) z P) = _
    rw [MvPolynomial.hom_eval₂, RingHom.comp_id]; rfl
  exact hL.trans hR.symm

private lemma natDegree_eval₂_le_of_isHomogeneous {σ K : Type*} [CommRing K] {d : ℕ}
    {P : MvPolynomial σ K} (hP : P.IsHomogeneous d) {v : σ → K[X]}
    (hv : ∀ i, (v i).natDegree ≤ 1) : (MvPolynomial.eval₂ C v P).natDegree ≤ d := by
  rw [P.as_sum, MvPolynomial.eval₂_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
  rw [MvPolynomial.eval₂_monomial]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Finsupp.prod]; refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc ∑ i ∈ s.support, (v i ^ s i).natDegree
      ≤ ∑ i ∈ s.support, s i * (v i).natDegree :=
        Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le
    _ ≤ ∑ i ∈ s.support, s i :=
        Finset.sum_le_sum fun i _ ↦ by simpa using Nat.mul_le_mul_left (s i) (hv i)
    _ = d := (hP.degree_eq_sum_deg_support hs).symm

private lemma eval_map_eval₂_C {σ M L : Type*} [CommRing M] [CommRing L] (ι : M →+* L)
    (P : MvPolynomial σ M) (v : σ → M[X]) (x : L) :
    Polynomial.eval x ((MvPolynomial.eval₂ C v P).map ι) =
      MvPolynomial.eval (fun i ↦ Polynomial.eval x ((v i).map ι)) (P.map ι) := by
  let φ : M[X] →+* L := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom ι)
  change φ (MvPolynomial.eval₂ C v P) = _
  rw [MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
  have hC : φ.comp C = ι := by ext a; simp [φ]
  rw [hC]; rfl

private lemma eval_map_eq_zero_of_aeval {M M₁ Ω : Type*} [Field M] [Field M₁] [Field Ω]
    (ι : M →+* M₁) (j : M₁ →+* Ω) (hj : Function.Injective j) {p : M[X]} {x : M₁}
    (hp : Polynomial.eval₂ (j.comp ι) (j x) p = 0) :
    Polynomial.eval x (p.map ι) = 0 := by
  apply hj
  rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, Polynomial.eval₂_map, RingHom.comp_id]
  exact hp

private noncomputable def threeVarPoly {K : Type*} [CommRing K] (P : MvPolynomial (Fin 3) K) :
    K[X][X] :=
  MvPolynomial.eval₂ (C.comp C) ![X, C X, 1] P

private lemma coeff_threeVarPoly_monomial {K : Type*} [CommRing K] (a : K) (s : Fin 3 →₀ ℕ) :
    (threeVarPoly (MvPolynomial.monomial s a)).coeff (s 0) = C a * X ^ (s 1) ∧
      (∀ i ≠ s 0, (threeVarPoly (MvPolynomial.monomial s a)).coeff i = 0) := by
  have heq : threeVarPoly (MvPolynomial.monomial s a) = C (C a * X ^ (s 1)) * X ^ (s 0) := by
    rw [threeVarPoly, MvPolynomial.eval₂_monomial]
    have hprod : s.prod (fun j e ↦ (![X, C X, 1] j : K[X][X]) ^ e) =
        X ^ (s 0) * (C X) ^ (s 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Fin.prod_univ_three]; simp
    rw [hprod]; simp only [RingHom.comp_apply, map_mul, map_pow]; ring
  rw [heq]
  refine ⟨by rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h; { rfl }; { exact absurd rfl h },
    fun i hi ↦ ?_⟩
  rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h
  · exact absurd h hi
  · rfl

private lemma threeVarPoly_bounds {K : Type*} [CommRing K] {d : ℕ}
    {P : MvPolynomial (Fin 3) K} (hP : P.IsHomogeneous d) :
    (threeVarPoly P).natDegree ≤ d ∧
      (∀ i ≤ d, ((threeVarPoly P).coeff i).natDegree ≤ d - i) ∧
      (threeVarPoly P).coeff d = C (MvPolynomial.eval ![1, 0, 0] P) := by
  have hsum : threeVarPoly P =
      ∑ s ∈ P.support, threeVarPoly (MvPolynomial.monomial s (P.coeff s)) := by
    rw [threeVarPoly]; conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
    rfl
  have hsdeg : ∀ s ∈ P.support, s 0 + s 1 + s 2 = d := fun s hs ↦ by
    have hd := hP (MvPolynomial.mem_support_iff.mp hs)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
      Fin.sum_univ_three] at hd
    simpa [add_assoc] using hd
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦
      Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦
        (coeff_threeVarPoly_monomial (P.coeff s) s).2 i (by have := hsdeg s hs; omega)
  · intro i _
    rw [hsum, Polynomial.finsetSum_coeff]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    have hsd := hsdeg s hs
    by_cases his : i = s 0
    · subst his; rw [(coeff_threeVarPoly_monomial (P.coeff s) s).1]
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · rw [(coeff_threeVarPoly_monomial (P.coeff s) s).2 i his, Polynomial.natDegree_zero]
      exact Nat.zero_le _
  · rw [hsum, Polynomial.finsetSum_coeff]
    conv_rhs => rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsd := hsdeg s hs
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp),
      Fin.prod_univ_three]
    by_cases hs0 : s 0 = d
    · have hs1 : s 1 = 0 := by omega
      have hs2 : s 2 = 0 := by omega
      rw [← hs0, (coeff_threeVarPoly_monomial (P.coeff s) s).1, hs1, hs2]; simp
    · rw [(coeff_threeVarPoly_monomial (P.coeff s) s).2 d (Ne.symm hs0)]
      rcases (by omega : s 1 ≠ 0 ∨ s 2 ≠ 0) with h | h <;> simp [h]

private lemma aeval_threeVarPoly {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L)
    (P : MvPolynomial (Fin 3) K) (x y : L) :
    Polynomial.eval x ((threeVarPoly P).map (Polynomial.eval₂RingHom ι y)) =
      MvPolynomial.eval ![x, y, 1] (P.map ι) := by
  let evY : K[X] →+* L := Polynomial.eval₂RingHom ι y
  let φ : K[X][X] →+* L := (Polynomial.evalRingHom x).comp (Polynomial.mapRingHom evY)
  change φ (threeVarPoly P) = MvPolynomial.eval ![x, y, 1] (P.map ι)
  rw [threeVarPoly, MvPolynomial.hom_eval₂, MvPolynomial.eval_map]
  have hC : φ.comp (C.comp C) = ι := by ext a; simp [φ, evY]
  have hX : (fun i : Fin 3 ↦ φ (![X, C X, 1] i)) = ![x, y, 1] := by
    ext i; fin_cases i <;> simp [φ, evY]
  rw [hC, hX]

private lemma map_evalRingHom_threeVarPoly {K : Type*} [Field K]
    (P : MvPolynomial (Fin 3) K) (y : K) :
    (threeVarPoly P).map (Polynomial.evalRingHom y) = MvPolynomial.eval₂ C ![X, C y, 1] P := by
  let φ : K[X][X] →+* K[X] := Polynomial.mapRingHom (Polynomial.evalRingHom y)
  change φ (threeVarPoly P) = _; rw [threeVarPoly, MvPolynomial.hom_eval₂]
  have hC : φ.comp (C.comp C) = C := by ext a; simp [φ]
  have hX : (fun i : Fin 3 ↦ φ (![X, C X, 1] i)) = ![X, C y, 1] := by
    ext i; fin_cases i <;> simp [φ]
  rw [hC, hX]

private lemma common_root_of_resultant_eq_zero {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {D : ℕ} {M : IntermediateField k Ω}
    {f g : M[X]} {m n : ℕ} (hm : m ≤ D) (hn : n ≤ D) (hf_deg : f.natDegree ≤ m)
    (hg_deg : g.natDegree ≤ n) (hm_pos : 1 ≤ m) (hn_pos : 1 ≤ n)
    (hfull : f.natDegree = m ∨ g.natDegree = n) (hres : Polynomial.resultant f g m n = 0) :
    ∃ (α : Ω) (_ : AdmitsDegTower k D M (M ⊔ IntermediateField.adjoin k {α})),
      Polynomial.aeval α f = 0 ∧ Polynomial.aeval α g = 0 ∧
      α ∈ (M ⊔ IntermediateField.adjoin k {α}) := by
  classical
  wlog hf_eq : f.natDegree = m generalizing f g m n
  · rcases hfull with h1 | h2
    · exact False.elim (hf_eq h1)
    · have hres' : Polynomial.resultant g f n m = 0 := by
        have hc := Polynomial.resultant_comm f g m n
        rw [hres] at hc
        exact (mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ (by simp))
      obtain ⟨α, h, hgα, hfα, hmem⟩ :=
        this hn hm hg_deg hf_deg hn_pos hm_pos (Or.inl h2) hres' h2
      exact ⟨α, h, hfα, hgα, hmem⟩
  have hf0 : f ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (n := 0) (by omega)
  by_cases hg0 : g = 0
  · obtain ⟨α, h, hα, hmem⟩ :=
      exists_tower_root_of_pos_deg (k := k) (D := D) (M := M) (g := f) (by omega) (by omega)
    exact ⟨α, h, hα, by simp [hg0], hmem⟩
  · have hres' : Polynomial.resultant f g f.natDegree g.natDegree = 0 := by
      have hadd := Polynomial.resultant_add_right_deg f g f.natDegree g.natDegree
        (n - g.natDegree) le_rfl
      rw [Nat.add_sub_cancel' hg_deg] at hadd
      have hresm : Polynomial.resultant f g f.natDegree n = 0 := hf_eq ▸ hres
      rw [hadd] at hresm
      exact (mul_eq_zero.mp hresm).resolve_left
        (pow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hf0))
    have hncop : ¬ IsCoprime f g :=
      ((Polynomial.resultant_eq_zero_iff (f := f) (g := g)).mp hres').2
    let d := EuclideanDomain.gcd f g
    have hd_dvd_f : d ∣ f := EuclideanDomain.gcd_dvd_left f g
    have hd_dvd_g : d ∣ g := EuclideanDomain.gcd_dvd_right f g
    have hd0 : d ≠ 0 := fun h0 ↦ hf0 (zero_dvd_iff.mp (h0 ▸ hd_dvd_f))
    have hd_nunit : ¬ IsUnit d := by
      rintro ⟨u, hu⟩; apply hncop
      refine ⟨(u⁻¹ : M[X]ˣ) * EuclideanDomain.gcdA f g,
        (u⁻¹ : M[X]ˣ) * EuclideanDomain.gcdB f g, ?_⟩
      have hbez : d = f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g :=
        EuclideanDomain.gcd_eq_gcd_ab f g
      rw [← hu] at hbez
      calc ((u⁻¹ : M[X]ˣ) * EuclideanDomain.gcdA f g) * f +
            ((u⁻¹ : M[X]ˣ) * EuclideanDomain.gcdB f g) * g
          = (u⁻¹ : M[X]ˣ) * (f * EuclideanDomain.gcdA f g + g * EuclideanDomain.gcdB f g) := by
            ring
        _ = 1 := by rw [← hbez, Units.inv_mul]
    have hd_pos : 1 ≤ d.natDegree := by
      by_contra hlt
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : d.natDegree = 0)
      exact hd_nunit (hc ▸ isUnit_C.mpr (isUnit_iff_ne_zero.mpr
        fun h0 ↦ hd0 (by rw [← hc, h0, map_zero])))
    obtain ⟨α, h, hαd, hmem⟩ := exists_tower_root_of_pos_deg (k := k) (D := D) (M := M) (g := d)
      hd_pos ((Polynomial.natDegree_le_of_dvd hd_dvd_f hf0).trans (by omega))
    refine ⟨α, h, ?_, ?_, hmem⟩
    · obtain ⟨q, hq⟩ := hd_dvd_f; simp [hq, hαd]
    · obtain ⟨q, hq⟩ := hd_dvd_g; simp [hq, hαd]

private lemma line_root_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [Algebra k Ω] {D d₁ d₂ : ℕ} (hd₁ : d₁ ≤ D) (hd₂ : d₂ ≤ D)
    {M : IntermediateField k Ω} {f g : M[X]} (hf_deg : f.natDegree ≤ d₁)
    (hg_deg : g.natDegree ≤ d₂) {x₀ : Ω} (hxf : Polynomial.aeval x₀ f = 0)
    (hxg : Polynomial.aeval x₀ g = 0) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k D M M') (x : M'),
      Polynomial.eval x (f.map (IntermediateField.inclusion h.le).toRingHom) = 0 ∧
      Polynomial.eval x (g.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  by_cases hf0 : f ≠ 0
  · let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {x₀}
    let h := step_of_aeval_zero (k := k) hf0 (hf_deg.trans hd₁) x₀ hxf
    let x : M₁ := ⟨x₀, (le_sup_right (a := M)) (IntermediateField.subset_adjoin k {x₀} rfl)⟩
    exact ⟨M₁, h, x,
      eval_map_eq_zero_of_aeval _ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hxf,
      eval_map_eq_zero_of_aeval _ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hxg⟩
  · push Not at hf0
    by_cases hg0 : g ≠ 0
    · let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {x₀}
      let h := step_of_aeval_zero (k := k) hg0 (hg_deg.trans hd₂) x₀ hxg
      let x : M₁ := ⟨x₀, (le_sup_right (a := M)) (IntermediateField.subset_adjoin k {x₀} rfl)⟩
      exact ⟨M₁, h, x, by simp [hf0],
        eval_map_eq_zero_of_aeval _ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hxg⟩
    · push Not at hg0; exact ⟨M, AdmitsDegTower.refl M, 0, by simp [hf0], by simp [hg0]⟩

private lemma aeval_smul_eq_zero {M Ω : Type*} [Field M] [Field Ω] [Algebra M Ω] {d : ℕ}
    {P : MvPolynomial (Fin 3) M} (hP : P.IsHomogeneous d) {z : Fin 3 → Ω}
    (hz : MvPolynomial.aeval z P = 0) (c : Ω) : MvPolynomial.aeval (c • z) P = 0 := by
  rw [MvPolynomial.aeval_def, ← MvPolynomial.eval_map, isHomogeneous_eval_smul (hP.map _),
    MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hz, mul_zero]

private lemma eval_homog_100_eq_zero {M Ω : Type*} [Field M] [Field Ω] [Algebra M Ω]
    {d : ℕ} {P : MvPolynomial (Fin 3) M} (hP : P.IsHomogeneous d) {z : Fin 3 → Ω}
    (hzP : MvPolynomial.aeval z P = 0) (hz0 : z 0 ≠ 0) (hz1 : z 1 = 0) (hz2 : z 2 = 0) :
    MvPolynomial.eval ![1, 0, 0] P = 0 := by
  apply (algebraMap M Ω).injective
  rw [map_zero, ← eval_map_vec (algebraMap M Ω) P ![1, 0, 0]]
  have harg : (fun i : Fin 3 ↦ algebraMap M Ω (![1, 0, 0] i)) = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp
  have hz_eq : z = z 0 • ![1, 0, 0] := by ext i; fin_cases i <;> simp [hz1, hz2]
  have hev := isHomogeneous_eval_smul (hP.map (algebraMap M Ω)) (z 0) ![1, 0, 0]
  rw [← hz_eq, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hzP] at hev
  rw [harg]; exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hz0)

/-- Two homogeneous polynomials `P, Q` in `3` variables of positive degrees `d₁, d₂` over
`M : IntermediateField k Ω` (`CharZero k`, `IsAlgClosed Ω`) admit a nonzero common zero over an
extension `M'` obtained by a tower of degree at most `d₁ * d₂`. -/
theorem exists_common_zero_three_vars {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {d₁ d₂ : ℕ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {P Q : MvPolynomial (Fin 3) M}
    (hP : P.IsHomogeneous d₁) (hQ : Q.IsHomogeneous d₂) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k (d₁ * d₂) M M') (z : Fin 3 → M'),
      z ≠ 0 ∧
      MvPolynomial.eval z (P.map (IntermediateField.inclusion h.le).toRingHom) = 0 ∧
      MvPolynomial.eval z (Q.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  by_cases h100 : MvPolynomial.eval ![1, 0, 0] P = 0 ∧ MvPolynomial.eval ![1, 0, 0] Q = 0
  · refine ⟨M, AdmitsDegTower.refl M, ![1, 0, 0], fun h ↦ one_ne_zero (congrFun h 0), ?_, ?_⟩
    · simpa [MvPolynomial.map_id] using h100.1
    · simpa [MvPolynomial.map_id] using h100.2
  have hd₁_le : d₁ ≤ d₁ * d₂ := Nat.le_mul_of_pos_right d₁ hd₂
  have hd₂_le : d₂ ≤ d₁ * d₂ := Nat.le_mul_of_pos_left d₂ hd₁
  obtain ⟨z, hz0, hz⟩ := IsAlgClosed.exists_aeval_eq_zero_of_isHomogeneous_of_card_lt
    (k := M) (K := Ω) (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
    (d := ![d₁, d₂]) (fun j ↦ by fin_cases j <;> assumption)
    (g := ![P, Q]) (fun j ↦ by fin_cases j <;> assumption)
  have hzP : MvPolynomial.aeval z P = 0 := by simpa using hz 0
  have hzQ : MvPolynomial.aeval z Q = 0 := by simpa using hz 1
  by_cases hz2 : z 2 = 0
  · have hz1 : z 1 ≠ 0 := by
      intro hz1
      have hz0' : z 0 ≠ 0 := fun h0 ↦ hz0 (by ext i; fin_cases i <;> assumption)
      exact h100 ⟨eval_homog_100_eq_zero hP hzP hz0' hz1 hz2,
        eval_homog_100_eq_zero hQ hzQ hz0' hz1 hz2⟩
    let x₀ : Ω := z 0 / z 1
    let v : Fin 3 → M[X] := ![X, 1, 0]
    have hv : ∀ i : Fin 3, (v i).natDegree ≤ 1 := fun i ↦ by fin_cases i <;> simp [v]
    have hvar : (fun i ↦ Polynomial.eval x₀ ((v i).map (algebraMap M Ω))) = (z 1)⁻¹ • z := by
      ext i; fin_cases i <;> simp [v, x₀, inv_mul_eq_div, hz1, hz2]
    have hxf : Polynomial.aeval x₀ (MvPolynomial.eval₂ C v P) = 0 := by
      rw [← Polynomial.eval_map_algebraMap, eval_map_eval₂_C, hvar, MvPolynomial.eval_map]
      exact aeval_smul_eq_zero hP hzP (z 1)⁻¹
    have hxg : Polynomial.aeval x₀ (MvPolynomial.eval₂ C v Q) = 0 := by
      rw [← Polynomial.eval_map_algebraMap, eval_map_eval₂_C, hvar, MvPolynomial.eval_map]
      exact aeval_smul_eq_zero hQ hzQ (z 1)⁻¹
    obtain ⟨M', h, x, hfx, hgx⟩ := line_root_tower hd₁_le hd₂_le
      (natDegree_eval₂_le_of_isHomogeneous hP hv) (natDegree_eval₂_le_of_isHomogeneous hQ hv)
      hxf hxg
    have hvar' : (fun i ↦ Polynomial.eval x
        ((v i).map (IntermediateField.inclusion h.le).toRingHom)) = ![x, 1, 0] := by
      ext i; fin_cases i <;> simp [v]
    refine ⟨M', h, ![x, 1, 0], fun h0 ↦ one_ne_zero (congrFun h0 1), ?_, ?_⟩
    · rw [← hvar', ← eval_map_eval₂_C]; exact hfx
    · rw [← hvar', ← eval_map_eval₂_C]; exact hgx
  · let x₀ : Ω := z 0 / z 2
    let y₀ : Ω := z 1 / z 2
    have hzx : ![x₀, y₀, 1] = (z 2)⁻¹ • z := by
      ext i; fin_cases i <;> simp [x₀, y₀, inv_mul_eq_div, hz2]
    have hxyP : MvPolynomial.aeval ![x₀, y₀, 1] P = 0 := hzx ▸ aeval_smul_eq_zero hP hzP (z 2)⁻¹
    have hxyQ : MvPolynomial.aeval ![x₀, y₀, 1] Q = 0 := hzx ▸ aeval_smul_eq_zero hQ hzQ (z 2)⁻¹
    let F := threeVarPoly P; let G := threeVarPoly Q
    obtain ⟨hF_deg, hF_cdeg, hF_cd⟩ := threeVarPoly_bounds hP
    obtain ⟨hG_deg, hG_cdeg, hG_cd⟩ := threeVarPoly_bounds hQ
    let r : M[X] := Polynomial.resultant F G d₁ d₂
    have hr_deg : r.natDegree ≤ d₁ * d₂ := natDegree_resultant_le F G d₁ d₂ hF_cdeg hG_cdeg
    by_cases hr0 : r = 0
    · let ev0 := Polynomial.evalRingHom (0 : M)
      let f₀ : M[X] := F.map ev0; let g₀ : M[X] := G.map ev0
      have hf₀_le : f₀.natDegree ≤ d₁ := Polynomial.natDegree_map_le.trans hF_deg
      have hg₀_le : g₀.natDegree ≤ d₂ := Polynomial.natDegree_map_le.trans hG_deg
      have hres0 : Polynomial.resultant f₀ g₀ d₁ d₂ = 0 := by
        dsimp [f₀, g₀]
        rw [Polynomial.resultant_map_map, show F.resultant G d₁ d₂ = r from rfl, hr0, map_zero]
      have hfull : f₀.natDegree = d₁ ∨ g₀.natDegree = d₂ := by
        by_cases hP1 : MvPolynomial.eval ![1, 0, 0] P = 0
        · right; have hQ1 : MvPolynomial.eval ![1, 0, 0] Q ≠ 0 := fun hq ↦ h100 ⟨hP1, hq⟩
          exact le_antisymm hg₀_le (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, hG_cd]; simpa [ev0] using hQ1))
        · left; exact le_antisymm hf₀_le (Polynomial.le_natDegree_of_ne_zero (by
            rw [Polynomial.coeff_map, hF_cd]; simpa [ev0] using hP1))
      obtain ⟨α, h₁, hfα, hgα, hmem⟩ := common_root_of_resultant_eq_zero hd₁_le hd₂_le
        hf₀_le hg₀_le hd₁ hd₂ hfull hres0
      let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {α}
      let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
      let x : M₁ := ⟨α, hmem⟩; let v₀ : Fin 3 → M[X] := ![X, 0, 1]
      have hvar : (fun i ↦ Polynomial.eval x ((v₀ i).map ι₁)) = ![x, 0, 1] := by
        ext i; fin_cases i <;> simp [v₀]
      have hxP : MvPolynomial.eval ![x, 0, 1] (P.map ι₁) = 0 := by
        rw [← hvar, ← eval_map_eval₂_C, ← show f₀ = MvPolynomial.eval₂ C v₀ P by
          simpa [v₀, map_zero] using map_evalRingHom_threeVarPoly P 0]
        exact eval_map_eq_zero_of_aeval ι₁ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hfα
      have hxQ : MvPolynomial.eval ![x, 0, 1] (Q.map ι₁) = 0 := by
        rw [← hvar, ← eval_map_eval₂_C, ← show g₀ = MvPolynomial.eval₂ C v₀ Q by
          simpa [v₀, map_zero] using map_evalRingHom_threeVarPoly Q 0]
        exact eval_map_eq_zero_of_aeval ι₁ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hgα
      exact ⟨M₁, h₁, ![x, 0, 1], fun h ↦ one_ne_zero (congrFun h 2), hxP, hxQ⟩
    · let evY : M[X] →+* Ω := Polynomial.eval₂RingHom (algebraMap M Ω) y₀
      let F_Ω : Ω[X] := F.map evY; let G_Ω : Ω[X] := G.map evY
      obtain ⟨p, q, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant F_Ω G_Ω
        (Polynomial.natDegree_map_le.trans hF_deg) (Polynomial.natDegree_map_le.trans hG_deg)
        (Or.inl hd₁.ne')
      have hy₀ : Polynomial.aeval y₀ r = 0 := by
        have hev := congrArg (Polynomial.eval x₀) hpq
        have hFx : F_Ω.eval x₀ = 0 := by
          rw [aeval_threeVarPoly, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hxyP]
        have hGx : G_Ω.eval x₀ = 0 := by
          rw [aeval_threeVarPoly, MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hxyQ]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, hFx, hGx, zero_mul, add_zero,
          Polynomial.eval_C] at hev
        have hres_ev : F_Ω.resultant G_Ω d₁ d₂ = evY r := by
          dsimp [F_Ω, G_Ω, r]; rw [Polynomial.resultant_map_map]
        exact hres_ev.symm.trans hev.symm
      let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {y₀}
      let h₁ := step_of_aeval_zero (k := k) hr0 hr_deg y₀ hy₀
      let y₁ : M₁ := ⟨y₀, (le_sup_right (a := M)) (IntermediateField.subset_adjoin k {y₀} rfl)⟩
      let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
      let P₁ := P.map ι₁; let Q₁ := Q.map ι₁; let v₁ : Fin 3 → M₁[X] := ![X, C y₁, 1]
      have hv₁ : ∀ i : Fin 3, (v₁ i).natDegree ≤ 1 := fun i ↦ by fin_cases i <;> simp [v₁]
      have hvar₁ : (fun i ↦ Polynomial.eval x₀ ((v₁ i).map (algebraMap M₁ Ω))) = ![x₀, y₀, 1] :=
        by ext i; fin_cases i <;> simp [v₁, y₁]
      have hxf₁ : Polynomial.aeval x₀ (MvPolynomial.eval₂ C v₁ P₁) = 0 := by
        rw [← Polynomial.eval_map_algebraMap, eval_map_eval₂_C, hvar₁, MvPolynomial.eval_map]
        have : MvPolynomial.eval₂ (algebraMap M₁ Ω) ![x₀, y₀, 1] P₁ =
            MvPolynomial.aeval ![x₀, y₀, 1] P := by rw [MvPolynomial.eval₂_map]; rfl
        rw [this, hxyP]
      have hxg₁ : Polynomial.aeval x₀ (MvPolynomial.eval₂ C v₁ Q₁) = 0 := by
        rw [← Polynomial.eval_map_algebraMap, eval_map_eval₂_C, hvar₁, MvPolynomial.eval_map]
        have : MvPolynomial.eval₂ (algebraMap M₁ Ω) ![x₀, y₀, 1] Q₁ =
            MvPolynomial.aeval ![x₀, y₀, 1] Q := by rw [MvPolynomial.eval₂_map]; rfl
        rw [this, hxyQ]
      obtain ⟨M₂, h₂, x₂, hfx₂, hgx₂⟩ := line_root_tower hd₁_le hd₂_le
        (natDegree_eval₂_le_of_isHomogeneous (hP.map ι₁) hv₁)
        (natDegree_eval₂_le_of_isHomogeneous (hQ.map ι₁) hv₁) hxf₁ hxg₁
      let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom
      let h := h₁.trans h₂
      have hvar₂ : (fun i ↦ Polynomial.eval x₂ ((v₁ i).map ι₂)) = ![x₂, ι₂ y₁, 1] := by
        ext i; fin_cases i <;> simp [v₁]
      refine ⟨M₂, h, ![x₂, ι₂ y₁, 1], fun h0 ↦ one_ne_zero (congrFun h0 2), ?_, ?_⟩
      · rw [show P.map (IntermediateField.inclusion h.le).toRingHom = P₁.map ι₂ by
          rw [MvPolynomial.map_map]; rfl, ← hvar₂, ← eval_map_eval₂_C]; exact hfx₂
      · rw [show Q.map (IntermediateField.inclusion h.le).toRingHom = Q₁.map ι₂ by
          rw [MvPolynomial.map_map]; rfl, ← hvar₂, ← eval_map_eval₂_C]; exact hgx₂

end ThreeVars

section ConeHelpers

private noncomputable def linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) : MvPolynomial (Fin l) K :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) P

private lemma isHomogeneous_linearSubst {K : Type*} [CommRing K] {m l d : ℕ}
    (v : Fin l → Fin m → K) {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous d) :
    (linearSubst v P).IsHomogeneous d := by
  rw [linearSubst]
  simpa only [one_mul] using hP.eval₂ _ _ (fun _ ↦ MvPolynomial.isHomogeneous_C _ _)
    (fun i ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ ↦
      MvPolynomial.isHomogeneous_C_mul_X _ _)

private lemma eval_linearSubst {K : Type*} [CommRing K] {m l : ℕ}
    (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) (x : Fin l → K) :
    MvPolynomial.eval x (linearSubst v P) = MvPolynomial.eval (∑ j : Fin l, x j • v j) P := by
  let φ : MvPolynomial (Fin l) K →+* K := MvPolynomial.eval₂Hom (RingHom.id K) x
  change φ (linearSubst v P) = _
  rw [linearSubst, MvPolynomial.hom_eval₂]
  have hc : φ.comp MvPolynomial.C = RingHom.id K := by ext a; simp [φ]
  have hvar : (fun i ↦ φ (∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j)) =
      ∑ j : Fin l, x j • v j := by ext i; simp [φ, Finset.sum_apply, mul_comm]
  rw [hc, hvar]; rfl

private lemma map_linearSubst {K L : Type*} [CommRing K] [CommRing L] (ι : K →+* L)
    {m l : ℕ} (v : Fin l → Fin m → K) (P : MvPolynomial (Fin m) K) :
    (linearSubst v P).map ι = linearSubst (fun j i ↦ ι (v j i)) (P.map ι) := by
  rw [linearSubst, MvPolynomial.map_eval₂, linearSubst]
  have hfn : (⇑(MvPolynomial.map ι) ∘
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (v j i) * MvPolynomial.X j) =
      fun i ↦ ∑ j : Fin l, MvPolynomial.C (ι (v j i)) * MvPolynomial.X j := by ext i; simp
  rw [hfn, MvPolynomial.eval₂_map]

private noncomputable def quadSlicePoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : Fin 3 → V) : MvPolynomial (Fin 3) K :=
  MvPolynomial.C (Q (v 0)) * MvPolynomial.X 0 ^ 2 +
    MvPolynomial.C (Q (v 1)) * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.C (Q (v 2)) * MvPolynomial.X 2 ^ 2 +
    MvPolynomial.C (QuadraticMap.polar Q (v 0) (v 1)) * MvPolynomial.X 0 * MvPolynomial.X 1 +
    MvPolynomial.C (QuadraticMap.polar Q (v 0) (v 2)) * MvPolynomial.X 0 * MvPolynomial.X 2 +
    MvPolynomial.C (QuadraticMap.polar Q (v 1) (v 2)) * MvPolynomial.X 1 * MvPolynomial.X 2

private lemma isHomogeneous_quadSlicePoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : Fin 3 → V) : (quadSlicePoly Q v).IsHomogeneous 2 := by
  have hX := MvPolynomial.isHomogeneous_X (R := K) (σ := Fin 3)
  have hCX := MvPolynomial.isHomogeneous_C_mul_X (R := K) (σ := Fin 3)
  have hsq : ∀ (c : K) (i : Fin 3), (MvPolynomial.C c * MvPolynomial.X i ^ 2).IsHomogeneous 2 :=
    fun c i ↦ MvPolynomial.isHomogeneous_C_mul_X_pow c i 2
  exact (((((hsq _ 0).add (hsq _ 1)).add (hsq _ 2)).add
    ((hCX _ 0).mul (hX 1))).add ((hCX _ 0).mul (hX 2))).add ((hCX _ 1).mul (hX 2))

private lemma eval_quadSlicePoly {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v : Fin 3 → V) (x : Fin 3 → K) :
    MvPolynomial.eval x (quadSlicePoly Q v) = Q (∑ i : Fin 3, x i • v i) := by
  rw [Fin.sum_univ_three, QuadraticMap.map_add Q, QuadraticMap.map_add Q,
    Q.map_smul, Q.map_smul, Q.map_smul]
  simp [quadSlicePoly, smul_eq_mul]; ring

private lemma inf_span_singleton_eq_bot_of_notMem {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {p : V} {U : Submodule K V} (hp : p ∉ U) : (K ∙ p) ⊓ U = ⊥ := by
  rw [eq_bot_iff]; rintro y ⟨hy1, hy2⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy1
  by_cases hc : c = 0
  · simp [hc]
  · exact False.elim (hp (by simpa [hc] using U.smul_mem c⁻¹ hy2))

private lemma compl_span_singleton {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {K₀ : Submodule K V} {p : V} (hp0 : p ≠ 0) (hpK : p ∈ K₀) :
    ∃ U : Submodule K V,
      U ≤ K₀ ∧ p ∉ U ∧ 1 + Module.finrank K U = Module.finrank K K₀ := by
  let p₀ : K₀ := ⟨p, hpK⟩
  have hp₀ : p₀ ≠ 0 := fun h ↦ hp0 (congrArg Subtype.val h)
  obtain ⟨U₀, hcompl⟩ := Submodule.exists_isCompl (K ∙ p₀)
  refine ⟨U₀.map K₀.subtype, Submodule.map_subtype_le K₀ U₀, fun hpU ↦ ?_, ?_⟩
  · obtain ⟨y, hyU₀, hyp⟩ := (Submodule.mem_map).mp hpU
    have hmem : p₀ ∈ (K ∙ p₀) ⊓ U₀ :=
      ⟨Submodule.mem_span_singleton_self p₀, (Subtype.ext hyp : y = p₀) ▸ hyU₀⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem; exact hp₀ hmem
  · have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p₀) U₀
    rw [hcompl.codisjoint.eq_top, hcompl.disjoint.eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_span_singleton hp₀, ← Submodule.finrank_map_subtype_eq K₀ U₀] at hsum
    exact hsum.symm

private lemma extract_three_linIndep {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {U : Submodule K V} (hU : 3 ≤ Module.finrank K U) :
    ∃ v : Fin 3 → V, (∀ i, v i ∈ U) ∧ LinearIndependent K v := by
  let b := Module.finBasis K U
  refine ⟨fun i ↦ (b (Fin.castLE hU i) : V), fun i ↦ (b (Fin.castLE hU i)).2, ?_⟩
  exact (b.linearIndependent.comp (Fin.castLE hU) (Fin.castLE_injective hU)).map' U.subtype
    U.ker_subtype

private noncomputable def liftFunc {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) : (Fin m → M') →ₗ[M'] M' :=
  ∑ j : Fin m, ι (ψ (Pi.single j 1)) • LinearMap.proj j

private lemma liftFunc_map {M M' : Type*} [Field M] [Field M'] (ι : M →+* M') {m : ℕ}
    (ψ : (Fin m → M) →ₗ[M] M) (x : Fin m → M) : liftFunc ι ψ (fun i ↦ ι (x i)) = ι (ψ x) := by
  have hx : x = ∑ j : Fin m, x j • Pi.single j 1 := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx, map_sum]
  simp [liftFunc, map_sum, map_mul, mul_comm]

private lemma linearIndependent_map_ringHom {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {d m : ℕ} {u : Fin d → Fin m → M} (hu : LinearIndependent M u) :
    LinearIndependent M' (fun j i ↦ ι (u j i)) := by
  let f : (Fin d → M) →ₗ[M] (Fin m → M) := Fintype.linearCombination M u
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro x hx; ext i
    rw [Fintype.linearCombination_apply] at hx
    exact Fintype.linearIndependent_iff.mp hu x hx i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let φ : Fin d → (Fin m → M') →ₗ[M'] M' := fun i ↦ liftFunc ι (LinearMap.proj i ∘ₗ g)
  have hgu : ∀ j i : Fin d, (LinearMap.proj i ∘ₗ g) (u j) = if i = j then 1 else 0 := fun j i ↦ by
    have h1 : g (f (Pi.single j 1)) = Pi.single j 1 := LinearMap.congr_fun hg _
    rw [show f (Pi.single j 1) = u j by simp [f, Fintype.linearCombination_apply]] at h1
    simpa [Pi.single_apply] using congrFun h1 i
  rw [Fintype.linearIndependent_iff]; intro a ha i
  have hi := congrArg (φ i) ha; rw [map_zero, map_sum] at hi
  simp only [φ, map_smul, smul_eq_mul, liftFunc_map, hgu, apply_ite ι, map_one, map_zero,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
  exact hi

private noncomputable def baseChangeSubmodule {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {m : ℕ} (V : Submodule M (Fin m → M)) : Submodule M' (Fin m → M') :=
  Submodule.span M' ((fun (v : Fin m → M) i ↦ ι (v i)) '' (V : Set (Fin m → M)))

private lemma mem_baseChangeSubmodule_of_mem {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {m : ℕ} {V : Submodule M (Fin m → M)} {v : Fin m → M} (hv : v ∈ V) :
    (fun i ↦ ι (v i)) ∈ baseChangeSubmodule ι V :=
  Submodule.subset_span ⟨v, hv, rfl⟩

private lemma baseChangeSubmodule_comp {M M₁ M₂ : Type*} [Field M] [Field M₁] [Field M₂]
    (ι₁ : M →+* M₁) (ι₂ : M₁ →+* M₂) {m : ℕ} (V : Submodule M (Fin m → M)) :
    baseChangeSubmodule ι₂ (baseChangeSubmodule ι₁ V) = baseChangeSubmodule (ι₂.comp ι₁) V := by
  refine le_antisymm ?_ ?_
  · rw [baseChangeSubmodule, Submodule.span_le]; rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (fun y hy ↦ ?_)
      (by
        simp only [Pi.zero_apply, map_zero]
        exact Submodule.zero_mem (baseChangeSubmodule (ι₂.comp ι₁) V))
      (fun x y _ _ hx hy ↦ ?_) (fun c x _ hx ↦ ?_) hw
    · rcases hy with ⟨v, hv, rfl⟩; exact mem_baseChangeSubmodule_of_mem (ι₂.comp ι₁) hv
    · dsimp only
      rw [show (fun i ↦ ι₂ ((x + y) i)) = (fun i ↦ ι₂ (x i)) + (fun i ↦ ι₂ (y i)) by ext; simp]
      exact Submodule.add_mem _ hx hy
    · dsimp only
      rw [show (fun i ↦ ι₂ ((c • x) i)) = ι₂ c • (fun i ↦ ι₂ (x i)) by ext; simp]
      exact Submodule.smul_mem _ _ hx
  · rw [baseChangeSubmodule, Submodule.span_le]; rintro _ ⟨v, hv, rfl⟩
    exact mem_baseChangeSubmodule_of_mem ι₂ (mem_baseChangeSubmodule_of_mem ι₁ hv)

private lemma le_finrank_baseChangeSubmodule {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {m : ℕ} (V : Submodule M (Fin m → M)) :
    Module.finrank M V ≤ Module.finrank M' (baseChangeSubmodule ι V) := by
  let b := Module.finBasis M V
  have hu' : LinearIndependent M' (fun j i ↦ ι ((b j : Fin m → M) i)) :=
    linearIndependent_map_ringHom ι (b.linearIndependent.map' V.subtype V.ker_subtype)
  let W := baseChangeSubmodule ι V
  let v' : Fin (Module.finrank M V) → W :=
    fun j ↦ ⟨fun i ↦ ι ((b j : Fin m → M) i), mem_baseChangeSubmodule_of_mem ι (b j).2⟩
  have hv' : LinearIndependent M' v' := LinearIndependent.of_comp W.subtype hu'
  simpa using hv'.fintype_card_le_finrank

private lemma not_mem_baseChangeSubmodule {M M' : Type*} [Field M] [Field M']
    (ι : M →+* M') {m : ℕ} {U : Submodule M (Fin m → M)} {v : Fin m → M} (hv : v ∉ U) :
    (fun i ↦ ι (v i)) ∉ baseChangeSubmodule ι U := by
  let q := U.mkQ
  have hqv : q v ≠ 0 := by simpa [q, Submodule.Quotient.mk_eq_zero] using hv
  let f : M →ₗ[M] ((Fin m → M) ⧸ U) := LinearMap.toSpanSingleton M _ (q v)
  have hf : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']; intro c hc; exact (smul_eq_zero.mp hc).resolve_right hqv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hf
  let ψ : (Fin m → M) →ₗ[M] M := g.comp q
  have hψv : ψ v = 1 := by simpa [ψ, f] using LinearMap.congr_fun hg 1
  have hψU : ∀ u ∈ U, ψ u = 0 := fun u hu ↦ by simp [ψ, show q u = 0 by simpa [q] using hu]
  let ψ' := liftFunc ι ψ
  have hall : ∀ y ∈ baseChangeSubmodule ι U, ψ' y = 0 := fun y hy ↦ by
    refine Submodule.span_induction (fun z hz ↦ ?_) (map_zero ψ')
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) hy
    rcases hz with ⟨u, hu, rfl⟩; rw [liftFunc_map, hψU u hu, map_zero]
  intro hmem; have h0 := hall _ hmem; rw [liftFunc_map, hψv, map_one] at h0
  exact one_ne_zero h0

private lemma finrank_ker_polar_pair {K : Type*} [Field K] {m : ℕ}
    (Q₁ Q₂ : QuadraticForm K (Fin m → K)) (p : Fin m → K) (hp₁ : Q₁ p = 0) (hp₂ : Q₂ p = 0)
    {V : Submodule K (Fin m → K)} (hpV : p ∈ V) :
    ∃ K₀ : Submodule K (Fin m → K),
      K₀ ≤ V ∧ p ∈ K₀ ∧ Module.finrank K V ≤ Module.finrank K K₀ + 2 ∧
      ∀ w ∈ K₀, QuadraticMap.polar Q₁ p w = 0 ∧ QuadraticMap.polar Q₂ p w = 0 := by
  let B₁ := QuadraticMap.polarBilin Q₁; let B₂ := QuadraticMap.polarBilin Q₂
  let Ψ : V →ₗ[K] K × K := ((B₁ p).comp V.subtype).prod ((B₂ p).comp V.subtype)
  let K₀ : Submodule K (Fin m → K) := (LinearMap.ker Ψ).map V.subtype
  have hpK : p ∈ K₀ := ⟨⟨p, hpV⟩, by simp [Ψ, B₁, B₂, QuadraticMap.polar_self, hp₁, hp₂], rfl⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  have hrange : Module.finrank K (LinearMap.range Ψ) ≤ 2 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_prod, Module.finrank_self])
  have hK₀_rk : Module.finrank K K₀ = Module.finrank K (LinearMap.ker Ψ) :=
    Submodule.finrank_map_subtype_eq V _
  refine ⟨K₀, Submodule.map_subtype_le V _, hpK, by omega, fun w hw ↦ ?_⟩
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_map).mp hw
  exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩

end ConeHelpers

section Lemma1

private lemma eval_quad_span_sup_eq_zero {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) {p : V} {W' : Submodule K V} (hp : Q p = 0)
    (hW' : ∀ w ∈ W', Q w = 0) (hpol : ∀ w ∈ W', QuadraticMap.polar Q p w = 0) :
    ∀ u ∈ (K ∙ p) ⊔ W', Q u = 0 := by
  intro u hu; obtain ⟨u₁, hu₁, w, hw, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  rw [QuadraticMap.map_add Q, Q.map_smul, QuadraticMap.polar_smul_left, hp, hW' w hw, hpol w hw]
  simp

private lemma lemma1_isAlgClosed_aux {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ}
    (Q₁ Q₂ : QuadraticForm K (Fin m → K)) :
    ∀ (r : ℕ) (V : Submodule K (Fin m → K)), 3 * r ≤ Module.finrank K V →
      ∃ W : Submodule K (Fin m → K), W ≤ V ∧ Module.finrank K W = r ∧
        Q₁.IsTotallyIsotropic W ∧ Q₂.IsTotallyIsotropic W := by
  intro r; induction r with
  | zero =>
    intro V _
    exact ⟨⊥, bot_le, finrank_bot K _, QuadraticMap.isTotallyIsotropic_bot,
      QuadraticMap.isTotallyIsotropic_bot⟩
  | succ r ih =>
    intro V hV
    obtain ⟨v, hvV, hv_li⟩ := extract_three_linIndep (by omega : 3 ≤ Module.finrank K V)
    obtain ⟨x, hx0, hx⟩ := IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt
      (K := K) (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
      (d := ![2, 2]) (fun j ↦ by fin_cases j <;> decide)
      (g := ![quadSlicePoly Q₁ v, quadSlicePoly Q₂ v])
      (fun j ↦ by fin_cases j <;> exact isHomogeneous_quadSlicePoly _ v)
    let p : Fin m → K := ∑ j : Fin 3, x j • v j
    have hp0 : p ≠ 0 := fun h0 ↦
      hx0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hv_li) x h0 j)
    have hpV : p ∈ V := V.sum_mem fun j _ ↦ V.smul_mem (x j) (hvV j)
    have hp₁ : Q₁ p = 0 := by simpa [eval_quadSlicePoly, p] using hx 0
    have hp₂ : Q₂ p = 0 := by simpa [eval_quadSlicePoly, p] using hx 1
    obtain ⟨K₀, hK₀V, hpK₀, hK₀_rk, hK₀_pol⟩ := finrank_ker_polar_pair Q₁ Q₂ p hp₁ hp₂ hpV
    obtain ⟨U, hUK₀, hpU, hU_rk⟩ := compl_span_singleton hp0 hpK₀
    obtain ⟨W', hW'U, hW'_rk, hW'₁, hW'₂⟩ := ih U (by omega)
    let W := (K ∙ p) ⊔ W'
    have hdisj : (K ∙ p) ⊓ W' = ⊥ :=
      inf_span_singleton_eq_bot_of_notMem fun hpW' ↦ hpU (hW'U hpW')
    have hW_rk : Module.finrank K W = r + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p) W'
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hp0, hW'_rk] at hsum; linarith
    refine ⟨W, sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hpV))
      ((hW'U.trans hUK₀).trans hK₀V), hW_rk, ?_, ?_⟩
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      exact eval_quad_span_sup_eq_zero Q₁ hp₁ (fun w hw ↦ hW'₁.apply_eq_zero hw)
        fun w hw ↦ (hK₀_pol w (hUK₀ (hW'U hw))).1
    · rw [QuadraticMap.isTotallyIsotropic_iff]
      exact eval_quad_span_sup_eq_zero Q₂ hp₂ (fun w hw ↦ hW'₂.apply_eq_zero hw)
        fun w hw ↦ (hK₀_pol w (hUK₀ (hW'U hw))).2

/-- **Lemma 1** (`main.tex:307-309`, geometric form): two quadratic forms in `m ≥ 3k` variables
over an algebraically closed field share a `k`-dimensional totally isotropic subspace. -/
theorem lemma1_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] {m k : ℕ}
    (hm : 3 * k ≤ m) (Q₁ Q₂ : QuadraticForm K (Fin m → K)) :
    ∃ W : Submodule K (Fin m → K),
      Module.finrank K W = k ∧ Q₁.IsTotallyIsotropic W ∧ Q₂.IsTotallyIsotropic W := by
  have htop : 3 * k ≤ Module.finrank K (⊤ : Submodule K (Fin m → K)) := by
    simpa [finrank_top, Module.finrank_pi] using hm
  obtain ⟨W, _, hW_rk, hW₁, hW₂⟩ := lemma1_isAlgClosed_aux Q₁ Q₂ k ⊤ htop
  exact ⟨W, hW_rk, hW₁, hW₂⟩

private lemma quad_baseChange_step {M₁ M₂ : Type*} [Field M₁] [Field M₂] (ι : M₁ →+* M₂)
    {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 2)
    {P' : MvPolynomial (Fin m) M₂} (hP' : P'.IsHomogeneous 2) (hPeq : P' = P.map ι)
    {p : Fin m → M₁} (hp : MvPolynomial.eval p P = 0) {U : Submodule M₁ (Fin m → M₁)}
    (hpol : ∀ u ∈ U, QuadraticMap.polar (quadraticFormOfHomog P hP) p u = 0)
    {W' : Submodule M₂ (Fin m → M₂)} (hW'U : W' ≤ baseChangeSubmodule ι U)
    (hW'0 : ∀ w ∈ W', MvPolynomial.eval w P' = 0) :
    ∀ w ∈ (M₂ ∙ (fun i ↦ ι (p i))) ⊔ W', MvPolynomial.eval w P' = 0 := by
  subst hPeq
  let Q₁ := quadraticFormOfHomog P hP; let Q₂ := quadraticFormOfHomog (P.map ι) (hP.map ι)
  have hp₂ : Q₂ (fun i ↦ ι (p i)) = 0 := by
    rw [quadraticFormOfHomog_apply, eval_map_vec, hp, map_zero]
  have hpol₂ : ∀ w ∈ W', QuadraticMap.polar Q₂ (fun i ↦ ι (p i)) w = 0 := fun w hw ↦ by
    change QuadraticMap.polarBilin Q₂ (fun i ↦ ι (p i)) w = 0
    refine Submodule.span_induction (fun y hy ↦ ?_) (map_zero _) (fun a b _ _ ha hb ↦ by
        rw [map_add, ha, hb, add_zero]) (fun c a _ ha ↦ by rw [map_smul, ha, smul_zero]) (hW'U hw)
    rcases hy with ⟨u, hu, rfl⟩
    change QuadraticMap.polar Q₂ (fun i ↦ ι (p i)) (fun i ↦ ι (u i)) = 0
    rw [QuadraticMap.polar]
    have hadd : (fun i ↦ ι (p i)) + (fun i ↦ ι (u i)) = fun i ↦ ι ((p + u) i) := by ext i; simp
    have hpol1 : quadraticFormOfHomog P hP (p + u) - quadraticFormOfHomog P hP p -
        quadraticFormOfHomog P hP u = 0 := hpol u hu
    rw [hadd, quadraticFormOfHomog_apply, quadraticFormOfHomog_apply, quadraticFormOfHomog_apply,
      eval_map_vec, eval_map_vec, eval_map_vec, ← map_sub, ← map_sub,
      ← quadraticFormOfHomog_apply hP, ← quadraticFormOfHomog_apply hP,
      ← quadraticFormOfHomog_apply hP, hpol1, map_zero]
  intro w hw; rw [← quadraticFormOfHomog_apply (hP.map ι)]
  exact eval_quad_span_sup_eq_zero Q₂ hp₂
    (fun u hu ↦ by rw [quadraticFormOfHomog_apply]; exact hW'0 u hu) hpol₂ w hw

private lemma eval_zero_of_isHomogeneous {K : Type*} [CommRing K] {m d : ℕ} (hd : 0 < d)
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous d) :
    MvPolynomial.eval 0 P = 0 := by
  simpa [zero_smul, zero_pow (by omega : d ≠ 0)] using isHomogeneous_eval_smul hP (0 : K) 0

private lemma lemma1_tower_aux {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {m : ℕ} :
    ∀ (r : ℕ) (M : IntermediateField k Ω) (V : Submodule M (Fin m → M)),
      3 * r ≤ Module.finrank M V →
      ∀ (P₁ P₂ : MvPolynomial (Fin m) M), P₁.IsHomogeneous 2 → P₂.IsHomogeneous 2 →
      ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M')
        (W : Submodule M' (Fin m → M')),
        W ≤ baseChangeSubmodule (IntermediateField.inclusion h.le).toRingHom V ∧
        Module.finrank M' W = r ∧
        (∀ v ∈ W,
          MvPolynomial.eval v (P₁.map (IntermediateField.inclusion h.le).toRingHom) = 0) ∧
        (∀ v ∈ W,
          MvPolynomial.eval v (P₂.map (IntermediateField.inclusion h.le).toRingHom) = 0) := by
  intro r; induction r with
  | zero =>
    intro M V _ P₁ P₂ hP₁ hP₂
    refine ⟨M, AdmitsDegTower.refl M, ⊥, bot_le, finrank_bot M _, ?_, ?_⟩
    · intro v hv; rw [Submodule.mem_bot] at hv; rw [hv]
      exact eval_zero_of_isHomogeneous (by decide)
        (hP₁.map (IntermediateField.inclusion (le_refl M)).toRingHom)
    · intro v hv; rw [Submodule.mem_bot] at hv; rw [hv]
      exact eval_zero_of_isHomogeneous (by decide)
        (hP₂.map (IntermediateField.inclusion (le_refl M)).toRingHom)
  | succ r ih =>
    intro M V hV P₁ P₂ hP₁ hP₂
    obtain ⟨v, hvV, hv_li⟩ := extract_three_linIndep (by omega : 3 ≤ Module.finrank M V)
    obtain ⟨M₁, h₁, x, hx0, hx₁, hx₂⟩ := exists_common_zero_three_vars (k := k) (Ω := Ω)
      (by decide : 0 < 2) (by decide : 0 < 2)
      (isHomogeneous_linearSubst v hP₁) (isHomogeneous_linearSubst v hP₂)
    let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
    let v₁ : Fin 3 → Fin m → M₁ := fun j i ↦ ι₁ (v j i)
    let p₁ : Fin m → M₁ := ∑ j : Fin 3, x j • v₁ j
    have hv₁_li : LinearIndependent M₁ v₁ := linearIndependent_map_ringHom ι₁ hv_li
    have hp₁0 : p₁ ≠ 0 := fun h0 ↦
      hx0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hv₁_li) x h0 j)
    let V₁ := baseChangeSubmodule ι₁ V
    have hp₁V : p₁ ∈ V₁ := V₁.sum_mem fun j _ ↦
      V₁.smul_mem (x j) (mem_baseChangeSubmodule_of_mem ι₁ (hvV j))
    let P₁' := P₁.map ι₁; let P₂' := P₂.map ι₁
    let Q₁ := quadraticFormOfHomog P₁' (hP₁.map ι₁)
    let Q₂ := quadraticFormOfHomog P₂' (hP₂.map ι₁)
    have hp₁_ev₁ : MvPolynomial.eval p₁ P₁' = 0 := by
      rw [← eval_linearSubst v₁ P₁' x, ← map_linearSubst ι₁ v P₁]; exact hx₁
    have hp₁_ev₂ : MvPolynomial.eval p₁ P₂' = 0 := by
      rw [← eval_linearSubst v₁ P₂' x, ← map_linearSubst ι₁ v P₂]; exact hx₂
    have hQ₁p : Q₁ p₁ = 0 := by rw [quadraticFormOfHomog_apply]; exact hp₁_ev₁
    have hQ₂p : Q₂ p₁ = 0 := by rw [quadraticFormOfHomog_apply]; exact hp₁_ev₂
    obtain ⟨K₀, hK₀V, hpK₀, hK₀_rk, hK₀_pol⟩ := finrank_ker_polar_pair Q₁ Q₂ p₁ hQ₁p hQ₂p hp₁V
    obtain ⟨U, hUK₀, hpU, hU_rk⟩ := compl_span_singleton hp₁0 hpK₀
    have hV₁_rk : 3 * (r + 1) ≤ Module.finrank M₁ V₁ :=
      hV.trans (le_finrank_baseChangeSubmodule ι₁ V)
    obtain ⟨M₂, h₂, W', hW'U, hW'_rk, hW'₁, hW'₂⟩ :=
      ih M₁ U (by omega) P₁' P₂' (hP₁.map ι₁) (hP₂.map ι₁)
    let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom; let h := h₁.trans h₂
    let ι := (IntermediateField.inclusion h.le).toRingHom
    have hι : ι = ι₂.comp ι₁ := rfl
    have hP₁map : P₁.map ι = P₁'.map ι₂ := by rw [hι, ← MvPolynomial.map_map]
    have hP₂map : P₂.map ι = P₂'.map ι₂ := by rw [hι, ← MvPolynomial.map_map]
    let p₂ : Fin m → M₂ := fun i ↦ ι₂ (p₁ i)
    have hp₂0 : p₂ ≠ 0 := fun h0 ↦ hp₁0 (funext fun i ↦ ι₂.injective (by
      have hi := congrFun h0 i; simpa [p₂] using hi))
    let W := (M₂ ∙ p₂) ⊔ W'
    have hdisj : (M₂ ∙ p₂) ⊓ W' = ⊥ := inf_span_singleton_eq_bot_of_notMem fun hpW' ↦
      not_mem_baseChangeSubmodule ι₂ hpU (hW'U hpW')
    have hW_rk : Module.finrank M₂ W = r + 1 := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (M₂ ∙ p₂) W'
      rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hp₂0, hW'_rk] at hsum; linarith
    have hWV : W ≤ baseChangeSubmodule ι V := by
      rw [hι, ← baseChangeSubmodule_comp]
      exact sup_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
        (mem_baseChangeSubmodule_of_mem ι₂ hp₁V)))
        (hW'U.trans (Submodule.span_mono (Set.image_mono (hUK₀.trans hK₀V))))
    exact ⟨M₂, h, W, hWV, hW_rk,
      quad_baseChange_step ι₂ (hP₁.map ι₁) (hP₁.map ι) hP₁map hp₁_ev₁
        (fun u hu ↦ (hK₀_pol u (hUK₀ hu)).1) hW'U (by simpa only [hP₁map] using hW'₁),
      quad_baseChange_step ι₂ (hP₂.map ι₁) (hP₂.map ι) hP₂map hp₁_ev₂
        (fun u hu ↦ (hK₀_pol u (hUK₀ hu)).2) hW'U (by simpa only [hP₂map] using hW'₂)⟩

/-- **Lemma 1** (`main.tex:307-309`, constructive tower form): two homogeneous quadratic forms in
`m ≥ 3r` variables over `M : IntermediateField k Ω` admit a common `r`-dimensional totally
isotropic subspace over an extension tower of degree at most `4`. -/
theorem lemma1_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {m r : ℕ} (hm : 3 * r ≤ m)
    {P₁ P₂ : MvPolynomial (Fin m) M} (hP₁ : P₁.IsHomogeneous 2) (hP₂ : P₂.IsHomogeneous 2) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 4 M M')
      (W : Submodule M' (Fin m → M')),
      Module.finrank M' W = r ∧
        (∀ v ∈ W,
          MvPolynomial.eval v (P₁.map (IntermediateField.inclusion h.le).toRingHom) = 0) ∧
        (∀ v ∈ W,
          MvPolynomial.eval v (P₂.map (IntermediateField.inclusion h.le).toRingHom) = 0) := by
  have htop : 3 * r ≤ Module.finrank M (⊤ : Submodule M (Fin m → M)) := by
    simpa [finrank_top, Module.finrank_pi] using hm
  obtain ⟨M', h, W, _, hW_rk, hW₁, hW₂⟩ := lemma1_tower_aux r M ⊤ htop P₁ P₂ hP₁ hP₂
  exact ⟨M', h, W, hW_rk, hW₁, hW₂⟩

end Lemma1

section Lemma2

private lemma eval_cubic_plane_eq_zero {K : Type*} [Field K] {m : ℕ}
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous 3) {p w : Fin m → K}
    (hp : MvPolynomial.eval p P = 0) (hw : MvPolynomial.eval w P = 0)
    (hlin : cubicPolarLinear P p w = 0) (hquad : cubicPolarQuad hP p w = 0) :
    ∀ u ∈ (K ∙ p) ⊔ (K ∙ w), MvPolynomial.eval u P = 0 := by
  intro u hu; obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  by_cases hb : b = 0
  · simp [hb, isHomogeneous_eval_smul hP, hp]
  · have hlin_comb : a • p + b • w = b • ((a / b) • p + w) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hb]
    rw [hlin_comb, isHomogeneous_eval_smul hP, eval_smul_add_cubic hP, hp, hw, hlin, hquad]; ring

private lemma cubicPolar_map {M₁ M₂ : Type*} [Field M₁] [Field M₂] [CharZero M₂]
    (ι : M₁ →+* M₂) {m : ℕ} {P : MvPolynomial (Fin m) M₁} (hP : P.IsHomogeneous 3)
    (p w : Fin m → M₁) :
    cubicPolarLinear (P.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarLinear P p w) ∧
    cubicPolarQuad (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) =
      ι (cubicPolarQuad hP p w) := by
  have h1 := eval_smul_add_cubic hP p w 1; have hm1 := eval_smul_add_cubic hP p w (-1 : M₁)
  have h1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) 1
  have hm1' := eval_smul_add_cubic (hP.map ι) (fun i ↦ ι (p i)) (fun i ↦ ι (w i)) (-1 : M₂)
  have hadd1 : (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) = fun i ↦ ι ((p + w) i) := by ext i; simp
  have hsub1 : (-1 : M₂) • (fun i ↦ ι (p i)) + (fun i ↦ ι (w i)) =
      fun i ↦ ι (((-1 : M₁) • p + w) i) := by ext i; simp
  rw [one_smul] at h1 h1'
  rw [hadd1, eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at h1'
  rw [hsub1, eval_map_vec, eval_map_vec ι P p, eval_map_vec ι P w] at hm1'
  have hL := congrArg ι h1; have hR := congrArg ι hm1
  simp only [map_add, map_mul, map_pow, map_one, map_neg, one_pow, one_mul, neg_one_mul,
    neg_one_pow_two] at hL hR h1' hm1'
  have hneg3 : (-1 : M₂) ^ 3 = -1 := by norm_num
  rw [hneg3] at hR hm1'
  have e1 := hL.symm.trans h1'; have e2 := hR.symm.trans hm1'
  refine ⟨mul_left_cancel₀ two_ne_zero ?_, mul_left_cancel₀ two_ne_zero ?_⟩
  · linear_combination -(e1 + e2)
  · linear_combination -(e1 - e2)

private lemma extract_cubic_polar_compl {K : Type*} [Field K] {m : ℕ} (hm : 5 ≤ m)
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous 3) {p : Fin m → K}
    (hp0 : p ≠ 0) (hp : MvPolynomial.eval p P = 0) :
    ∃ (V' : Submodule K (Fin m → K)) (v : Fin 3 → Fin m → K),
      V' ≤ LinearMap.ker (cubicPolarLinear P p) ∧ p ∉ V' ∧
        (∀ i, v i ∈ V') ∧ LinearIndependent K v := by
  let K₀ := LinearMap.ker (cubicPolarLinear P p)
  have hpK₀ : p ∈ K₀ := (cubicPolarLinear_self hP hp).1
  have hrk := LinearMap.finrank_range_add_finrank_ker (cubicPolarLinear P p)
  have hrange : Module.finrank K (LinearMap.range (cubicPolarLinear P p)) ≤ 1 :=
    (Submodule.finrank_le _).trans (by simp [Module.finrank_self])
  simp only [Module.finrank_pi, Fintype.card_fin] at hrk
  have hK₀_ge : 4 ≤ Module.finrank K K₀ := by dsimp [K₀]; omega
  obtain ⟨V', hV'K₀, hpV', hV'_rk⟩ := compl_span_singleton hp0 hpK₀
  obtain ⟨v, hvV', hv_li⟩ := extract_three_linIndep (by omega : 3 ≤ Module.finrank K V')
  exact ⟨V', v, hV'K₀, hpV', hvV', hv_li⟩

private lemma exists_cubic_zero_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω]
    [IsAlgClosed Ω] [Algebra k Ω] {M : IntermediateField k Ω} {m : ℕ} (hm : 5 ≤ m)
    {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 3) :
    ∃ (M₁ : IntermediateField k Ω) (h₁ : AdmitsDegTower k 6 M M₁) (p₁ : Fin m → M₁),
      p₁ ≠ 0 ∧
        MvPolynomial.eval p₁ (P.map (IntermediateField.inclusion h₁.le).toRingHom) = 0 := by
  let i0 : Fin m := ⟨0, by omega⟩; let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e₀ : Fin m → M := Pi.single i0 1
  by_cases he₀ : MvPolynomial.eval e₀ P = 0
  · exact ⟨M, AdmitsDegTower.refl M, e₀,
      fun h0 ↦ (one_ne_zero (α := M)) (by simpa [e₀] using congrFun h0 i0),
      by simpa [MvPolynomial.map_id] using he₀⟩
  · let v : Fin m → M[X] := fun i ↦ if i = i0 then X else if i = i1 then 1 else 0
    let f : M[X] := MvPolynomial.eval₂ C v P
    have hv : ∀ i, (v i).natDegree ≤ 1 := fun i ↦ by dsimp [v]; split_ifs <;> simp
    have hcoeff3 : f.coeff 3 = MvPolynomial.eval e₀ P := by
      dsimp [f]; rw [P.as_sum, MvPolynomial.eval₂_sum, Polynomial.finsetSum_coeff, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial]
      have hsd : ∑ i : Fin m, s i = 3 := by
        have hd := hP (MvPolynomial.mem_support_iff.mp hs)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at hd; simpa using hd
      by_cases hex : ∃ i : Fin m, i ≠ i0 ∧ s i ≠ 0
      · obtain ⟨i₂, hi₂_ne, hi₂_pos⟩ := hex
        have he₀_zero : s.prod (fun i b ↦ e₀ i ^ b) = 0 := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
          exact Finset.prod_eq_zero (Finset.mem_univ i₂) (by simp [e₀, hi₂_ne, hi₂_pos])
        have hlt : (C (P.coeff s) * s.prod fun i b ↦ v i ^ b).natDegree < 3 := by
          refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
          rw [Finsupp.prod]; refine (Polynomial.natDegree_prod_le _ _).trans_lt ?_
          have hsum_deg : ∑ i ∈ s.support, (v i ^ s i).natDegree ≤ s i0 := by
            refine (Finset.sum_le_sum fun i _ ↦ Polynomial.natDegree_pow_le).trans ?_
            have hle_ite : ∑ i ∈ s.support, s i * (v i).natDegree ≤
                ∑ i ∈ s.support, (if i = i0 then s i0 else 0) :=
              Finset.sum_le_sum fun i _ ↦ by dsimp [v]; split_ifs with h <;> simp [h]
            refine hle_ite.trans ?_; rw [Finset.sum_ite_eq']; split_ifs <;> omega
          have hpair : s i0 + s i₂ ≤ ∑ j : Fin m, s j := by
            have hle := Finset.sum_le_sum_of_subset (f := s) (Finset.subset_univ {i0, i₂})
            rwa [Finset.sum_pair hi₂_ne.symm] at hle
          omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, he₀_zero, mul_zero]
      · push Not at hex
        have hs0 : s i0 = 3 := by
          have := Finset.sum_eq_single i0 (fun i _ hi ↦ hex i hi)
            (fun h ↦ absurd (Finset.mem_univ _) h)
          omega
        have hprod1 : s.prod (fun i b ↦ v i ^ b) = X ^ 3 := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finset.prod_eq_single i0
            (fun i _ hi ↦ by simp [hex i hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [v, hs0]
        have hprod2 : s.prod (fun i b ↦ e₀ i ^ b) = 1 := by
          rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finset.prod_eq_single i0
            (fun i _ hi ↦ by simp [hex i hi]) (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [e₀, hs0]
        rw [hprod1, hprod2, mul_one, Polynomial.coeff_C_mul_X_pow]; simp
    have hf3 : f.natDegree = 3 := le_antisymm (natDegree_eval₂_le_of_isHomogeneous hP hv)
      (Polynomial.le_natDegree_of_ne_zero (hcoeff3 ▸ he₀))
    obtain ⟨β, h₁, hβ, hmem⟩ := exists_tower_root_of_pos_deg (k := k) (D := 6) (M := M) (g := f)
      (by omega) (by omega)
    let M₁ : IntermediateField k Ω := M ⊔ IntermediateField.adjoin k {β}
    let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom; let x₁ : M₁ := ⟨β, hmem⟩
    let p₁ : Fin m → M₁ := fun i ↦ if i = i0 then x₁ else if i = i1 then 1 else 0
    have hvar : (fun i ↦ Polynomial.eval x₁ ((v i).map ι₁)) = p₁ := by
      ext i; dsimp [v, p₁]; split_ifs <;> simp
    refine ⟨M₁, h₁, p₁,
      fun h0 ↦ (one_ne_zero (α := M₁)) (by simpa [p₁, h01.symm] using congrFun h0 i1), ?_⟩
    rw [← hvar, ← eval_map_eval₂_C]
    exact eval_map_eq_zero_of_aeval ι₁ (algebraMap M₁ Ω) (algebraMap M₁ Ω).injective hβ

/-- **Lemma 2** (`main.tex:317-319`, geometric form): a homogeneous cubic form in `m ≥ 5`
variables over an algebraically closed field vanishes identically on a `2`-dimensional
subspace. -/
theorem lemma2_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] {m : ℕ} (hm : 5 ≤ m)
    {P : MvPolynomial (Fin m) K} (hP : P.IsHomogeneous 3) :
    ∃ W : Submodule K (Fin m → K),
      Module.finrank K W = 2 ∧ ∀ v ∈ W, MvPolynomial.eval v P = 0 := by
  obtain ⟨p, hp0, hp⟩ := IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt
    (K := K) (by simp; omega : Fintype.card (Fin 1) < Fintype.card (Fin m))
    (d := fun _ ↦ 3) (fun _ ↦ by decide) (g := fun _ ↦ P) (fun _ ↦ hP)
  have hp' : MvPolynomial.eval p P = 0 := hp 0
  obtain ⟨V', v, hV'K₀, hpV', hvV', hv_li⟩ := extract_cubic_polar_compl hm hP hp0 hp'
  obtain ⟨x, hx0, hx⟩ := IsAlgClosed.exists_eval_eq_zero_of_isHomogeneous_of_card_lt
    (K := K) (by decide : Fintype.card (Fin 2) < Fintype.card (Fin 3))
    (d := ![2, 3]) (fun j ↦ by fin_cases j <;> decide)
    (g := ![quadSlicePoly (cubicPolarQuad hP p) v, linearSubst v P])
    (fun j ↦ by
      fin_cases j
      · exact isHomogeneous_quadSlicePoly _ v
      · exact isHomogeneous_linearSubst v hP)
  let w : Fin m → K := ∑ j : Fin 3, x j • v j
  have hw0 : w ≠ 0 := fun h0 ↦
    hx0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hv_li) x h0 j)
  have hwV' : w ∈ V' := V'.sum_mem fun j _ ↦ V'.smul_mem (x j) (hvV' j)
  have hw_not : w ∉ (K ∙ p) := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    by_cases hc0 : c = 0
    · exact hw0 (by rw [← hc, hc0, zero_smul])
    · have hc' : c • p = w := hc
      rw [← hc'] at hwV'
      exact hpV' (by simpa [hc0] using V'.smul_mem c⁻¹ hwV')
  have hdisj : (K ∙ p) ⊓ (K ∙ w) = ⊥ := by
    rw [inf_comm]; exact inf_span_singleton_eq_bot_of_notMem hw_not
  let W := (K ∙ p) ⊔ (K ∙ w)
  have hW_rk : Module.finrank K W = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ p) (K ∙ w)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hp0,
      finrank_span_singleton hw0] at hsum
    omega
  exact ⟨W, hW_rk, eval_cubic_plane_eq_zero hP hp' (by simpa [eval_linearSubst, w] using hx 1)
    (hV'K₀ hwV') (by simpa [eval_quadSlicePoly, w] using hx 0)⟩

/-- **Lemma 2** (`main.tex:317-319`, constructive tower form): a homogeneous cubic form in `m ≥ 5`
variables over `M : IntermediateField k Ω` vanishes identically on a `2`-dimensional subspace
over an extension tower of degree at most `6`. -/
theorem lemma2_tower {k Ω : Type*} [Field k] [CharZero k] [Field Ω] [IsAlgClosed Ω]
    [Algebra k Ω] {M : IntermediateField k Ω} {m : ℕ} (hm : 5 ≤ m)
    {P : MvPolynomial (Fin m) M} (hP : P.IsHomogeneous 3) :
    ∃ (M' : IntermediateField k Ω) (h : AdmitsDegTower k 6 M M')
      (W : Submodule M' (Fin m → M')),
      Module.finrank M' W = 2 ∧
        ∀ v ∈ W,
          MvPolynomial.eval v (P.map (IntermediateField.inclusion h.le).toRingHom) = 0 := by
  obtain ⟨M₁, h₁, p₁, hp₁0, hp₁⟩ := exists_cubic_zero_tower hm hP
  let ι₁ := (IntermediateField.inclusion h₁.le).toRingHom
  let P₁ := P.map ι₁; have hP₁ : P₁.IsHomogeneous 3 := hP.map ι₁
  obtain ⟨V', v, hV'K₀, hp₁V', hvV', hv_li⟩ := extract_cubic_polar_compl hm hP₁ hp₁0 hp₁
  obtain ⟨M₂, h₂, x, hx0, hx₁, hx₂⟩ := exists_common_zero_three_vars (k := k) (Ω := Ω)
    (by decide : 0 < 2) (by decide : 0 < 3)
    (isHomogeneous_quadSlicePoly (cubicPolarQuad hP₁ p₁) v) (isHomogeneous_linearSubst v hP₁)
  let ι₂ := (IntermediateField.inclusion h₂.le).toRingHom; let h := h₁.trans h₂
  let ι := (IntermediateField.inclusion h.le).toRingHom
  have hP₂ : P.map ι = P₁.map ι₂ := by
    change P.map (ι₂.comp ι₁) = P₁.map ι₂; rw [← MvPolynomial.map_map]
  let p₂ : Fin m → M₂ := fun i ↦ ι₂ (p₁ i)
  let v₂ : Fin 3 → Fin m → M₂ := fun j i ↦ ι₂ (v j i)
  let w : Fin m → M₂ := ∑ j : Fin 3, x j • v₂ j
  have hp₂0 : p₂ ≠ 0 := fun h0 ↦ hp₁0 (funext fun i ↦ ι₂.injective (by
    have hi := congrFun h0 i; simpa [p₂] using hi))
  have hv₂_li : LinearIndependent M₂ v₂ := linearIndependent_map_ringHom ι₂ hv_li
  have hw0 : w ≠ 0 := fun h0 ↦
    hx0 (funext fun j ↦ (Fintype.linearIndependent_iff.mp hv₂_li) x h0 j)
  have hwV' : w ∈ baseChangeSubmodule ι₂ V' := (baseChangeSubmodule ι₂ V').sum_mem fun j _ ↦
    Submodule.smul_mem _ (x j) (mem_baseChangeSubmodule_of_mem ι₂ (hvV' j))
  have hw_not : w ∉ (M₂ ∙ p₂) := fun hmem ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    by_cases hc0 : c = 0
    · exact hw0 (by rw [← hc, hc0, zero_smul])
    · exact not_mem_baseChangeSubmodule ι₂ hp₁V' (by
        have hmem' := (baseChangeSubmodule ι₂ V').smul_mem c⁻¹ (hc ▸ hwV')
        simpa [p₂, hc0] using hmem')
  have hdisj : (M₂ ∙ p₂) ⊓ (M₂ ∙ w) = ⊥ := by
    rw [inf_comm]; exact inf_span_singleton_eq_bot_of_notMem hw_not
  let W := (M₂ ∙ p₂) ⊔ (M₂ ∙ w)
  have hW_rk : Module.finrank M₂ W = 2 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (M₂ ∙ p₂) (M₂ ∙ w)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hp₂0,
      finrank_span_singleton hw0] at hsum
    omega
  have hp₂_eval : MvPolynomial.eval p₂ (P.map ι) = 0 := by
    rw [hP₂, eval_map_vec, hp₁, map_zero]
  have hw_eval : MvPolynomial.eval w (P.map ι) = 0 := by
    rw [hP₂, ← eval_linearSubst v₂ (P₁.map ι₂) x, ← map_linearSubst ι₂ v P₁]; exact hx₂
  have hlin : cubicPolarLinear (P.map ι) p₂ w = 0 := by
    rw [hP₂]; simp only [w, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hvj : cubicPolarLinear P₁ p₁ (v j) = 0 := hV'K₀ (hvV' j)
    rw [(cubicPolar_map ι₂ hP₁ p₁ (v j)).1, hvj, map_zero, mul_zero]
  have hquad : cubicPolarQuad (hP.map ι) p₂ w = 0 := by
    have hpol_map : ∀ j l : Fin 3,
        QuadraticMap.polar (cubicPolarQuad (hP.map ι) p₂) (v₂ j) (v₂ l) =
          ι₂ (QuadraticMap.polar (cubicPolarQuad hP₁ p₁) (v j) (v l)) := fun j l ↦ by
      rw [QuadraticMap.polar, QuadraticMap.polar, map_sub, map_sub]
      have hadd : v₂ j + v₂ l = fun i ↦ ι₂ ((v j + v l) i) := by ext i; simp [v₂]
      simp only [hP₂]
      rw [hadd, (cubicPolar_map ι₂ hP₁ p₁ (v j + v l)).2, (cubicPolar_map ι₂ hP₁ p₁ (v j)).2,
        (cubicPolar_map ι₂ hP₁ p₁ (v l)).2]
    have hslice : (quadSlicePoly (cubicPolarQuad hP₁ p₁) v).map ι₂ =
        quadSlicePoly (cubicPolarQuad (hP.map ι) p₂) v₂ := by
      simp only [quadSlicePoly, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
      have hq : ∀ j : Fin 3, ι₂ (cubicPolarQuad hP₁ p₁ (v j)) =
          cubicPolarQuad (hP.map ι) p₂ (v₂ j) := fun j ↦ by
        simp only [hP₂]; exact (cubicPolar_map ι₂ hP₁ p₁ (v j)).2.symm
      rw [hq 0, hq 1, hq 2, ← hpol_map 0 1, ← hpol_map 0 2, ← hpol_map 1 2]
    rw [← eval_quadSlicePoly (cubicPolarQuad (hP.map ι) p₂) v₂ x, ← hslice]; exact hx₁
  exact ⟨M₂, h, W, hW_rk, eval_cubic_plane_eq_zero (hP.map ι) hp₂_eval hw_eval hlin hquad⟩

end Lemma2

end Papers.arxiv_2107_01006

end
