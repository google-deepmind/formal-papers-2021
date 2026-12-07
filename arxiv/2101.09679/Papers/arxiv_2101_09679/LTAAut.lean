module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Geiselhart, Ahmed Elkelesh, Moustafa
   Ebada, Sebastian Cammerer, Stephan ten Brink, "On the Automorphism Group of Polar Codes",
   arXiv:2101.09679 (v1), https://arxiv.org/abs/2101.09679. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2101_09679.BLTA

/-!
# Containment of LTA(2, n) in the Automorphism Group of Decreasing Monomial Codes

This module formalizes the inclusion `LTA(2, n) ⊆ Aut(C)` (Section II-D of Geiselhart et al.,
*On the Automorphism Group of Polar Codes*, `arXiv:2101.09679v3`, originally due to Bardet et
al.):

* Elementary translations `x ↦ x + e_k` and lower transvections `x ↦ (I + E_{i,j}) x` (`j < i`)
  map every monomial `∏ r ∈ S, x_r` (`S ∈ I`) into the decreasing monomial code `monomialCode n I`.
* Row-by-row Gaussian elimination factors every invertible lower-triangular matrix over `𝔽₂` into
  lower transvections, generating `LTA n` and yielding `lta_le_permutationAut`.

## Main declarations

* `Papers.«arxiv-2101.09679».funCongrLeftPermHom`.
* `Papers.«arxiv-2101.09679».lowerTransvectionGL`.
* `Papers.«arxiv-2101.09679».lta_le_permutationAut`.
* `Papers.«arxiv-2101.09679».mem_permutationAut_of_mem_lta`.
* `Papers.«arxiv-2101.09679».isBlockLowerTriangular_permGL_iff`,
  `Papers.«arxiv-2101.09679».permGL_eq_zero_of_blockIndex_ne`,
  `Papers.«arxiv-2101.09679».permGL_isLowerTriangular_iff`,
  `Papers.«arxiv-2101.09679».coordPermOfVarPerm_mem_lta_iff`.

## Source correspondence

* `PolarAutomorphisms.tex` (Section II-D, Section IV).

## Formalization notes

None.
-/

@[expose] public section

open Finset Matrix OrderDual Submodule

namespace Papers.arxiv_2101_09679

/-- Group homomorphism mapping `g : Equiv.Perm (Fin (2 ^ n))` to the coordinate permutation
`LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm`. -/
def funCongrLeftPermHom (n : ℕ) :
    Equiv.Perm (Fin (2 ^ n)) →*
      ((Fin (2 ^ n) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 ^ n) → ZMod 2)) where
  toFun g := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm
  map_one' := by
    ext v j
    simp [Equiv.Perm.one_def]
  map_mul' g₁ g₂ := by
    ext v j
    simp [Equiv.Perm.mul_def]

@[simp]
theorem funCongrLeftPermHom_apply (n : ℕ) (g : Equiv.Perm (Fin (2 ^ n))) :
    funCongrLeftPermHom n g = LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm :=
  rfl

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rfl

/-- Elementary lower transvection matrix `I + E_{i,j}` (`j < i`) in `GL_n(ZMod 2)`. -/
def lowerTransvectionGL {n : ℕ} (i j : Fin n) (hji : j < i) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) where
  val := Matrix.transvection i j 1
  inv := Matrix.transvection i j 1
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j (ne_of_gt hji) (1 : ZMod 2) 1]
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h2, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j (ne_of_gt hji) (1 : ZMod 2) 1]
    have h2 : (1 : ZMod 2) + 1 = 0 := rfl
    rw [h2, Matrix.transvection_zero]

@[simp]
theorem lowerTransvectionGL_val {n : ℕ} (i j : Fin n) (hji : j < i) :
    (lowerTransvectionGL i j hji).val = Matrix.transvection i j 1 :=
  rfl

private lemma lowerTransvection_mulVec {n : ℕ} (i j : Fin n) (x : Fin n → ZMod 2) :
    (Matrix.transvection i j (1 : ZMod 2)).mulVec x = x + x j • Pi.single i 1 := by
  ext r
  rw [Matrix.mulVec, dotProduct, Matrix.transvection]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, one_mul, zero_mul,
    ite_mul, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_add_distrib]
  by_cases hri : r = i
  · subst hri
    simp
  · have hzero : (∑ c : Fin n, if i = r ∧ j = c then x c else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      simp [Ne.symm hri]
    simp [hri, hzero]

private lemma involutive_mem_permutationAut_of_generators {n : ℕ}
    {I : Finset (Finset (Fin n))} {g : Equiv.Perm (Fin (2 ^ n))}
    (hinv : g * g = 1)
    (hgen : ∀ S ∈ I, (funCongrLeftPermHom n g) (evalMonomial n S) ∈ monomialCode n I) :
    g ∈ (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) := by
  rw [Subgroup.mem_comap, TauCeti.mem_permutationAut]
  refine ⟨TauCeti.funCongrLeft_mem_permutationGroup _, ?_⟩
  have hle : (monomialCode n I).map (funCongrLeftPermHom n g : (Fin (2 ^ n) → ZMod 2) →ₗ[ZMod 2]
      (Fin (2 ^ n) → ZMod 2)) ≤ monomialCode n I := by
    rw [monomialCode_def, Submodule.map_span_le]
    rintro _ ⟨S, hS, rfl⟩
    exact hgen S hS
  refine le_antisymm hle fun v hv ↦ ?_
  have hgg : (funCongrLeftPermHom n g) ((funCongrLeftPermHom n g) v) = v := by
    have h1 := congrArg (fun f ↦ f v) (map_mul (funCongrLeftPermHom n) g g)
    rw [hinv, map_one] at h1
    exact h1.symm
  rw [← hgg]
  exact Submodule.mem_map_of_mem (hle (Submodule.mem_map_of_mem hv))

private lemma shiftCoordPerm_mem_permutationAut {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) (k : Fin n) :
    affineCoordPerm 1 (Pi.single k 1) ∈
      (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) := by
  have hinv : affineCoordPerm (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) (Pi.single k 1) *
      affineCoordPerm 1 (Pi.single k 1) = 1 := by
    rw [affineCoordPerm_mul, mul_one, Units.val_one, Matrix.one_mulVec]
    have hzero : (Pi.single k 1 : Fin n → ZMod 2) + Pi.single k 1 = 0 := by
      ext r; simp [zmod2_add_self]
    rw [hzero, affineCoordPerm_one_zero]
  refine involutive_mem_permutationAut_of_generators hinv fun S hS ↦ ?_
  have hsymm : (affineCoordPerm (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
      (Pi.single k 1)).symm = affineCoordPerm 1 (Pi.single k 1) := by
    change (affineCoordPerm 1 (Pi.single k 1))⁻¹ = affineCoordPerm 1 (Pi.single k 1)
    exact inv_eq_of_mul_eq_one_right hinv
  by_cases hkS : k ∈ S
  · have heq : (funCongrLeftPermHom n (affineCoordPerm 1 (Pi.single k 1))) (evalMonomial n S) =
        evalMonomial n S + evalMonomial n (S.erase k) := by
      ext j
      obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
      rw [binEquiv_symm_apply, funCongrLeftPermHom_apply, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply, hsymm, affineCoordPerm_binToFin, Units.val_one,
        Matrix.one_mulVec, Pi.add_apply, evalMonomial_binToFin, evalMonomial_binToFin,
        evalMonomial_binToFin]
      rw [← Finset.mul_prod_erase S _ hkS, ← Finset.mul_prod_erase S _ hkS]
      have hprod : ∏ r ∈ S.erase k, (x + (Pi.single k 1 : Fin n → ZMod 2)) r =
          ∏ r ∈ S.erase k, x r := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        have hrk : r ≠ k := (Finset.mem_erase.mp hr).1
        simp [hrk]
      rw [hprod]
      simp only [Pi.add_apply, Pi.single_eq_same]
      ring
    rw [heq]
    exact Submodule.add_mem _ (evalMonomial_mem_monomialCode hS)
      (evalMonomial_mem_monomialCode (hI hS (monomialLE_of_subset (Finset.erase_subset k S))))
  · have heq : (funCongrLeftPermHom n (affineCoordPerm 1 (Pi.single k 1))) (evalMonomial n S) =
        evalMonomial n S := by
      ext j
      obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective j
      rw [binEquiv_symm_apply, funCongrLeftPermHom_apply, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply, hsymm, affineCoordPerm_binToFin, Units.val_one,
        Matrix.one_mulVec, evalMonomial_binToFin, evalMonomial_binToFin]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrk : r ≠ k := fun h ↦ hkS (h ▸ hr)
      simp [hrk]
    rw [heq]
    exact evalMonomial_mem_monomialCode hS

private lemma transvectionCoordPerm_mem_permutationAut {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {i j : Fin n} (hji : j < i) :
    affineCoordPerm (lowerTransvectionGL i j hji) 0 ∈
      (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) := by
  have hinv : affineCoordPerm (lowerTransvectionGL i j hji) 0 *
      affineCoordPerm (lowerTransvectionGL i j hji) 0 = 1 := by
    rw [affineCoordPerm_mul, Matrix.mulVec_zero, add_zero]
    have hmul : lowerTransvectionGL i j hji * lowerTransvectionGL i j hji = 1 := by
      apply Units.ext
      change Matrix.transvection i j (1 : ZMod 2) * Matrix.transvection i j 1 = 1
      rw [Matrix.transvection_mul_transvection_same i j (ne_of_gt hji) (1 : ZMod 2) 1]
      have h2 : (1 : ZMod 2) + 1 = 0 := rfl
      rw [h2, Matrix.transvection_zero]
    rw [hmul, affineCoordPerm_one_zero]
  refine involutive_mem_permutationAut_of_generators hinv fun S hS ↦ ?_
  have hsymm : (affineCoordPerm (lowerTransvectionGL i j hji) 0).symm =
      affineCoordPerm (lowerTransvectionGL i j hji) 0 := by
    change (affineCoordPerm (lowerTransvectionGL i j hji) 0)⁻¹ =
      affineCoordPerm (lowerTransvectionGL i j hji) 0
    exact inv_eq_of_mul_eq_one_right hinv
  by_cases hiS : i ∈ S
  · by_cases hjS : j ∈ S
    · have hj_erase : j ∈ S.erase i := Finset.mem_erase.mpr ⟨ne_of_lt hji, hjS⟩
      have heq : (funCongrLeftPermHom n (affineCoordPerm (lowerTransvectionGL i j hji) 0))
          (evalMonomial n S) = evalMonomial n S + evalMonomial n (S.erase i) := by
        ext coord
        obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective coord
        rw [binEquiv_symm_apply, funCongrLeftPermHom_apply, LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply, hsymm, affineCoordPerm_binToFin, add_zero,
          lowerTransvectionGL_val, lowerTransvection_mulVec, Pi.add_apply,
          evalMonomial_binToFin, evalMonomial_binToFin, evalMonomial_binToFin]
        rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase S _ hiS]
        have hprod : ∏ r ∈ S.erase i, (x + x j • (Pi.single i 1 : Fin n → ZMod 2)) r =
            ∏ r ∈ S.erase i, x r := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          simp [hri]
        rw [hprod, ← Finset.mul_prod_erase (S.erase i) _ hj_erase]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        calc
          (x i + x j) * (x j * ∏ r ∈ (S.erase i).erase j, x r) =
              x i * (x j * ∏ r ∈ (S.erase i).erase j, x r) +
                (x j * x j) * ∏ r ∈ (S.erase i).erase j, x r := by ring
          _ = x i * (x j * ∏ r ∈ (S.erase i).erase j, x r) +
                x j * ∏ r ∈ (S.erase i).erase j, x r := by rw [zmod2_mul_self]
      rw [heq]
      exact Submodule.add_mem _ (evalMonomial_mem_monomialCode hS)
        (evalMonomial_mem_monomialCode (hI hS (monomialLE_of_subset (Finset.erase_subset i S))))
    · have hj_not_erase : j ∉ S.erase i := fun h ↦ hjS (Finset.mem_of_mem_erase h)
      have heq : (funCongrLeftPermHom n (affineCoordPerm (lowerTransvectionGL i j hji) 0))
          (evalMonomial n S) = evalMonomial n S + evalMonomial n (S.erase i ∪ {j}) := by
        ext coord
        obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective coord
        rw [binEquiv_symm_apply, funCongrLeftPermHom_apply, LinearEquiv.funCongrLeft_apply,
          LinearMap.funLeft_apply, hsymm, affineCoordPerm_binToFin, add_zero,
          lowerTransvectionGL_val, lowerTransvection_mulVec, Pi.add_apply,
          evalMonomial_binToFin, evalMonomial_binToFin, evalMonomial_binToFin]
        rw [← Finset.mul_prod_erase S _ hiS, ← Finset.mul_prod_erase S _ hiS,
          Finset.prod_union (Finset.disjoint_singleton_right.mpr hj_not_erase),
          Finset.prod_singleton]
        have hprod : ∏ r ∈ S.erase i, (x + x j • (Pi.single i 1 : Fin n → ZMod 2)) r =
            ∏ r ∈ S.erase i, x r := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          simp [hri]
        rw [hprod]
        simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
        ring
      rw [heq]
      exact Submodule.add_mem _ (evalMonomial_mem_monomialCode hS)
        (evalMonomial_mem_monomialCode
          (hI hS (monomialLE_erase_union_singleton hiS hj_not_erase (le_of_lt hji))))
  · have heq : (funCongrLeftPermHom n (affineCoordPerm (lowerTransvectionGL i j hji) 0))
        (evalMonomial n S) = evalMonomial n S := by
      ext coord
      obtain ⟨x, rfl⟩ := (binEquiv n).symm.surjective coord
      rw [binEquiv_symm_apply, funCongrLeftPermHom_apply, LinearEquiv.funCongrLeft_apply,
        LinearMap.funLeft_apply, hsymm, affineCoordPerm_binToFin, add_zero,
        lowerTransvectionGL_val, lowerTransvection_mulVec,
        evalMonomial_binToFin, evalMonomial_binToFin]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hri : r ≠ i := fun h ↦ hiS (h ▸ hr)
      simp [hri]
    rw [heq]
    exact evalMonomial_mem_monomialCode hS

private def ltaGenerators (n : ℕ) : Set (Equiv.Perm (Fin (2 ^ n))) :=
  {g | (∃ k : Fin n, g = affineCoordPerm 1 (Pi.single k 1)) ∨
    (∃ (i j : Fin n) (hji : j < i), g = affineCoordPerm (lowerTransvectionGL i j hji) 0)}

private lemma translation_mem_closure_ltaGenerators {n : ℕ} (b : Fin n → ZMod 2) :
    affineCoordPerm 1 b ∈ Subgroup.closure (ltaGenerators n) := by
  have hb : b = ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ b k = 1), Pi.single k 1 := by
    ext r
    rw [Finset.sum_apply]
    by_cases hbr : b r = 1
    · rw [Finset.sum_eq_single r]
      · simp [hbr]
      · intro k _ hkr
        simp [Ne.symm hkr]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hbr⟩)).elim
    · have hbr0 : b r = 0 := by
        rcases zmod2_eq_zero_or_one (b r) with h0 | h1
        · exact h0
        · exact absurd h1 hbr
      rw [hbr0, eq_comm]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkr : k ≠ r := fun h ↦ by
        subst h
        exact hbr (Finset.mem_filter.mp hk).2
      simp [hkr]
  rw [hb]
  induction (Finset.univ.filter fun k : Fin n ↦ b k = 1) using Finset.induction with
  | empty =>
    simp
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk]
    have hsplit : affineCoordPerm (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod 2))
        (Pi.single k 1 + ∑ x ∈ S, Pi.single x 1) =
        affineCoordPerm 1 (Pi.single k 1) * affineCoordPerm 1 (∑ x ∈ S, Pi.single x 1) := by
      rw [affineCoordPerm_mul, mul_one, Units.val_one, Matrix.one_mulVec, add_comm]
    rw [hsplit]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)) ih

private def IsUnitLowerTriangular {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  M.IsLowerTriangular ∧ ∀ i : Fin n, M i i = 1

private lemma isUnitLowerTriangular_of_isLowerTriangular {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hA : A.val.IsLowerTriangular) :
    IsUnitLowerTriangular A.val := by
  refine ⟨hA, fun i ↦ ?_⟩
  have hdet : IsUnit A.val.det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    exact A.det.isUnit
  rw [Matrix.det_of_isLowerTriangular A.val hA, IsUnit.prod_iff] at hdet
  have hi := hdet i (Finset.mem_univ i)
  rcases zmod2_eq_zero_or_one (A.val i i) with h0 | h1
  · simp [h0] at hi
  · exact h1

private lemma transvection_mul_unitLowerTriangular {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : IsUnitLowerTriangular M)
    {k : ℕ} (hk : k < n)
    (hrows : ∀ r : Fin n, r.val < k → ∀ c : Fin n,
      M r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c)
    {j : Fin n} (hji : j < (⟨k, hk⟩ : Fin n)) (hMij : M (⟨k, hk⟩ : Fin n) j = 1) :
    IsUnitLowerTriangular (Matrix.transvection (⟨k, hk⟩ : Fin n) j (1 : ZMod 2) * M) ∧
      (∀ r : Fin n, r.val < k → ∀ c : Fin n,
        (Matrix.transvection (⟨k, hk⟩ : Fin n) j (1 : ZMod 2) * M) r c =
          (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c) ∧
      (Matrix.transvection (⟨k, hk⟩ : Fin n) j (1 : ZMod 2) * M) (⟨k, hk⟩ : Fin n) j = 0 ∧
      (∀ c : Fin n, c ≠ j →
        (Matrix.transvection (⟨k, hk⟩ : Fin n) j (1 : ZMod 2) * M) (⟨k, hk⟩ : Fin n) c =
          M (⟨k, hk⟩ : Fin n) c) := by
  let i : Fin n := ⟨k, hk⟩
  have hentry : ∀ r c : Fin n,
      (Matrix.transvection i j (1 : ZMod 2) * M) r c = if r = i then M i c + M j c else M r c := by
    intro r c
    rw [Matrix.transvection, Matrix.add_mul, Matrix.one_mul, Matrix.add_apply, Matrix.mul_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single j]
      · simp
      · intro s _ hsj
        simp [Ne.symm hsj]
      · intro hnot
        exact (hnot (Finset.mem_univ j)).elim
    · rw [Finset.sum_eq_zero]
      · simp [hri]
      · intro s _
        simp [Ne.symm hri]
  have hjrow : ∀ c : Fin n, M j c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) j c := hrows j hji
  refine ⟨⟨fun r c hrc ↦ ?_, fun r ↦ ?_⟩, fun r hr c ↦ ?_, ?_, fun c hcj ↦ ?_⟩
  · rw [hentry]
    split_ifs with hri
    · subst hri
      have hjc : j ≠ c := ne_of_lt (lt_trans hji hrc)
      rw [hM.1 hrc, hjrow, Matrix.one_apply_ne hjc, add_zero]
    · exact hM.1 hrc
  · rw [hentry]
    split_ifs with hri
    · subst hri
      have hji' : j ≠ i := ne_of_lt hji
      rw [hM.2 i, hjrow, Matrix.one_apply_ne hji', add_zero]
    · exact hM.2 r
  · rw [hentry]
    have hri : r ≠ i := fun h ↦ Nat.ne_of_lt hr (congrArg Fin.val h)
    simp [hri, hrows r hr c]
  · rw [hentry ⟨k, hk⟩ j]
    simp only [i, ↓reduceIte]
    rw [hMij, hM.2 j, zmod2_add_self]
  · rw [hentry ⟨k, hk⟩ c]
    simp only [i, ↓reduceIte]
    rw [hjrow c, Matrix.one_apply_ne (Ne.symm hcj), add_zero]

private lemma exists_lowerTransvectionProd_elim_row {n : ℕ}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (hM : IsUnitLowerTriangular M)
    {k : ℕ} (hk : k < n)
    (hrows : ∀ r : Fin n, r.val < k → ∀ c : Fin n,
      M r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c) :
    ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      E ∈ Subgroup.closure {T | ∃ (a b : Fin n) (hba : b < a), T = lowerTransvectionGL a b hba} ∧
      IsUnitLowerTriangular (E.val * M) ∧
      ∀ r : Fin n, r.val < k + 1 → ∀ c : Fin n,
        (E.val * M) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c := by
  let i : Fin n := ⟨k, hk⟩
  suffices h : ∀ (S : Finset (Fin n)), (∀ j ∈ S, j < i) →
      ∀ (N : Matrix (Fin n) (Fin n) (ZMod 2)), IsUnitLowerTriangular N →
      (∀ r : Fin n, r.val < k → ∀ c : Fin n,
        N r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c) →
      (∀ j : Fin n, j < i → N i j = 1 → j ∈ S) →
      ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
        E ∈ Subgroup.closure {T | ∃ (a b : Fin n) (hba : b < a), T = lowerTransvectionGL a b hba} ∧
        IsUnitLowerTriangular (E.val * N) ∧
        ∀ r : Fin n, r.val < k + 1 → ∀ c : Fin n,
          (E.val * N) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c by
    refine h (Finset.univ.filter fun j : Fin n ↦ j < i ∧ M i j = 1)
      (fun j hj ↦ (Finset.mem_filter.mp hj).2.1) M hM hrows
      (fun j hji hMij ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hji, hMij⟩)
  intro S
  induction S using Finset.induction with
  | empty =>
    intro _ N hN hrowsN hzero
    refine ⟨1, Subgroup.one_mem _, by simpa using hN, fun r hr c ↦ ?_⟩
    simp only [Units.val_one, Matrix.one_mul]
    by_cases hrk : r.val < k
    · exact hrowsN r hrk c
    · have hri : r = i := Fin.ext (by dsimp [i]; omega)
      subst hri
      rcases lt_trichotomy c i with hci | rfl | hic
      · have hzero' : N i c ≠ 1 := fun h1 ↦ by simpa using hzero c hci h1
        have hN0 : N i c = 0 := by
          rcases zmod2_eq_zero_or_one (N i c) with h0 | h1
          · exact h0
          · exact absurd h1 hzero'
        rw [hN0, Matrix.one_apply_ne (ne_of_gt hci)]
      · rw [hN.2 i, Matrix.one_apply_eq]
      · rw [hN.1 hic, Matrix.one_apply_ne (ne_of_lt hic)]
  | @insert j S' hjS' ih =>
    intro hS N hN hrowsN hsub
    have hji : j < i := hS j (Finset.mem_insert_self j S')
    by_cases hNij : N i j = 1
    · obtain ⟨hN', hrows', hN'ij, hN'other⟩ :=
        transvection_mul_unitLowerTriangular hN hk hrowsN hji hNij
      obtain ⟨E', hE'mem, hE'N, hE'rows⟩ := ih
        (fun s hs ↦ hS s (Finset.mem_insert_of_mem hs))
        (Matrix.transvection i j (1 : ZMod 2) * N) hN' hrows'
        (fun s hsi hNs ↦ by
          have hsne : s ≠ j := fun h ↦ by
            subst h
            change (Matrix.transvection i s (1 : ZMod 2) * N) i s = 1 at hNs
            rw [hN'ij] at hNs
            exact zero_ne_one hNs
          rw [hN'other s hsne] at hNs
          rcases Finset.mem_insert.mp (hsub s hsi hNs) with rfl | hs'
          · exact (hsne rfl).elim
          · exact hs')
      refine ⟨E' * lowerTransvectionGL i j hji,
        Subgroup.mul_mem _ hE'mem (Subgroup.subset_closure ⟨i, j, hji, rfl⟩), ?_, ?_⟩
      · simpa [Units.val_mul, Matrix.mul_assoc] using hE'N
      · simpa [Units.val_mul, Matrix.mul_assoc] using hE'rows
    · exact ih (fun s hs ↦ hS s (Finset.mem_insert_of_mem hs)) N hN hrowsN fun s hsi hNs ↦ by
        have hsne : s ≠ j := fun h ↦ by subst h; exact hNij hNs
        rcases Finset.mem_insert.mp (hsub s hsi hNs) with rfl | hs'
        · exact (hsne rfl).elim
        · exact hs'

private lemma unitLowerTriangular_mem_closure_transvections {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hA : A.val.IsLowerTriangular) :
    A ∈ Subgroup.closure
      {T : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) |
        ∃ (a b : Fin n) (hba : b < a), T = lowerTransvectionGL a b hba} := by
  have hunit := isUnitLowerTriangular_of_isLowerTriangular hA
  suffices h : ∀ k ≤ n, ∃ E : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      E ∈ Subgroup.closure
        {T : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) |
          ∃ (a b : Fin n) (hba : b < a), T = lowerTransvectionGL a b hba} ∧
      IsUnitLowerTriangular (E.val * A.val) ∧
      ∀ r : Fin n, r.val < k → ∀ c : Fin n,
        (E.val * A.val) r c = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) r c by
    obtain ⟨E, hEmem, _, hrows⟩ := h n le_rfl
    have hEA : E * A = 1 := by
      apply Units.ext
      ext r c
      exact hrows r r.isLt c
    have hAeq : A = E⁻¹ := eq_inv_of_mul_eq_one_right hEA
    rw [hAeq]
    exact Subgroup.inv_mem _ hEmem
  intro k hk
  induction k with
  | zero =>
    exact ⟨1, Subgroup.one_mem _, by simpa using hunit, fun r hr ↦ by omega⟩
  | succ k ih =>
    obtain ⟨E₁, hE₁mem, hE₁unit, hE₁rows⟩ := ih (by omega)
    obtain ⟨E₂, hE₂mem, hE₂unit, hE₂rows⟩ :=
      exists_lowerTransvectionProd_elim_row hE₁unit (by omega) hE₁rows
    refine ⟨E₂ * E₁, Subgroup.mul_mem _ hE₂mem hE₁mem, ?_, ?_⟩
    · simpa [Units.val_mul, Matrix.mul_assoc] using hE₂unit
    · simpa [Units.val_mul, Matrix.mul_assoc] using hE₂rows

private lemma linearLowerTriangular_mem_closure_ltaGenerators {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)} (hA : A.val.IsLowerTriangular) :
    affineCoordPerm A 0 ∈ Subgroup.closure (ltaGenerators n) := by
  have hmem := unitLowerTriangular_mem_closure_transvections hA
  refine Subgroup.closure_induction
    (p := fun B _ ↦ affineCoordPerm B 0 ∈ Subgroup.closure (ltaGenerators n))
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, j, hji, rfl⟩
    exact Subgroup.subset_closure (Or.inr ⟨i, j, hji, rfl⟩)
  · simp
  · intro B C _ _ hB hC
    have hmul : affineCoordPerm (B * C) 0 = affineCoordPerm B 0 * affineCoordPerm C 0 := by
      rw [affineCoordPerm_mul, Matrix.mulVec_zero, add_zero]
    rw [hmul]
    exact Subgroup.mul_mem _ hB hC
  · intro B _ hB
    have hinv : affineCoordPerm B⁻¹ 0 = (affineCoordPerm B 0)⁻¹ := by
      rw [affineCoordPerm_inv, Matrix.mulVec_zero, neg_zero]
    rw [hinv]
    exact Subgroup.inv_mem _ hB

private lemma lta_eq_closure_ltaGenerators (n : ℕ) :
    LTA n = Subgroup.closure (ltaGenerators n) := by
  apply le_antisymm
  · rintro _ ⟨A, b, hA, rfl⟩
    have hsplit : affineCoordPerm A b = affineCoordPerm 1 b * affineCoordPerm A 0 := by
      rw [affineCoordPerm_mul, one_mul, Units.val_one, Matrix.one_mulVec, zero_add]
    rw [hsplit]
    exact Subgroup.mul_mem _
      (translation_mem_closure_ltaGenerators b)
      (linearLowerTriangular_mem_closure_ltaGenerators
        ((isBlockLowerTriangular_singletonsPartition_iff A.val).mp hA))
  · rw [Subgroup.closure_le]
    rintro g (⟨k, rfl⟩ | ⟨i, j, hji, rfl⟩)
    · rw [SetLike.mem_coe, mem_lta_iff]
      exact ⟨1, Pi.single k 1, by simp [Matrix.IsLowerTriangular, blockTriangular_one], rfl⟩
    · rw [SetLike.mem_coe, mem_lta_iff]
      refine ⟨lowerTransvectionGL i j hji, 0, ?_, rfl⟩
      rw [lowerTransvectionGL_val, Matrix.IsLowerTriangular]
      exact Matrix.blockTriangular_transvection' (toDual_le_toDual.mpr (le_of_lt hji)) 1

/-- Containment of `LTA(2, n)` in `TauCeti.permutationAut (monomialCode n I)` for any decreasing
monomial set `I`. -/
theorem lta_le_permutationAut {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) :
    LTA n ≤ (TauCeti.permutationAut (monomialCode n I)).comap (funCongrLeftPermHom n) := by
  rw [lta_eq_closure_ltaGenerators, Subgroup.closure_le]
  rintro _ (⟨k, rfl⟩ | ⟨i, j, hji, rfl⟩)
  · exact shiftCoordPerm_mem_permutationAut hI k
  · exact transvectionCoordPerm_mem_permutationAut hI hji

/-- Every element `g ∈ LTA n` induces a permutation automorphism of a decreasing monomial code. -/
theorem mem_permutationAut_of_mem_lta {n : ℕ} {I : Finset (Finset (Fin n))}
    (hI : IsDecreasingMonomialSet I) {g : Equiv.Perm (Fin (2 ^ n))} (hg : g ∈ LTA n) :
    LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) g.symm ∈
      TauCeti.permutationAut (monomialCode n I) :=
  lta_le_permutationAut hI hg

/-- A permutation matrix `permGL π` is block lower-triangular with respect to `s` if and only if
`π` preserves every block of `s` (Section III). -/
theorem isBlockLowerTriangular_permGL_iff {n : ℕ} (s : BlockPartition n)
    (π : Equiv.Perm (Fin n)) :
    IsBlockLowerTriangular s (permGL π).val ↔ π ∈ blockVarPermSubgroup s := by
  constructor
  · intro h
    rw [isBlockLowerTriangular_iff_blockTriangular] at h
    have hle : ∀ j : Fin n, (s.blockIndex j).val ≤ (s.blockIndex (π j)).val := by
      intro j
      by_contra hlt
      have hlt' : OrderDual.toDual (s.blockIndex j) < OrderDual.toDual (s.blockIndex (π j)) :=
        toDual_lt_toDual.mpr (Nat.lt_of_not_ge hlt)
      have hz := h hlt'
      simp only [permGL_val_apply, ↓reduceIte] at hz
      exact one_ne_zero hz
    have hsum : ∑ j : Fin n, (s.blockIndex (π j)).val = ∑ j : Fin n, (s.blockIndex j).val :=
      Equiv.sum_comp π (fun i : Fin n ↦ (s.blockIndex i).val)
    intro j
    by_contra hne
    have hj_lt : (s.blockIndex j).val < (s.blockIndex (π j)).val :=
      lt_of_le_of_ne (hle j) (fun heq ↦ hne (Fin.ext heq.symm))
    have hlt_sum := Finset.sum_lt_sum (fun i _ ↦ hle i) ⟨j, Finset.mem_univ j, hj_lt⟩
    omega
  · intro hπ
    rw [isBlockLowerTriangular_iff_blockTriangular]
    intro i j hij
    rw [permGL_val_apply]
    split_ifs with hp
    · subst hp
      exact (ne_of_lt (toDual_lt_toDual.mp hij) (hπ j)).elim
    · rfl

/-- Off-block-diagonal entries of `permGL π` vanish for `π ∈ blockVarPermSubgroup s`
(Section III). -/
theorem permGL_eq_zero_of_blockIndex_ne {n : ℕ} {s : BlockPartition n} {π : Equiv.Perm (Fin n)}
    (hπ : π ∈ blockVarPermSubgroup s) {i j : Fin n} (hij : s.blockIndex i ≠ s.blockIndex j) :
    (permGL π).val i j = 0 := by
  rw [permGL_val_apply]
  split_ifs with hp
  · subst hp
    exact (hij (hπ j)).elim
  · rfl

/-- No permutation matrix `permGL π` over `𝔽₂` is lower-triangular besides the identity
permutation `π = 1` (Section III). -/
theorem permGL_isLowerTriangular_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permGL π).val.IsLowerTriangular ↔ π = 1 := by
  rw [← isBlockLowerTriangular_singletonsPartition_iff, isBlockLowerTriangular_permGL_iff,
    mem_blockVarPermSubgroup_iff]
  constructor
  · intro h
    refine Equiv.Perm.ext fun i ↦ ?_
    simpa [singletonsPartition_blockIndex] using h i
  · rintro rfl i
    rfl

/-- A variable-permutation automorphism `coordPermOfVarPerm π` belongs to `LTA n` if and only if
`π = 1` (Section III). -/
theorem coordPermOfVarPerm_mem_lta_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    coordPermOfVarPerm π ∈ LTA n ↔ π = 1 := by
  constructor
  · intro h
    rcases mem_lta_iff.mp h with ⟨A, b, hA, hab⟩
    have h0 := DFunLike.congr_fun hab (binToFin (0 : Fin n → ZMod 2))
    rw [affineCoordPerm_binToFin, Matrix.mulVec_zero, zero_add] at h0
    have h0' : coordPermOfVarPerm π (binToFin (0 : Fin n → ZMod 2)) =
        binToFin (0 : Fin n → ZMod 2) := by
      rw [coordPermOfVarPerm_binToFin]
      rfl
    rw [h0'] at h0
    have hb : b = 0 := by
      simpa using congrArg finToBin h0
    subst hb
    have hmat : (permGL π).val = A.val := by
      ext i j
      have hj := DFunLike.congr_fun hab (binToFin (Pi.single j (1 : ZMod 2)))
      rw [affineCoordPerm_binToFin, add_zero, coordPermOfVarPerm_eq_affineCoordPerm,
        affineCoordPerm_binToFin, add_zero] at hj
      have hv := congrArg (fun idx ↦ finToBin idx i) hj
      simp only [finToBin_binToFin] at hv
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hv.symm
    rw [← permGL_isLowerTriangular_iff π, hmat]
    exact hA
  · rintro rfl
    change (coordPermOfVarPermHom n) 1 ∈ LTA n
    rw [map_one]
    exact (LTA n).one_mem

end Papers.arxiv_2101_09679
