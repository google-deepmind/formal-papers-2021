module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Aleksandr A. Pypka,
   Igor Ya. Subbotin, "On the automorphism groups of some Leibniz algebras", arXiv:2108.06794,
   https://arxiv.org/abs/2108.06794. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06794.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Automorphism Group of Cyclic Leibniz Algebras of Type (I) (Section 2)

This module formalizes Lemma 2.5, Corollaries 2.6, 2.7, 2.8, and 2.10, and Theorem 2.11 (Theorem A)
of Kurdachenko, Pypka, and Subbotin (`arXiv:2108.06794`) characterizing the endomorphism monoid and
automorphism group of a finite-dimensional cyclic left Leibniz algebra `L` of type (I) over a
field `F`:
1. `isTypeI_end_iff` (Lemma 2.5): an `F`-linear map `f : L →ₗ[F] L` is a Leibniz endomorphism iff
   its matrix in basis `b` has the lower-triangular Toeplitz-power form `typeIMatrix n γ`.
2. `typeIEndMulEquiv` (Corollary 2.6) and `typeIAutMulEquiv` (Corollary 2.7): `End_{[,]}(L)` is
   isomorphic to the matrix submonoid `typeIEndMatrixSubmonoid F n ≤ Matrix (Fin n) (Fin n) F`, and
   `Aut_{[,]}(L)` is isomorphic to the subgroup `AC(n) ≤ GL_n(F)` of such matrices with `γ_1 ≠ 0`.
3. `typeI_end_eq_zeroSquare_union_aut` (Corollary 2.8): `End_{[,]}(L) = S ∪ Aut_{[,]}(L)`, where
   `S` is the zero-multiplication ideal `{f | f ^ 2 = 0}`.
4. `typeISemidirectComplement` (Corollary 2.10) and `theorem_A` (Theorem 2.11 / Theorem A):
   `Aut_{[,]}(L)` splits as an internal semidirect product `U ⋊ D` with normal subgroup
   `U ≅ UC(n) ≅ I(F[X] ⧸ (X ^ n))` and diagonal complement `D ≅ Fˣ`.

## Main declarations

- `Papers.arxiv_2108_06794.typeIMatrix`: matrix representation `M(γ₁, …, γₙ)` of type (I)
  endomorphisms.
- `Papers.arxiv_2108_06794.isTypeI_end_iff`: characterization of endomorphisms in type (I)
  (Lemma 2.5).
- `Papers.arxiv_2108_06794.typeIEndMatrixSubmonoid`,
  `Papers.arxiv_2108_06794.typeIEndMulEquiv`: endomorphism submonoid isomorphism (Corollary 2.6).
- `Papers.arxiv_2108_06794.typeIAutMatrixSubgroup`,
  `Papers.arxiv_2108_06794.typeIAutMulEquiv`: automorphism subgroup `AC(n)` isomorphism
  (Corollary 2.7).
- `Papers.arxiv_2108_06794.typeI_end_eq_zeroSquare_union_aut`: decomposition of `End_{[,]}(L)`
  into `S ∪ Aut_{[,]}(L)` (Corollary 2.8).
- `Papers.arxiv_2108_06794.typeIDiagSubgroup`,
  `Papers.arxiv_2108_06794.typeIDiagEquivUnits`,
  `Papers.arxiv_2108_06794.typeIUnipotentMatrixSubgroup`,
  `Papers.arxiv_2108_06794.typeISemidirectComplement`: semidirect product decomposition
  `Aut_{[,]}(L) = U ⋊ D` (Corollary 2.10).
- `Papers.arxiv_2108_06794.TruncatedPolyRing`,
  `Papers.arxiv_2108_06794.oneUnitSubgroup`,
  `Papers.arxiv_2108_06794.typeIUnitShiftEquivOneUnit`,
  `Papers.arxiv_2108_06794.theorem_A`: full semidirect product isomorphism with
  `I(F[X] ⧸ (X ^ n)) ⋊ Fˣ` (Theorem 2.11 / Theorem A).

## Source correspondence

- `main.tex`, Section 2 (Lemma 2.5, `main.tex:214-227`): `typeIMatrix`,
  `isTypeI_end_iff`.
- `main.tex`, Section 2 (Corollary 2.6, `main.tex:293-307`): `typeIEndMatrixSubmonoid`,
  `typeIEndMulEquiv`.
- `main.tex`, Section 2 (Corollary 2.7, `main.tex:309-324`): `typeIAutMatrixSubgroup`,
  `typeIAutMulEquiv`.
- `main.tex`, Section 2 (Corollary 2.8, `main.tex:326-328`):
  `typeI_end_eq_zeroSquare_union_aut`.
- `main.tex`, Section 2 (Corollary 2.10, `main.tex:387-390`): `typeIDiagSubgroup`,
  `typeIDiagEquivUnits`, `typeIUnipotentMatrixSubgroup`, `typeISemidirectComplement`.
- `main.tex`, Section 2 (Theorem 2.11 / Theorem A, `main.tex:429-431`): `TruncatedPolyRing`,
  `oneUnitSubgroup`, `typeIUnitShiftEquivOneUnit`, `theorem_A`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_06794

open LeftLeibnizAlgebra

universe u v

/-! ### Matrix Form `typeIMatrix` and Endomorphism Characterization (Lemma 2.5–Corollary 2.7) -/

section TypeIMatrices

variable {F : Type u} [Field F]

/-- Lower-triangular matrix with `(i, j)` entry `(γ 0) ^ j * γ (i - j)` for `j ≤ i` and `0` for
`i < j`, representing endomorphisms of a cyclic Leibniz algebra of type (I) (Lemma 2.5,
Corollary 2.6). -/
def typeIMatrix (n : ℕ) (γ : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦
    if hij : (j : ℕ) ≤ (i : ℕ) then
      (if hn0 : 0 < n then γ ⟨0, hn0⟩ ^ (j : ℕ) else 1) *
        γ ⟨(i : ℕ) - (j : ℕ), by omega⟩
    else 0

@[simp] theorem typeIMatrix_apply_of_le {n : ℕ} (γ : Fin n → F) {i j : Fin n}
    (hij : (j : ℕ) ≤ (i : ℕ)) :
    typeIMatrix n γ i j =
      (if hn0 : 0 < n then γ ⟨0, hn0⟩ ^ (j : ℕ) else 1) *
        γ ⟨(i : ℕ) - (j : ℕ), by omega⟩ := by
  unfold typeIMatrix
  rw [Matrix.of_apply]
  split_ifs <;> rfl

@[simp] theorem typeIMatrix_apply_of_lt {n : ℕ} (γ : Fin n → F) {i j : Fin n}
    (hij : (i : ℕ) < (j : ℕ)) :
    typeIMatrix n γ i j = 0 := by
  unfold typeIMatrix
  rw [Matrix.of_apply]
  split_ifs <;> first | rfl | omega

/-- The first column of `typeIMatrix n γ` equals `γ`. -/
theorem typeIMatrix_zero_col {n : ℕ} (hn : 1 ≤ n) (γ : Fin n → F) (i : Fin n) :
    typeIMatrix n γ i ⟨0, hn⟩ = γ i := by
  unfold typeIMatrix
  rw [Matrix.of_apply]
  split_ifs
  · simp
  · omega
  · simp_all

/-- The identity matrix is `typeIMatrix n (Pi.single 0 1)`. -/
theorem typeIMatrix_one {n : ℕ} (hn : 1 ≤ n) :
    typeIMatrix n (Pi.single ⟨0, hn⟩ (1 : F)) = 1 := by
  have hn0 : 0 < n := by omega
  ext i j
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · rw [typeIMatrix_apply_of_le _ hij]
    simp only [hn0, ↓reduceDIte, Pi.single_eq_same, one_pow, one_mul, Matrix.one_apply]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne : (⟨(i : ℕ) - (j : ℕ), by omega⟩ : Fin n) ≠ ⟨0, hn⟩ := by
        intro h0
        have hv := congrArg Fin.val h0
        dsimp at hv
        exact heq (Fin.ext (by omega))
      simp [heq, Pi.single_eq_of_ne hne]
  · have hlt : (i : ℕ) < (j : ℕ) := by omega
    have hne : i ≠ j := Fin.ne_of_val_ne (by omega)
    rw [typeIMatrix_apply_of_lt _ hlt, Matrix.one_apply_ne hne]

/-- Product of two type-(I) matrices `typeIMatrix n γ * typeIMatrix n lam` is again a type-(I)
matrix determined by its first column `δ k = ∑ r, typeIMatrix n γ k r * lam r`. -/
theorem typeIMatrix_mul {n : ℕ} (hn : 1 ≤ n) (γ lam : Fin n → F) :
    typeIMatrix n γ * typeIMatrix n lam =
      typeIMatrix n (fun k ↦ ∑ r : Fin n, typeIMatrix n γ k r * lam r) := by
  have hn0 : 0 < n := by omega
  set δ : Fin n → F := fun k ↦ ∑ r : Fin n, typeIMatrix n γ k r * lam r
  have hδ0 : δ ⟨0, hn⟩ = γ ⟨0, hn⟩ * lam ⟨0, hn⟩ := by
    dsimp [δ]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · rw [typeIMatrix_zero_col hn]
    · intro r _ hr
      have hrpos : (0 : ℕ) < (r : ℕ) := by
        have hv : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
        omega
      rw [typeIMatrix_apply_of_lt _ hrpos, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  ext i j
  rw [Matrix.mul_apply]
  by_cases hij : (j : ℕ) ≤ (i : ℕ)
  · rw [typeIMatrix_apply_of_le _ hij]
    simp only [hn0, ↓reduceDIte, hδ0]
    let f : Fin n → F := fun m ↦ typeIMatrix n γ i m * typeIMatrix n lam m j
    let g : Fin n → F := fun r ↦
      (γ ⟨0, hn⟩ * lam ⟨0, hn⟩) ^ (j : ℕ) *
        (typeIMatrix n γ ⟨(i : ℕ) - (j : ℕ), by omega⟩ r * lam r)
    change ∑ m : Fin n, f m =
      (γ ⟨0, hn⟩ * lam ⟨0, hn⟩) ^ (j : ℕ) *
        ∑ r : Fin n, typeIMatrix n γ ⟨(i : ℕ) - (j : ℕ), by omega⟩ r * lam r
    rw [Finset.mul_sum]
    change ∑ m : Fin n, f m = ∑ r : Fin n, g r
    refine Finset.sum_bij_ne_zero
      (fun m _ _ ↦ ⟨(m : ℕ) - (j : ℕ), by omega⟩) ?_ ?_ ?_ ?_
    · intro m _ hm
      exact Finset.mem_univ _
    · intro m₁ _ hm₁ m₂ _ hm₂ heq
      have hjm₁ : (j : ℕ) ≤ (m₁ : ℕ) := by
        by_contra hlt
        have : typeIMatrix n lam m₁ j = 0 := typeIMatrix_apply_of_lt _ (by omega)
        exact hm₁ (by simp [f, this])
      have hjm₂ : (j : ℕ) ≤ (m₂ : ℕ) := by
        by_contra hlt
        have : typeIMatrix n lam m₂ j = 0 := typeIMatrix_apply_of_lt _ (by omega)
        exact hm₂ (by simp [f, this])
      have hv := congrArg Fin.val heq
      dsimp at hv
      exact Fin.ext (by omega)
    · intro r _ hr
      have hrle : (r : ℕ) ≤ (i : ℕ) - (j : ℕ) := by
        by_contra hlt
        have : typeIMatrix n γ ⟨(i : ℕ) - (j : ℕ), by omega⟩ r = 0 :=
          typeIMatrix_apply_of_lt _ (by dsimp; omega)
        exact hr (by simp [g, this])
      refine ⟨⟨(j : ℕ) + (r : ℕ), by omega⟩, Finset.mem_univ _, ?_, Fin.ext (by dsimp; omega)⟩
      intro hf0
      apply hr
      have hjm : (j : ℕ) ≤ (j : ℕ) + (r : ℕ) := Nat.le_add_right _ _
      have hmi : (j : ℕ) + (r : ℕ) ≤ (i : ℕ) := by omega
      have hsub1 : (⟨(i : ℕ) - ((j : ℕ) + (r : ℕ)), by omega⟩ : Fin n) =
          ⟨((i : ℕ) - (j : ℕ)) - (r : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
      have hsub2 : (⟨((j : ℕ) + (r : ℕ)) - (j : ℕ), by omega⟩ : Fin n) = r :=
        Fin.ext (by dsimp; omega)
      have hid : f ⟨(j : ℕ) + (r : ℕ), by omega⟩ = g r := by
        dsimp [f, g]
        rw [typeIMatrix_apply_of_le _ hmi, typeIMatrix_apply_of_le _ hjm,
          typeIMatrix_apply_of_le _ hrle]
        simp only [hn0, ↓reduceDIte, hsub1, hsub2]
        rw [pow_add, mul_pow]
        ring
      rw [← hid]
      exact hf0
    · intro m _ hm
      have hjm : (j : ℕ) ≤ (m : ℕ) := by
        by_contra hlt
        have : typeIMatrix n lam m j = 0 := typeIMatrix_apply_of_lt _ (by omega)
        exact hm (by simp [f, this])
      have hmi : (m : ℕ) ≤ (i : ℕ) := by
        by_contra hlt
        have : typeIMatrix n γ i m = 0 := typeIMatrix_apply_of_lt _ (by omega)
        exact hm (by simp [f, this])
      have hsub1 : (⟨(i : ℕ) - (m : ℕ), by omega⟩ : Fin n) =
          ⟨((i : ℕ) - (j : ℕ)) - ((m : ℕ) - (j : ℕ)), by omega⟩ := Fin.ext (by dsimp; omega)
      dsimp [f, g]
      rw [typeIMatrix_apply_of_le _ hmi, typeIMatrix_apply_of_le _ hjm,
        typeIMatrix_apply_of_le _ (show (m : ℕ) - (j : ℕ) ≤ (i : ℕ) - (j : ℕ) by omega)]
      simp only [hn0, ↓reduceDIte, hsub1]
      have hm_eq : (m : ℕ) = (j : ℕ) + ((m : ℕ) - (j : ℕ)) := by omega
      have hpow : γ ⟨0, hn0⟩ ^ (m : ℕ) =
          γ ⟨0, hn0⟩ ^ (j : ℕ) * γ ⟨0, hn0⟩ ^ ((m : ℕ) - (j : ℕ)) := by
        rw [← pow_add, ← hm_eq]
      rw [hpow, mul_pow]
      ring
  · have hlt : (i : ℕ) < (j : ℕ) := by omega
    rw [typeIMatrix_apply_of_lt _ hlt]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hjm : (j : ℕ) ≤ (m : ℕ)
    · have him : (i : ℕ) < (m : ℕ) := by omega
      rw [typeIMatrix_apply_of_lt γ him, zero_mul]
    · rw [typeIMatrix_apply_of_lt lam (by omega), mul_zero]

/-- A matrix `M` equals `typeIMatrix n γ` for some `γ` iff it equals `typeIMatrix n` applied to its
first column. -/
theorem typeIMatrix_eq_iff {n : ℕ} (hn : 1 ≤ n) (M : Matrix (Fin n) (Fin n) F) :
    (∃ γ : Fin n → F, M = typeIMatrix n γ) ↔ M = typeIMatrix n (fun i ↦ M i ⟨0, hn⟩) := by
  refine ⟨?_, fun hM ↦ ⟨fun i ↦ M i ⟨0, hn⟩, hM⟩⟩
  rintro ⟨γ, rfl⟩
  congr 1
  ext i
  exact (typeIMatrix_zero_col hn γ i).symm

private noncomputable def invColAux {n : ℕ} (hn : 1 ≤ n)
    (γ : Fin n → F) (k : ℕ) : F :=
  match k with
  | 0 => (γ ⟨0, hn⟩)⁻¹
  | m + 1 =>
    if hk : m + 1 < n then
      -(((γ ⟨0, hn⟩) ^ (m + 2))⁻¹ * ∑ r ∈ (Finset.range (m + 1)).attach,
        have hr : r.1 < n := by have := Finset.mem_range.mp r.2; omega
        typeIMatrix n γ ⟨m + 1, hk⟩ ⟨r.1, hr⟩ * invColAux hn γ r.1)
    else 0
termination_by k
decreasing_by
  have := Finset.mem_range.mp r.2
  omega

private lemma typeIMatrix_mul_invColAux {n : ℕ} (hn : 1 ≤ n) (γ : Fin n → F)
    (hγ0 : γ ⟨0, hn⟩ ≠ 0) :
    typeIMatrix n γ * typeIMatrix n (fun k ↦ invColAux hn γ k.1) = 1 := by
  let lam : Fin n → F := fun k ↦ invColAux hn γ k.1
  have hcol_eq : ∀ k : Fin n,
      (∑ r : Fin n, typeIMatrix n γ k r * lam r) =
        if k = ⟨0, hn⟩ then (1 : F) else 0 := by
    intro k
    by_cases hk0 : (k : ℕ) = 0
    · have hk_eq : k = ⟨0, hn⟩ := Fin.ext hk0
      subst hk_eq
      rw [Finset.sum_eq_single (⟨0, hn⟩ : Fin n)]
      · rw [typeIMatrix_zero_col hn]
        simp only [↓reduceIte, lam, invColAux]
        exact mul_inv_cancel₀ hγ0
      · intro r _ hr
        have hrpos : (0 : ℕ) < (r : ℕ) := by
          have hv : (r : ℕ) ≠ 0 := fun h0 ↦ hr (Fin.ext h0)
          omega
        rw [typeIMatrix_apply_of_lt γ hrpos, zero_mul]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero hk0
      have hne : k ≠ ⟨0, hn⟩ := Fin.ne_of_val_ne hk0
      simp only [hne, ↓reduceIte]
      have hsplit : (∑ r : Fin n, typeIMatrix n γ k r * lam r) =
          (∑ r ∈ (Finset.range (m + 1)).attach,
            have hr : r.1 < n := by have := Finset.mem_range.mp r.2; have := k.2; omega
            typeIMatrix n γ k ⟨r.1, hr⟩ * lam ⟨r.1, hr⟩) +
            typeIMatrix n γ k k * lam k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), add_comm]
        congr 1
        symm
        refine Finset.sum_bij_ne_zero
          (fun r _ _ ↦ (⟨r.1, by have := Finset.mem_range.mp r.2; have := k.2; omega⟩ : Fin n))
          ?_ ?_ ?_ ?_
        · intro r _ _
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro heq
          have := Finset.mem_range.mp r.2
          have := congrArg Fin.val heq
          dsimp at this
          omega
        · intro r₁ _ _ r₂ _ _ hv
          exact Subtype.ext (congrArg Fin.val hv)
        · intro r hr_mem hr
          rw [Finset.mem_erase] at hr_mem
          have hrle : (r : ℕ) ≤ (k : ℕ) := by
            by_contra hlt
            have : typeIMatrix n γ k r = 0 := typeIMatrix_apply_of_lt γ (by omega)
            exact hr (by simp [this])
          have hrne : (r : ℕ) ≠ (k : ℕ) := fun hv ↦ hr_mem.1 (Fin.ext hv)
          have hrm : (r : ℕ) ∈ Finset.range (m + 1) :=
            Finset.mem_range.mpr (by omega)
          refine ⟨⟨(r : ℕ), hrm⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          exact hr
        · intro r _ _; rfl
      have hn0 : 0 < n := by omega
      rw [hsplit, typeIMatrix_apply_of_le γ le_rfl]
      simp only [hn0, ↓reduceDIte]
      have hsub : (⟨(k : ℕ) - (k : ℕ), by omega⟩ : Fin n) = ⟨0, hn⟩ :=
        Fin.ext (by dsimp; omega)
      have hpow : γ ⟨0, hn⟩ ^ (k : ℕ) * γ ⟨0, hn⟩ = γ ⟨0, hn⟩ ^ ((m + 1) + 1) := by
        rw [hm_eq, ← pow_succ]
      rw [hsub, hpow]
      have hlamk : lam k = -(((γ ⟨0, hn⟩) ^ ((m + 1) + 1))⁻¹ *
          ∑ r ∈ (Finset.range (m + 1)).attach,
            have hr : r.1 < n := by have := Finset.mem_range.mp r.2; have := k.2; omega
            typeIMatrix n γ k ⟨r.1, hr⟩ * lam ⟨r.1, hr⟩) := by
        have hk_lt : m + 1 < n := by have := k.2; omega
        have hk_eq : k = ⟨m + 1, hk_lt⟩ := Fin.ext hm_eq
        calc lam k = invColAux hn γ (m + 1) := by dsimp [lam]; rw [hm_eq]
          _ = -(((γ ⟨0, hn⟩) ^ ((m + 1) + 1))⁻¹ *
                ∑ r ∈ (Finset.range (m + 1)).attach,
                  have hr : r.1 < n := by have := Finset.mem_range.mp r.2; omega
                  typeIMatrix n γ ⟨m + 1, hk_lt⟩ ⟨r.1, hr⟩ * invColAux hn γ r.1) := by
              simp only [invColAux, hk_lt, ↓reduceDIte]
          _ = _ := by
              congr 2
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              exact congrArg (· * invColAux hn γ r.1)
                (congrFun (congrArg (typeIMatrix n γ) hk_eq.symm) _)
      rw [hlamk, mul_neg, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hγ0), one_mul]
      exact add_neg_cancel _
  have hfun_eq : (fun k : Fin n ↦ ∑ r : Fin n, typeIMatrix n γ k r * lam r) =
      Pi.single (⟨0, hn⟩ : Fin n) (1 : F) := by
    ext k
    rw [hcol_eq k, Pi.single_apply]
  rw [typeIMatrix_mul hn, hfun_eq, typeIMatrix_one hn]

/-- `typeIMatrix n γ` is invertible in `Matrix (Fin n) (Fin n) F` iff `γ ⟨0, hn⟩ ≠ 0`. -/
theorem isUnit_typeIMatrix_iff {n : ℕ} (hn : 1 ≤ n) (γ : Fin n → F) :
    IsUnit (typeIMatrix n γ) ↔ γ ⟨0, hn⟩ ≠ 0 := by
  refine ⟨fun hunit hγ0 ↦ ?_, fun hγ0 ↦ ?_⟩
  · obtain ⟨u, hu⟩ := hunit
    have hmul : typeIMatrix n γ * (u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 = 1 := by
      rw [← hu, Units.mul_inv]
    have h00 := congrFun (congrFun hmul ⟨0, hn⟩) ⟨0, hn⟩
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h00
    have hsum0 : (∑ j : Fin n, typeIMatrix n γ ⟨0, hn⟩ j *
        (u⁻¹ : (Matrix (Fin n) (Fin n) F)ˣ).1 j ⟨0, hn⟩) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj0 : (j : ℕ) = 0
      · have hj_eq : j = ⟨0, hn⟩ := Fin.ext hj0
        rw [hj_eq, typeIMatrix_zero_col hn, hγ0, zero_mul]
      · rw [typeIMatrix_apply_of_lt γ (by dsimp; omega), zero_mul]
    rw [hsum0] at h00
    exact zero_ne_one h00
  · let A := typeIMatrix n γ
    let B := typeIMatrix n (fun k ↦ invColAux hn γ k.1)
    have hAB : A * B = 1 := typeIMatrix_mul_invColAux hn γ hγ0
    have hBA : B * A = 1 := mul_eq_one_comm.mp hAB
    exact ⟨⟨A, B, hAB, hBA⟩, rfl⟩

end TypeIMatrices

/-! ### Characterization of Endomorphisms and Automorphisms in Type (I) (Lemma 2.5–Corollary 2.8) -/

section TypeIEndAut

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

private lemma typeI_basis_action_of_end (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h)
    (f : LeibnizHom F L L) :
    ∀ (k : ℕ) (hk : k < n),
      f (b ⟨k, hk⟩) =
        ∑ i : Fin n, typeIMatrix n (fun r ↦ b.repr (f (b ⟨0, h.hn⟩)) r) i ⟨k, hk⟩ • b i
  | 0, hk => by
    have hb0 : b ⟨0, hk⟩ = b ⟨0, h.hn⟩ := rfl
    conv_lhs => rw [hb0, ← b.sum_repr (f (b ⟨0, h.hn⟩))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [typeIMatrix_zero_col h.hn]
  | k + 1, hk => by
    have hk_lt : k < n := Nat.lt_of_succ_lt hk
    have ih := typeI_basis_action_of_end h hI f k hk_lt
    have hn0 : 0 < n := by omega
    set γ : Fin n → F := fun r ↦ b.repr (f (b ⟨0, h.hn⟩)) r
    obtain ⟨u, hu, hfa0⟩ := IsCyclicLeibnizBasis.eq_smul_fst_add_derived h (f (b ⟨0, h.hn⟩))
    have hγ0 : b.repr (f (b ⟨0, h.hn⟩)) ⟨0, h.hn⟩ = γ ⟨0, h.hn⟩ := rfl
    rw [← h.step k hk, f.map_lie, ih, hfa0, hγ0, LeftLeibnizRing.add_lie,
      IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hu _, add_zero,
      LeftLeibnizAlgebra.smul_lie, lie_finset_sum, Finset.smul_sum]
    have hterm : ∀ i : Fin n,
        γ ⟨0, h.hn⟩ • ⁅b ⟨0, h.hn⟩, typeIMatrix n γ i ⟨k, hk_lt⟩ • b i⁆ =
          if hi_last : (i : ℕ) + 1 < n then
            typeIMatrix n γ ⟨(i : ℕ) + 1, hi_last⟩ ⟨k + 1, hk⟩ • b ⟨(i : ℕ) + 1, hi_last⟩
          else 0 := by
      intro i
      rw [LeftLeibnizAlgebra.lie_smul]
      split_ifs with hi_last
      · have hstep := h.step (i : ℕ) hi_last
        have hi_fin : (⟨(i : ℕ), Nat.lt_of_succ_lt hi_last⟩ : Fin n) = i := Fin.ext rfl
        rw [hi_fin] at hstep
        rw [hstep]
        by_cases hki : k ≤ (i : ℕ)
        · have hk1i1 : k + 1 ≤ (i : ℕ) + 1 := by omega
          rw [typeIMatrix_apply_of_le γ (by dsimp; exact hki),
            typeIMatrix_apply_of_le γ (by dsimp; exact hk1i1)]
          simp only [hn0, ↓reduceDIte]
          have hsub : (⟨((i : ℕ) + 1) - (k + 1), by omega⟩ : Fin n) =
              ⟨(i : ℕ) - k, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hsub, pow_succ', mul_assoc, mul_smul, mul_smul]
          rw [mul_smul]
        · have hik : (i : ℕ) < k := by omega
          have hi1k1 : (i : ℕ) + 1 < k + 1 := by omega
          rw [typeIMatrix_apply_of_lt γ (by dsimp; exact hik),
            typeIMatrix_apply_of_lt γ (by dsimp; exact hi1k1), zero_smul, smul_zero]
      · have hi_eq : i = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi_eq, h.last]
        have hzero : (∑ j : Fin n, α j • b j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hI j, zero_smul]
        rw [hzero, smul_zero, smul_zero]
    simp_rw [hterm]
    have hsplit : (∑ i : Fin n, typeIMatrix n γ i ⟨k + 1, hk⟩ • b i) =
        typeIMatrix n γ ⟨0, h.hn⟩ ⟨k + 1, hk⟩ • b ⟨0, h.hn⟩ +
          ∑ m : Fin (n - 1),
            typeIMatrix n γ ⟨(m : ℕ) + 1, by omega⟩ ⟨k + 1, hk⟩ • b ⟨(m : ℕ) + 1, by omega⟩ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h.hn⟩ : Fin n))]
      congr 1
      symm
      refine Finset.sum_bij_ne_zero
        (fun (m : Fin (n - 1)) _ _ ↦ (⟨(m : ℕ) + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
      · intro m _ _
        rw [Finset.mem_erase]
        refine ⟨?_, Finset.mem_univ _⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp at this
        omega
      · intro m₁ _ _ m₂ _ _ heq
        exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
      · intro i hi_mem hi
        rw [Finset.mem_erase] at hi_mem
        have hipos : 0 < (i : ℕ) := by
          have hne : (i : ℕ) ≠ 0 := fun h0 ↦ hi_mem.1 (Fin.ext h0)
          omega
        refine ⟨⟨(i : ℕ) - 1, by have := i.2; omega⟩, Finset.mem_univ _, ?_,
          Fin.ext (by dsimp; omega)⟩
        have hidx : (⟨((i : ℕ) - 1) + 1, by have := i.2; omega⟩ : Fin n) = i :=
          Fin.ext (by dsimp; omega)
        rw [hidx]
        exact hi
      · intro m _ _; rfl
    have h0term : typeIMatrix n γ ⟨0, h.hn⟩ ⟨k + 1, hk⟩ = 0 :=
      typeIMatrix_apply_of_lt γ (by dsimp; omega)
    rw [hsplit, h0term, zero_smul, zero_add]
    symm
    refine Finset.sum_bij_ne_zero
      (fun (m : Fin (n - 1)) _ _ ↦ (⟨(m : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
    · intro m _ _; exact Finset.mem_univ _
    · intro m₁ _ _ m₂ _ _ heq
      exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
    · intro i _ hi
      have hilast : (i : ℕ) + 1 < n := by
        by_contra hnot
        simp only [hnot, ↓reduceDIte] at hi
        exact hi rfl
      refine ⟨⟨(i : ℕ), by omega⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
      simp only [hilast, ↓reduceDIte] at hi
      exact hi
    · intro m _ _
      have hm1 : (m : ℕ) + 1 < n := by omega
      simp only [hm1, ↓reduceDIte]

/-- An `F`-linear map `f : L →ₗ[F] L` is a Leibniz endomorphism of a cyclic Leibniz algebra of
type (I) iff its matrix in basis `b` is `typeIMatrix n (fun i ↦ b.repr (f (b 0)) i)`
(Lemma 2.5). -/
theorem isTypeI_end_iff (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) (f : L →ₗ[F] L) :
    (∀ x y : L, f ⁅x, y⁆ = ⁅f x, f y⁆) ↔
      LinearMap.toMatrix b b f = typeIMatrix n (fun i ↦ b.repr (f (b ⟨0, h.hn⟩)) i) := by
  set γ : Fin n → F := fun i ↦ b.repr (f (b ⟨0, h.hn⟩)) i
  refine ⟨fun hmap ↦ ?_, fun hmat x y ↦ ?_⟩
  · let φ : LeibnizHom F L L := { toLinearMap := f, map_lie' := hmap }
    ext i j
    have hφ : f (b j) = φ (b ⟨j.1, j.2⟩) := rfl
    rw [LinearMap.toMatrix_apply, hφ, typeI_basis_action_of_end h hI φ j.1 j.2,
      b.repr_sum_self]
    rfl
  · have hcol : ∀ j : Fin n, f (b j) = ∑ i : Fin n, typeIMatrix n γ i j • b i := by
      intro j
      calc f (b j) = ∑ i : Fin n, LinearMap.toMatrix b b f i j • b i := by
            simp_rw [LinearMap.toMatrix_apply]
            exact (b.sum_repr (f (b j))).symm
        _ = ∑ i : Fin n, typeIMatrix n γ i j • b i := by simp [hmat]
    have hn0 : 0 < n := by have := h.hn; omega
    have h_tail : ∀ i : Fin n, 0 < (i : ℕ) → f (b i) ∈ derivedIdeal F L := by
      intro i hi
      rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, hcol i]
      have hsum0 : (b.repr (∑ r : Fin n, typeIMatrix n γ r i • b r)) ⟨0, h.hn⟩ =
          typeIMatrix n γ ⟨0, h.hn⟩ i := by
        change (Finsupp.applyAddHom ⟨0, h.hn⟩)
          (b.repr (∑ r : Fin n, typeIMatrix n γ r i • b r)) = _
        rw [map_sum, map_sum, Finset.sum_eq_single ⟨0, h.hn⟩]
        · simp [Module.Basis.repr_self]
        · intro r _ hr
          change (b.repr (typeIMatrix n γ r i • b r)) ⟨0, h.hn⟩ = 0
          rw [map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
            Finsupp.single_eq_of_ne hr.symm, smul_zero]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum0, typeIMatrix_apply_of_lt γ (by dsimp; exact hi)]
    have h_gen : ∀ i : Fin n, f ⁅b ⟨0, h.hn⟩, b i⁆ = ⁅f (b ⟨0, h.hn⟩), f (b i)⁆ := by
      intro i
      have hf0 : f (b ⟨0, h.hn⟩) = γ ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ +
          (f (b ⟨0, h.hn⟩) - γ ⟨0, h.hn⟩ • b ⟨0, h.hn⟩) := (add_sub_cancel _ _).symm
      have hu0 : f (b ⟨0, h.hn⟩) - γ ⟨0, h.hn⟩ • b ⟨0, h.hn⟩ ∈ derivedIdeal F L := by
        rw [IsCyclicLeibnizBasis.mem_derivedIdeal_iff h, map_sub, map_smul, Finsupp.sub_apply,
          Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul,
          mul_one, sub_self]
      rw [hf0, LeftLeibnizRing.add_lie, IsCyclicLeibnizBasis.derivedIdeal_lie_eq_zero h hu0 _,
        add_zero, LeftLeibnizAlgebra.smul_lie, hcol i, lie_finset_sum, Finset.smul_sum]
      by_cases hi_last : (i : ℕ) + 1 < n
      · have hi_eq : i = ⟨(i : ℕ), Nat.lt_of_succ_lt hi_last⟩ := Fin.ext rfl
        rw [hi_eq, h.step (i : ℕ) hi_last, hcol ⟨(i : ℕ) + 1, hi_last⟩]
        have hterm : ∀ r : Fin n,
            γ ⟨0, h.hn⟩ •
                ⁅b ⟨0, h.hn⟩, typeIMatrix n γ r ⟨(i : ℕ), Nat.lt_of_succ_lt hi_last⟩ • b r⁆ =
              if hr_last : (r : ℕ) + 1 < n then
                typeIMatrix n γ ⟨(r : ℕ) + 1, hr_last⟩ ⟨(i : ℕ) + 1, hi_last⟩ •
                  b ⟨(r : ℕ) + 1, hr_last⟩
              else 0 := by
          intro r
          rw [LeftLeibnizAlgebra.lie_smul]
          split_ifs with hr_last
          · have hstep := h.step (r : ℕ) hr_last
            have hr_fin : (⟨(r : ℕ), Nat.lt_of_succ_lt hr_last⟩ : Fin n) = r := Fin.ext rfl
            rw [hr_fin] at hstep
            rw [hstep]
            by_cases hir : (i : ℕ) ≤ (r : ℕ)
            · rw [typeIMatrix_apply_of_le γ (by dsimp; exact hir),
                typeIMatrix_apply_of_le γ (by dsimp; omega)]
              simp only [hn0, ↓reduceDIte]
              have hsub : (⟨((r : ℕ) + 1) - ((i : ℕ) + 1), by omega⟩ : Fin n) =
                  ⟨(r : ℕ) - (i : ℕ), by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hsub, pow_succ', mul_assoc, mul_smul, mul_smul]
              rw [mul_smul]
            · rw [typeIMatrix_apply_of_lt γ (by dsimp; omega),
                typeIMatrix_apply_of_lt γ (by dsimp; omega), zero_smul, smul_zero]
          · have hr_eq : r = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
              Fin.ext (by dsimp; have := r.2; omega)
            rw [hr_eq, h.last]
            have hzero : (∑ j : Fin n, α j • b j) = 0 :=
              Finset.sum_eq_zero fun j _ ↦ by rw [hI j, zero_smul]
            rw [hzero, smul_zero, smul_zero]
        simp_rw [hterm]
        have hsplit : (∑ r : Fin n, typeIMatrix n γ r ⟨(i : ℕ) + 1, hi_last⟩ • b r) =
            typeIMatrix n γ ⟨0, h.hn⟩ ⟨(i : ℕ) + 1, hi_last⟩ • b ⟨0, h.hn⟩ +
              ∑ m : Fin (n - 1),
                typeIMatrix n γ ⟨(m : ℕ) + 1, by omega⟩ ⟨(i : ℕ) + 1, hi_last⟩ •
                  b ⟨(m : ℕ) + 1, by omega⟩ := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, h.hn⟩ : Fin n))]
          congr 1
          symm
          refine Finset.sum_bij_ne_zero
            (fun (m : Fin (n - 1)) _ _ ↦ (⟨(m : ℕ) + 1, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
          · intro m _ _
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro heq
            have := congrArg Fin.val heq
            dsimp at this
            omega
          · intro m₁ _ _ m₂ _ _ heq
            exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
          · intro r hr_mem hr
            rw [Finset.mem_erase] at hr_mem
            have hrpos : 0 < (r : ℕ) := by
              have hne : (r : ℕ) ≠ 0 := fun h0 ↦ hr_mem.1 (Fin.ext h0)
              omega
            refine ⟨⟨(r : ℕ) - 1, by have := r.2; omega⟩, Finset.mem_univ _, ?_,
              Fin.ext (by dsimp; omega)⟩
            have hidx : (⟨((r : ℕ) - 1) + 1, by have := r.2; omega⟩ : Fin n) = r :=
              Fin.ext (by dsimp; omega)
            rw [hidx]
            exact hr
          · intro m _ _; rfl
        rw [hsplit, typeIMatrix_apply_of_lt γ (by dsimp; omega), zero_smul, zero_add]
        refine Finset.sum_bij_ne_zero
          (fun (m : Fin (n - 1)) _ _ ↦ (⟨(m : ℕ), by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
        · intro m _ _; exact Finset.mem_univ _
        · intro m₁ _ _ m₂ _ _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; dsimp at this; omega)
        · intro r _ hr
          have hrlast : (r : ℕ) + 1 < n := by
            by_contra hnot
            simp only [hnot, ↓reduceDIte] at hr
            exact hr rfl
          refine ⟨⟨(r : ℕ), by omega⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
          simp only [hrlast, ↓reduceDIte] at hr
          exact hr
        · intro m _ _
          have hm1 : (m : ℕ) + 1 < n := by omega
          simp only [hm1, ↓reduceDIte]
      · have hi_eq : i = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp; have := i.2; omega)
        rw [hi_eq, h.last]
        have hzero : (∑ j : Fin n, α j • b j) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hI j, zero_smul]
        rw [hzero, map_zero]
        symm
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [LeftLeibnizAlgebra.lie_smul, smul_smul]
        by_cases hr : (r : ℕ) < n - 1
        · rw [typeIMatrix_apply_of_lt γ (by dsimp; exact hr), mul_zero, zero_smul]
        · have hr_eq : r = ⟨n - 1, Nat.sub_lt h.hn Nat.one_pos⟩ :=
            Fin.ext (by dsimp; have := r.2; omega)
          rw [hr_eq, h.last, hzero, smul_zero]
    exact (IsCyclicLeibnizBasis.mkLeibnizHomOfBasis h f h_tail h_gen).map_lie x y

end TypeIEndAut

section TypeIMatrixSubgroups

/-- The submonoid of `Matrix (Fin n) (Fin n) F` consisting of all matrices `typeIMatrix n γ`
(Corollary 2.6). -/
@[expose] def typeIEndMatrixSubmonoid (F : Type u) [Field F] (n : ℕ) :
    Submonoid (Matrix (Fin n) (Fin n) F) where
  carrier := {M : Matrix (Fin n) (Fin n) F | ∃ γ : Fin n → F, M = typeIMatrix n γ}
  one_mem' := by
    by_cases hn : 1 ≤ n
    · exact ⟨Pi.single ⟨0, hn⟩ 1, (typeIMatrix_one hn).symm⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩
  mul_mem' := by
    rintro _ _ ⟨γ, rfl⟩ ⟨lam, rfl⟩
    by_cases hn : 1 ≤ n
    · exact ⟨fun k ↦ ∑ r : Fin n, typeIMatrix n γ k r * lam r, typeIMatrix_mul hn γ lam⟩
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩

/-- Multiplicative monoid isomorphism `End_{[,]}(L) ≃* typeIEndMatrixSubmonoid F n` for a cyclic
Leibniz algebra of type (I) (Corollary 2.6). -/
@[expose] noncomputable def typeIEndMulEquiv {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L]
    [LeftLeibnizAlgebra F L] {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}
    (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    LeibnizHom F L L ≃* typeIEndMatrixSubmonoid F n where
  toFun f := ⟨LinearMap.toMatrix b b f.toLinearMap,
    ⟨fun i ↦ b.repr (f (b ⟨0, h.hn⟩)) i, (isTypeI_end_iff h hI f.toLinearMap).mp f.map_lie⟩⟩
  invFun M :=
    { toLinearMap := Matrix.toLin b b M.1
      map_lie' := by
        obtain ⟨γ, hM⟩ := M.2
        change (∀ x y : L, Matrix.toLin b b M.1 ⁅x, y⁆ =
          ⁅Matrix.toLin b b M.1 x, Matrix.toLin b b M.1 y⁆)
        rw [isTypeI_end_iff h hI, LinearMap.toMatrix_toLin, hM]
        congr 1
        ext i
        rw [Matrix.toLin_self, b.repr_sum_self, typeIMatrix_zero_col h.hn] }
  left_inv f := by
    ext x
    simp [Matrix.toLin_toMatrix]
  right_inv M := by
    ext i j
    simp [LinearMap.toMatrix_toLin]
  map_mul' f g := Subtype.ext (LinearMap.toMatrix_mul b f.toLinearMap g.toLinearMap)

/-- The subgroup `AC(n)` of `Matrix.GeneralLinearGroup (Fin n) F` consisting of invertible
matrices of the form `typeIMatrix n γ` (i.e. with `γ 0 ≠ 0`) (Corollary 2.7). -/
@[expose] def typeIAutMatrixSubgroup (F : Type u) [Field F] (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) F) where
  carrier := {g : Matrix.GeneralLinearGroup (Fin n) F |
    (g : Matrix (Fin n) (Fin n) F) ∈ typeIEndMatrixSubmonoid F n}
  one_mem' := by
    change (1 : Matrix.GeneralLinearGroup (Fin n) F).1 ∈ typeIEndMatrixSubmonoid F n
    rw [Units.val_one]
    exact (typeIEndMatrixSubmonoid F n).one_mem
  mul_mem' {g₁ g₂} hg₁ hg₂ := by
    change (g₁ * g₂ : Matrix.GeneralLinearGroup (Fin n) F).1 ∈ typeIEndMatrixSubmonoid F n
    rw [Units.val_mul]
    exact (typeIEndMatrixSubmonoid F n).mul_mem hg₁ hg₂
  inv_mem' {g} hg := by
    change (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 ∈ typeIEndMatrixSubmonoid F n
    by_cases hn : 1 ≤ n
    · obtain ⟨γ, hγ⟩ := hg
      have hunit : IsUnit (typeIMatrix n γ) := hγ ▸ g.isUnit
      have hγ0 : γ ⟨0, hn⟩ ≠ 0 := (isUnit_typeIMatrix_iff hn γ).mp hunit
      refine ⟨fun k ↦ invColAux hn γ k.1, ?_⟩
      calc (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1
          = (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 * 1 := (mul_one _).symm
        _ = (g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 *
              (typeIMatrix n γ * typeIMatrix n (fun k ↦ invColAux hn γ k.1)) := by
            rw [typeIMatrix_mul_invColAux hn γ hγ0]
        _ = ((g⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1 *
              (g : Matrix (Fin n) (Fin n) F)) *
              typeIMatrix n (fun k ↦ invColAux hn γ k.1) := by rw [← mul_assoc, hγ]
        _ = typeIMatrix n (fun k ↦ invColAux hn γ k.1) := by rw [Units.inv_mul, one_mul]
    · have hn0 : n = 0 := by omega
      subst hn0
      exact ⟨fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩

end TypeIMatrixSubgroups

section TypeIEndAut2

variable {F : Type u} {L : Type v} [Field F] [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
variable {n : ℕ} {b : Module.Basis (Fin n) F L} {α : Fin n → F}

/-- Group isomorphism `Aut_{[,]}(L) ≃* AC(n)` for a cyclic Leibniz algebra of type (I)
(Corollary 2.7). -/
@[expose] noncomputable def typeIAutMulEquiv (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    LeibnizEquiv F L L ≃* typeIAutMatrixSubgroup F n where
  toFun e :=
    let M := LinearMap.toMatrix b b e.toLinearMap
    let Minv := LinearMap.toMatrix b b e.symm.toLinearMap
    have hmul1 : M * Minv = 1 := by
      rw [← LinearMap.toMatrix_mul]
      have hcomp : e.toLinearMap * e.symm.toLinearMap = 1 :=
        LinearMap.ext fun x ↦ e.apply_symm_apply x
      rw [hcomp, LinearMap.toMatrix_one]
    have hmul2 : Minv * M = 1 := by
      rw [← LinearMap.toMatrix_mul]
      have hcomp : e.symm.toLinearMap * e.toLinearMap = 1 :=
        LinearMap.ext fun x ↦ e.symm_apply_apply x
      rw [hcomp, LinearMap.toMatrix_one]
    ⟨⟨M, Minv, hmul1, hmul2⟩,
      ⟨fun i ↦ b.repr (e (b ⟨0, h.hn⟩)) i,
        (isTypeI_end_iff h hI e.toLinearMap).mp e.map_lie⟩⟩
  invFun g :=
    let hhom := (typeIEndMulEquiv h hI).symm ⟨(g.1 : Matrix (Fin n) (Fin n) F), g.2⟩
    let hhomInv := (typeIEndMulEquiv h hI).symm
      ⟨(g.1⁻¹ : Matrix.GeneralLinearGroup (Fin n) F).1, (typeIAutMatrixSubgroup F n).inv_mem g.2⟩
    { toLinearEquiv :=
        { toLinearMap := hhom.toLinearMap
          invFun := hhomInv
          left_inv := fun x ↦ by
            change hhomInv (hhom x) = x
            dsimp [hhom, hhomInv, typeIEndMulEquiv]
            rw [← LinearMap.comp_apply, ← Matrix.toLin_mul, Units.inv_mul, Matrix.toLin_one,
              LinearMap.id_apply]
          right_inv := fun x ↦ by
            change hhom (hhomInv x) = x
            dsimp [hhom, hhomInv, typeIEndMulEquiv]
            rw [← LinearMap.comp_apply, ← Matrix.toLin_mul, Units.mul_inv, Matrix.toLin_one,
              LinearMap.id_apply] }
      map_lie' := hhom.map_lie }
  left_inv e := by
    ext x
    simp [typeIEndMulEquiv, Matrix.toLin_toMatrix]
  right_inv g := by
    ext i j
    simp [typeIEndMulEquiv, LinearMap.toMatrix_toLin]
  map_mul' e₁ e₂ := Subtype.ext (Units.ext (LinearMap.toMatrix_mul b e₁.toLinearMap e₂.toLinearMap))

@[simp] theorem typeIAutMulEquiv_symm_apply (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h)
    (g : typeIAutMatrixSubgroup F n) (x : L) :
    ((typeIAutMulEquiv h hI).symm g) x = Matrix.toLin b b g.1 x := rfl

/-- In a cyclic Leibniz algebra of type (I), `End_{[,]}(L) = S ∪ Aut_{[,]}(L)`, where `S` is the
zero-multiplication ideal `{f | f ^ 2 = 0}` (Corollary 2.8). -/
theorem typeI_end_eq_zeroSquare_union_aut (h : IsCyclicLeibnizBasis b α) (hI : IsTypeI h) :
    (Set.univ : Set (LeibnizHom F L L)) =
      zeroSquareEndSet F L ∪
        Set.range (autToEndHom : LeibnizEquiv F L L → LeibnizHom F L L) := by
  ext f
  simp only [Set.mem_univ, true_iff, Set.mem_union, Set.mem_range]
  set γ : Fin n → F := fun i ↦ b.repr (f (b ⟨0, h.hn⟩)) i
  by_cases hγ0 : γ ⟨0, h.hn⟩ = 0
  · left
    intro x
    rw [← b.sum_repr x, map_sum, ← LeftLeibnizIdeal.mem_toSubmodule]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = ⟨0, h.hn⟩ := Fin.ext hi0
      rw [hi_eq, LeftLeibnizIdeal.mem_toSubmodule, IsCyclicLeibnizBasis.mem_derivedIdeal_iff h]
      exact hγ0
    · exact end_mem_derivedIdeal f
        (IsCyclicLeibnizBasis.basis_mem_derivedIdeal h (Nat.pos_of_ne_zero hi0))
  · right
    have hunit : IsUnit (LinearMap.toMatrix b b f.toLinearMap) := by
      rw [(isTypeI_end_iff h hI f.toLinearMap).mp f.map_lie, isUnit_typeIMatrix_iff h.hn]
      exact hγ0
    obtain ⟨u, hu⟩ := hunit
    let g : typeIAutMatrixSubgroup F n :=
      ⟨u, by
        change (u : Matrix (Fin n) (Fin n) F) ∈ typeIEndMatrixSubmonoid F n
        rw [hu]
        exact ⟨γ, (isTypeI_end_iff h hI f.toLinearMap).mp f.map_lie⟩⟩
    refine ⟨(typeIAutMulEquiv h hI).symm g, ?_⟩
    ext x
    have hlin : (((typeIAutMulEquiv h hI).symm g).toLeibnizHom.toLinearMap) =
        Matrix.toLin b b u.1 :=
      LinearMap.ext fun y ↦ typeIAutMulEquiv_symm_apply h hI g y
    have hmat : LinearMap.toMatrix b b (((typeIAutMulEquiv h hI).symm g).toLeibnizHom.toLinearMap) =
        LinearMap.toMatrix b b f.toLinearMap := by
      rw [hlin, LinearMap.toMatrix_toLin, hu]
    exact LinearMap.congr_fun (LinearEquiv.injective (LinearMap.toMatrix b b) hmat) x

end TypeIEndAut2

end Papers.arxiv_2108_06794
