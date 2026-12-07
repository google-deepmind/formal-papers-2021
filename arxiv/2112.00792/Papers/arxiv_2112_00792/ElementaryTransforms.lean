module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.Straightening
public import Papers.arxiv_2112_00792.SubOperators
public import Papers.arxiv_2112_00792.NewtonDegeneration
public import Mathlib.RingTheory.Ideal.Span

import Papers.arxiv_2112_00792.MatrixRank

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Bideterminant Reduction, Straightening Basis, and Determinantal Ideal Membership

This module completes the straightening-law theory (§2.5) and establishes §3.1 of
Andrews–Forbes (`arXiv:2112.00792`):

1. **Row and column transforms (`lem:row/col transform`)**: exact signed version of the elementary
   upper-triangular + reversal matrix transforms `M(Λ)` and `N(Ξ) = M(Ξ)ᵀ`, together with a
   compiling `2 × 2` witness documenting the sign factor omitted in the source text and the
   transpose convention for `N(Ξ)`.
2. **Linear independence and full straightening basis (`thm:straightening`)**: standard
   bideterminants form a free `R`-module basis of `MvPolynomial (Fin n × Fin m) R` over every
   commutative ring `R`.
3. **Determinantal ideals and width (`cor:width of I_r`)**: `f ∈ I_{n,m,r}` if and only if every
   standard bideterminant in the unique expansion of `f` has width at least `r`.
4. **Matrix generator characterization (`lem:vanish on matrix generator`)**: `f(G_{n,m,r-1}) = 0`
   if and only if `f ∈ I_{n,m,r}`, proved unconditionally over every commutative ring `R`.
5. **Single-bideterminant border degeneration (`prop:reduction to single bideterminant`)**: any
   nonzero `f ∈ I_{n,m,r}` degenerates under an invertible linear change of variables over
   `R[T; T⁻¹]` to `T^q · α · (K_σ | K_σ)(X) + O(T^{q+1})` with `α ≠ 0` and width `σ_1 ≥ r`.
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix LaurentPolynomial MonomialOrder
open MvPolynomial

section ElementaryTransforms

/-! ### 1. Elementary Matrices, Reversal Matrix, and Linear Substitutions -/

/-- Elementary matrix `E_{i,j}(z) = I + z e_{i,j}`. -/
@[expose] def elemMat {S : Type*} [CommRing S] (n : ℕ) (i j : Fin n) (z : S) :
    Matrix (Fin n) (Fin n) S :=
  Matrix.transvection i j z

theorem elemMat_def {S : Type*} [CommRing S] (n : ℕ) (i j : Fin n) (z : S) :
    elemMat n i j z = Matrix.transvection i j z := rfl

/-- Determinant of `E_{i,j}(z)` is `1` whenever `i ≠ j`. -/
theorem det_elemMat {S : Type*} [CommRing S] {n : ℕ} {i j : Fin n} (hij : i ≠ j) (z : S) :
    (elemMat n i j z).det = 1 :=
  Matrix.det_transvection_of_ne i j hij z

/-- Reversal permutation on `Fin n`. -/
@[expose] def revPerm (n : ℕ) : Equiv.Perm (Fin n) :=
  ⟨Fin.rev, Fin.rev, fun i => Fin.rev_rev i, fun i => Fin.rev_rev i⟩

theorem revPerm_def (n : ℕ) :
    revPerm n = ⟨Fin.rev, Fin.rev, fun i => Fin.rev_rev i, fun i => Fin.rev_rev i⟩ := rfl

/-- Reversal matrix `J_n` with `(J_n)_{a, b} = 1` iff `b = Fin.rev a`. -/
@[expose] def revMat {S : Type*} [CommRing S] (n : ℕ) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun a b => if b = Fin.rev a then 1 else 0

theorem revMat_def {S : Type*} [CommRing S] (n : ℕ) :
    revMat (S := S) n = Matrix.of fun a b => if b = Fin.rev a then 1 else 0 := rfl

theorem revMat_transpose {S : Type*} [CommRing S] (n : ℕ) :
    (revMat (S := S) n)ᵀ = revMat n := by
  ext a b
  simp only [Matrix.transpose_apply, revMat, Matrix.of_apply]
  have hiff : a = Fin.rev b ↔ b = Fin.rev a := by
    constructor <;> intro h <;> simp [h]
  simp [hiff]

theorem revMat_mul_revMat {S : Type*} [CommRing S] (n : ℕ) :
    revMat (S := S) n * revMat n = 1 := by
  ext a b
  simp only [Matrix.mul_apply, revMat, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev a)]
  · simp [eq_comm]
  · intro c _ hne; simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem det_revMat_isUnit {S : Type*} [CommRing S] (n : ℕ) :
    IsUnit (revMat (S := S) n).det := by
  refine ⟨⟨(revMat n).det, (revMat n).det, ?_, ?_⟩, rfl⟩ <;>
    rw [← Matrix.det_mul, revMat_mul_revMat, Matrix.det_one]

/-- Left linear substitution `X ↦ M * X` on `MvPolynomial (Fin n × Fin m) S`. -/
@[expose] noncomputable def substLeftMat {S : Type*} [CommRing S] {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) S) :
    MvPolynomial (Fin n × Fin m) S →ₐ[S] MvPolynomial (Fin n × Fin m) S :=
  MvPolynomial.aeval fun p => ∑ k : Fin n, MvPolynomial.C (M p.1 k) * MvPolynomial.X (k, p.2)

theorem substLeftMat_def {S : Type*} [CommRing S] {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) S) :
    substLeftMat (m := m) M =
      MvPolynomial.aeval fun p =>
        ∑ k : Fin n, MvPolynomial.C (M p.1 k) * MvPolynomial.X (k, p.2) := rfl

/-- Right linear substitution `X ↦ X * N` on `MvPolynomial (Fin n × Fin m) S`. -/
@[expose] noncomputable def substRightMat {S : Type*} [CommRing S] {n m : ℕ}
    (N : Matrix (Fin m) (Fin m) S) :
    MvPolynomial (Fin n × Fin m) S →ₐ[S] MvPolynomial (Fin n × Fin m) S :=
  MvPolynomial.aeval fun p => ∑ l : Fin m, MvPolynomial.C (N l p.2) * MvPolynomial.X (p.1, l)

theorem substRightMat_def {S : Type*} [CommRing S] {n m : ℕ}
    (N : Matrix (Fin m) (Fin m) S) :
    substRightMat (n := n) N =
      MvPolynomial.aeval fun p =>
        ∑ l : Fin m, MvPolynomial.C (N l p.2) * MvPolynomial.X (p.1, l) := rfl

theorem substLeftMat_comp {S : Type*} [CommRing S] {n m : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) S) (f : MvPolynomial (Fin n × Fin m) S) :
    substLeftMat M₁ (substLeftMat M₂ f) = substLeftMat (M₂ * M₁) f := by
  have h : (substLeftMat (m := m) M₁).comp (substLeftMat M₂) = substLeftMat (M₂ * M₁) := by
    apply MvPolynomial.algHom_ext
    intro ⟨a, b⟩
    simp only [AlgHom.comp_apply, substLeftMat, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact congrArg (fun g => g f) h

theorem substRightMat_comp {S : Type*} [CommRing S] {n m : ℕ}
    (N₁ N₂ : Matrix (Fin m) (Fin m) S) (f : MvPolynomial (Fin n × Fin m) S) :
    substRightMat N₁ (substRightMat N₂ f) = substRightMat (N₁ * N₂) f := by
  have h : (substRightMat (n := n) N₁).comp (substRightMat N₂) = substRightMat (N₁ * N₂) := by
    apply MvPolynomial.algHom_ext
    intro ⟨a, b⟩
    simp only [AlgHom.comp_apply, substRightMat, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum, Matrix.mul_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  exact congrArg (fun g => g f) h

theorem substLeftMat_substRightMat_comm {S : Type*} [CommRing S] {n m : ℕ}
    (M : Matrix (Fin n) (Fin n) S) (N : Matrix (Fin m) (Fin m) S)
    (f : MvPolynomial (Fin n × Fin m) S) :
    substLeftMat M (substRightMat N f) = substRightMat N (substLeftMat M f) := by
  have h : (substLeftMat M).comp (substRightMat N) = (substRightMat N).comp (substLeftMat M) := by
    apply MvPolynomial.algHom_ext
    intro ⟨a, b⟩
    simp only [AlgHom.comp_apply, substLeftMat, substRightMat, MvPolynomial.aeval_X, map_sum,
      map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  exact congrArg (fun g => g f) h

theorem substRightMat_transpose_eq_swap {S : Type*} [CommRing S] {n m : ℕ}
    (M : Matrix (Fin m) (Fin m) S) (f : MvPolynomial (Fin n × Fin m) S) :
    substRightMat Mᵀ f = MvPolynomial.rename Prod.swap
      (substLeftMat M (MvPolynomial.rename Prod.swap f)) := by
  have h : substRightMat (n := n) Mᵀ =
      (MvPolynomial.rename Prod.swap).comp
        ((substLeftMat M).comp (MvPolynomial.rename Prod.swap)) := by
    apply MvPolynomial.algHom_ext
    intro ⟨a, b⟩
    simp only [AlgHom.comp_apply, substRightMat, substLeftMat, MvPolynomial.rename_X,
      Prod.swap_prod_mk, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.rename_C,
      Matrix.transpose_apply]
  exact congrArg (fun g => g f) h

/-- Canonical tableau `K_σ` defined when all parts of `σ` are `≤ n`. -/
@[expose] def stdCanonTab {n : ℕ} (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) : List (List (Fin n)) :=
  σ.attach.map fun ⟨len, hmem⟩ =>
    (List.finRange len).map fun i => ⟨i.1, lt_of_lt_of_le i.2 (hσ len hmem)⟩

theorem stdCanonTab_def {n : ℕ} (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) :
    stdCanonTab σ hσ =
      σ.attach.map fun ⟨len, hmem⟩ =>
        (List.finRange len).map fun i => ⟨i.1, lt_of_lt_of_le i.2 (hσ len hmem)⟩ := rfl

theorem tabShape_stdCanonTab {n : ℕ} (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) :
    tabShape (stdCanonTab σ hσ) = σ := by
  simp [tabShape_def, stdCanonTab]

theorem isConjSemistandard_stdCanonTab {n : ℕ} {σ : List ℕ}
    (hpart : IsPartition σ) (hσ : ∀ x ∈ σ, x ≤ n) :
    IsConjSemistandard (stdCanonTab σ hσ) := by
  refine ⟨by rw [tabShape_stdCanonTab]; exact hpart, ?_, ?_⟩
  · intro r hr
    simp only [stdCanonTab, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hr
    rcases hr with ⟨len, hmem, rfl⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab
    simp [Fin.lt_def, hab]
  · intro i₁ i₂ h₁ h₂ hle j hj₁ hj₂
    simp only [stdCanonTab, List.getElem_map, List.getElem_finRange]
    exact le_rfl

/-- Sign introduced when replacing `i` by `j` (`i < j`) in a strictly increasing row `r` and
re-sorting it into strictly increasing order. -/
@[expose] def rowSubSign {n : ℕ} (i j : Fin n) (r : List (Fin n)) : ℤˣ :=
  if i ∈ r ∧ j ∉ r then
    (-1 : ℤˣ) ^ (r.countP fun x => decide (i < x ∧ x < j))
  else 1

theorem rowSubSign_def {n : ℕ} (i j : Fin n) (r : List (Fin n)) :
    rowSubSign i j r =
      if i ∈ r ∧ j ∉ r then
        (-1 : ℤˣ) ^ (r.countP fun x => decide (i < x ∧ x < j))
      else 1 := rfl

/-- Product of `rowSubSign i j` over all rows of `S`. -/
@[expose] def tabSubSign {n : ℕ} (i j : Fin n) (S : List (List (Fin n))) : ℤˣ :=
  (S.map (rowSubSign i j)).prod

theorem tabSubSign_def {n : ℕ} (i j : Fin n) (S : List (List (Fin n))) :
    tabSubSign i j S = (S.map (rowSubSign i j)).prod := rfl

/-- Sign introduced when reversing a row of length `k` (`(-1)^(k*(k-1)/2)`). -/
@[expose] def revRowSign (k : ℕ) : ℤˣ :=
  (-1 : ℤˣ) ^ (k * (k - 1) / 2)

/-- Product of `revRowSign` over all parts of a partition `σ`. -/
@[expose] def revTabSign (σ : List ℕ) : ℤˣ :=
  (σ.map revRowSign).prod

theorem revTabSign_def (σ : List ℕ) :
    revTabSign σ = (σ.map revRowSign).prod := rfl

/-- Action of `elemMat n i j z` on a single `rowMinor` with strictly increasing row `r`
and `i < j`. -/
theorem substLeftMat_elemMat_rowMinor {S : Type*} [CommRing S] {n m : ℕ}
    {i j : Fin n} (hij : i < j) (z : S)
    (r : List (Fin n)) (c : List (Fin m)) (hr : r.Pairwise (· < ·)) :
    substLeftMat (elemMat n i j z) (rowMinor S r c) =
      rowMinor S r c +
        if i ∈ r ∧ j ∉ r then
          MvPolynomial.C (z * ((rowSubSign i j r : ℤ) : S)) * rowMinor S (rowSub i j r) c
        else 0 := by
  by_cases hlen : r.length = c.length
  · have hsub : substLeftMat (elemMat n i j z) (rowMinor S r c) =
        (Matrix.of fun (a b : Fin r.length) =>
          (if r[a] = i then
            MvPolynomial.X (i, c[b]'(hlen ▸ b.2)) +
              MvPolynomial.C z * MvPolynomial.X (j, c[b]'(hlen ▸ b.2))
          else MvPolynomial.X (r[a], c[b]'(hlen ▸ b.2)))).det := by
      simp only [rowMinor_def]
      simp only [hlen, ↓reduceDIte]
      rw [AlgHom.map_det]
      congr 1
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.of_apply, substLeftMat, elemMat, Matrix.transvection, Matrix.add_apply,
        Matrix.one_apply, Matrix.single, AlgHom.mapMatrix_apply, Matrix.map_apply,
        MvPolynomial.aeval_X, Fin.getElem_fin, Fin.val_cast]
      by_cases hai : r[a.1] = i
      · simp only [hai, ↓reduceIte]
        have hsum : ∑ k : Fin n, MvPolynomial.C ((if i = k then (1 : S) else 0) +
            if i = i ∧ j = k then z else 0) * MvPolynomial.X (k, c[b.1]'(hlen ▸ b.2)) =
            MvPolynomial.X (i, c[b.1]'(hlen ▸ b.2)) +
              MvPolynomial.C z * MvPolynomial.X (j, c[b.1]'(hlen ▸ b.2)) := by
          have hne : j ≠ i := ne_of_gt hij
          rw [Finset.sum_eq_add i j hne.symm]
          · simp [hne.symm, hne]
          · intro k _ ⟨hki, hkj⟩
            simp [Ne.symm hki, Ne.symm hkj]
          · intro h; exact absurd (Finset.mem_univ _) h
          · intro h; exact absurd (Finset.mem_univ _) h
        simpa using hsum
      · simp only [hai, ↓reduceIte]
        rw [Finset.sum_eq_single r[a.1]]
        · simp [Ne.symm hai]
        · intro k _ hne; simp [Ne.symm hai, Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsub]
    by_cases hi : i ∈ r
    · rcases List.mem_iff_getElem.1 hi with ⟨idx, hidx, hr_idx⟩
      let idxF : Fin r.length := ⟨idx, hidx⟩
      have huniq : ∀ a : Fin r.length, r[a] = i ↔ a = idxF := by
        intro a
        constructor
        · intro ha
          have hnd : r.Nodup := hr.imp ne_of_lt
          exact (List.nodup_iff_injective_getElem.1 hnd) (a₁ := a) (a₂ := idxF)
            (ha.trans hr_idx.symm)
        · rintro rfl; exact hr_idx
      let M₀ : Matrix (Fin r.length) (Fin r.length) (MvPolynomial (Fin n × Fin m) S) :=
        Matrix.of fun a b => MvPolynomial.X (r[a], c[b]'(hlen ▸ b.2))
      let vJ : Fin r.length → MvPolynomial (Fin n × Fin m) S :=
        fun b => MvPolynomial.X (j, c[b]'(hlen ▸ b.2))
      have hmat_eq : (Matrix.of fun (a b : Fin r.length) =>
            if r[a] = i then MvPolynomial.X (i, c[b]'(hlen ▸ b.2)) +
              MvPolynomial.C z * MvPolynomial.X (j, c[b]'(hlen ▸ b.2))
            else MvPolynomial.X (r[a], c[b]'(hlen ▸ b.2))) =
          Matrix.updateRow M₀ idxF
            (M₀ idxF + (MvPolynomial.C z : MvPolynomial (Fin n × Fin m) S) • vJ) := by
        refine Matrix.ext fun a b => ?_
        simp only [Matrix.of_apply, Matrix.updateRow_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, M₀, vJ]
        by_cases ha : a = idxF
        · subst ha; simp [idxF, hr_idx]
        · have hne : r[a] ≠ i := fun h => ha ((huniq a).1 h)
          simp only [ha, ↓reduceIte, Fin.getElem_fin] at *
          simp [hne]
      rw [hmat_eq, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul]
      have hM₀ : M₀.det = rowMinor S r c := by
        simp only [rowMinor_def]; simp [hlen, M₀]
      rw [hM₀]
      by_cases hj : j ∈ r
      · -- `j ∈ r`: the second determinant has two identical rows!
        rcases List.mem_iff_getElem.1 hj with ⟨jdx, hjdx, hr_jdx⟩
        let jdxF : Fin r.length := ⟨jdx, hjdx⟩
        have hne_idx : idxF ≠ jdxF := fun h => by
          have : i = j := hr_idx.symm.trans
            ((congrArg (fun x : Fin r.length => r[x]) h).trans hr_jdx)
          exact ne_of_lt hij this
        have hdet0 : (M₀.updateRow idxF vJ).det = 0 := by
          refine Matrix.det_zero_of_row_eq hne_idx ?_
          funext b
          simp [Matrix.updateRow_apply, hne_idx.symm, M₀, vJ, jdxF, hr_jdx]
        simp [hi, hj, hdet0]
      · -- `i ∈ r ∧ j ∉ r`: `M₀.updateRow idxF vJ` is `rowMinor` of `r.set idx j`, which sorts
        -- to `rowSub i j r` with sign `rowSubSign i j r`!
        simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte, map_mul, map_intCast]
        congr 1
        -- Show `(M₀.updateRow idxF vJ).det = (rowSubSign i j r : S) * rowMinor S (rowSub i j r) c`.
        have hnd : r.Nodup := hr.imp ne_of_lt
        let r' := rowSub i j r
        have hr'_len : r'.length = r.length := length_rowSub i j r
        have hr'_inc : r'.Pairwise (· < ·) := pairwise_lt_rowSub hr
        have hmem_r' : ∀ x : Fin n, x ∈ r' ↔ (x ∈ r ∧ x ≠ i) ∨ x = j := by
          intro x
          dsimp only [r']; rw [rowSub_def]
          simp only [hi, hj, not_false_eq_true, and_self, ↓reduceIte]
          rw [(List.mergeSort_perm _ _).mem_iff, List.mem_map]
          constructor
          · rintro ⟨y, hy, rfl⟩
            by_cases hyi : y = i
            · right; simp [hyi]
            · left; simp [hyi, hy]
          · rintro (⟨hx, hxi⟩ | rfl)
            · exact ⟨x, hx, by simp [hxi]⟩
            · exact ⟨i, hi, by simp⟩
        -- Build the explicit permutation `σ : Equiv.Perm (Fin r.length)` moving `idxF` right past
        -- all elements strictly between `i` and `j`.
        let k : ℕ := r.countP fun x => decide (i < x ∧ x < j)
        have hidx_k : idx + k < r.length := by
          have hsub : (r.filter fun x => decide (i < x ∧ x < j)).Sublist (r.drop (idx + 1)) := by
            have h1 : r = r.take (idx + 1) ++ r.drop (idx + 1) := (List.take_append_drop _ _).symm
            conv_lhs => rw [h1]
            rw [List.filter_append]
            have h0 : (r.take (idx + 1)).filter (fun x => decide (i < x ∧ x < j)) = [] := by
              rw [List.filter_eq_nil_iff]
              intro x hx
              rcases List.mem_iff_getElem.1 hx with ⟨t, ht, hxt⟩
              rw [List.length_take] at ht
              rw [List.getElem_take] at hxt
              have hle : t ≤ idx := by omega
              have hx_le : x ≤ i := by
                rcases eq_or_lt_of_le hle with rfl | hlt
                · rw [← hxt, hr_idx]
                · rw [← hxt, ← hr_idx]
                  exact le_of_lt (List.pairwise_iff_getElem.1 hr t idx (by omega) hidx hlt)
              simp [not_lt.2 hx_le]
            rw [h0, List.nil_append]
            exact List.filter_sublist
          have hlen_sub := hsub.length_le
          rw [← List.countP_eq_length_filter, List.length_drop] at hlen_sub
          dsimp only [k]; omega
        let target : List (Fin n) :=
          r.take idx ++ (r.drop (idx + 1)).take k ++ [j] ++ r.drop (idx + 1 + k)
        have hlt_between : ∀ t : ℕ, (ht : t < r.length) →
            (i < r[t] ∧ r[t] < j) ↔ (idx < t ∧ t ≤ idx + k) := by
          have hcont : ∀ t₁ t₂ : ℕ, (h1 : t₁ < r.length) → (h2 : t₂ < r.length) →
              idx < t₁ → t₁ ≤ t₂ → r[t₂] < j → r[t₁] < j := by
            intro t₁ t₂ h1 h2 _ hle h2j
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact h2j
            · exact lt_trans (List.pairwise_iff_getElem.1 hr t₁ t₂ h1 h2 hlt) h2j
          let S_bt : Finset (Fin r.length) := Finset.univ.filter fun t => i < r[t] ∧ r[t] < j
          have hS_card : S_bt.card = k := by
            have h1 : k = (List.finRange r.length).countP (fun t : Fin r.length =>
                decide (i < r[t] ∧ r[t] < j)) := by
              have hmap : r = (List.finRange r.length).map fun t : Fin r.length => r[t] := by
                apply List.ext_getElem (by simp)
                intro a ha₁ ha₂; simp
              conv_lhs => dsimp only [k]; rw [hmap, List.countP_map]
              rfl
            rw [h1, List.countP_eq_length_filter]
            have hnd_f : ((List.finRange r.length).filter fun t : Fin r.length =>
                decide (i < r[t] ∧ r[t] < j)).Nodup :=
              (List.nodup_finRange r.length).filter _
            rw [← List.toFinset_card_of_nodup hnd_f]
            congr 1; ext t; simp [S_bt]
          have hS_eq : S_bt = Finset.univ.filter fun t : Fin r.length =>
              idx < t.1 ∧ t.1 ≤ idx + k := by
            let T_bt : Finset (Fin r.length) :=
              Finset.univ.filter fun t : Fin r.length => idx < t.1 ∧ t.1 ≤ idx + k
            have hT_card : T_bt.card = k := by
              have hbij : T_bt = Finset.univ.image (fun s : Fin k =>
                  (⟨idx + 1 + s.1, by omega⟩ : Fin r.length)) := by
                ext t; simp only [T_bt, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_image]
                constructor
                · intro ⟨h1, h2⟩
                  exact ⟨⟨t.1 - (idx + 1), by omega⟩, Fin.ext (by dsimp; omega)⟩
                · rintro ⟨s, rfl⟩; dsimp; omega
              rw [hbij, Finset.card_image_of_injective]
              · simp
              · intro a b h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            by_contra hne
            have hnot_sub : ¬ S_bt ⊆ T_bt := fun h =>
              hne (Finset.eq_of_subset_of_card_le h (by rw [hS_card, hT_card]))
            rw [Finset.not_subset] at hnot_sub
            rcases hnot_sub with ⟨t₀, ht₀S, ht₀T⟩
            simp only [S_bt, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀S
            simp only [T_bt, Finset.mem_filter, Finset.mem_univ, true_and] at ht₀T
            have hidx_lt : idx < t₀.1 := by
              by_contra hle
              push Not at hle
              rcases eq_or_lt_of_le hle with hEq | hlt
              · have hEq_el : r[t₀] = i := by simpa [hEq] using hr_idx
                rw [hEq_el] at ht₀S
                exact lt_irrefl i ht₀S.1
              · have hlt_el : r[t₀] < i :=
                  hr_idx ▸ List.pairwise_iff_getElem.1 hr t₀.1 idx t₀.2 hidx hlt
                exact lt_asymm hlt_el ht₀S.1
            have ht₀_gt : idx + k < t₀.1 := by omega
            have hT_sub : T_bt ⊆ S_bt := by
              intro t ht
              simp only [T_bt, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              simp only [S_bt, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨hr_idx ▸ List.pairwise_iff_getElem.1 hr idx t.1 hidx t.2 ht.1,
                hcont t.1 t₀.1 t.2 t₀.2 ht.1 (by omega) ht₀S.2⟩
            have hcard_lt : T_bt.card < S_bt.card := by
              refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hT_sub, ?_⟩)
              intro hEq
              have ht₀_in_S : t₀ ∈ S_bt := by simpa [S_bt] using ht₀S
              have ht₀_in_T : t₀ ∈ T_bt := hEq ▸ ht₀_in_S
              exact ht₀T (by simpa [T_bt] using ht₀_in_T)
            omega
          intro t ht
          have hmem := Finset.ext_iff.1 hS_eq ⟨t, ht⟩
          simpa [S_bt] using hmem
        have htarget_len : target.length = r.length := by
          simp [target]; omega
        have htarget_get : ∀ a : ℕ, (ha : a < r.length) →
            target[a]'(htarget_len.symm ▸ ha) =
              if a < idx then r[a]
              else if h2 : a < idx + k then r[a + 1]'(by omega)
              else if a = idx + k then j
              else r[a] := by
          intro a ha
          dsimp only [target]
          have h1 : (r.take idx).length = idx := List.length_take_of_le (by omega)
          have h2 : ((r.drop (idx + 1)).take k).length = k := by
            rw [List.length_take, List.length_drop]; omega
          by_cases ha1 : a < idx
          · simp only [ha1, ↓reduceIte]
            rw [List.getElem_append_left (by simp [h1]; omega),
              List.getElem_append_left (by simp [h1]; omega),
              List.getElem_append_left (by omega), List.getElem_take]
          · simp only [ha1, ↓reduceIte]
            by_cases ha2 : a < idx + k
            · simp only [ha2, ↓reduceDIte]
              rw [List.getElem_append_left (by simp [h1, h2]; omega),
                List.getElem_append_left (by simp [h1, h2]; omega),
                List.getElem_append_right (by omega), List.getElem_take, List.getElem_drop]
              congr 1; omega
            · simp only [ha2, ↓reduceDIte]
              by_cases ha3 : a = idx + k
              · simp only [ha3, ↓reduceIte]
                rw [List.getElem_append_left (by simp [h1, h2]),
                  List.getElem_append_right (by simp [h1, h2])]
                simp
              · simp only [ha3, ↓reduceIte]
                rw [List.getElem_append_right (by simp [h1, h2]; omega), List.getElem_drop]
                congr 1; simp [h1, h2]; omega
        have htarget_inc : target.Pairwise (· < ·) := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have ha' : a < r.length := htarget_len ▸ ha
          have hb' : b < r.length := htarget_len ▸ hb
          rw [htarget_get a ha', htarget_get b hb']
          have hr_lt : ∀ x y : ℕ, (hx : x < r.length) → (hy : y < r.length) → x < y →
              r[x] < r[y] := fun x y hx hy hxy => List.pairwise_iff_getElem.1 hr x y hx hy hxy
          have hgt_j : ∀ t : ℕ, (ht : t < r.length) → idx + k < t → j < r[t] := by
            intro t ht hgt
            have hne_j : r[t] ≠ j := fun h => hj (h ▸ List.getElem_mem ht)
            have hi_lt : i < r[t] := hr_idx ▸ hr_lt idx t hidx ht (by omega)
            have hnot_lt : ¬ r[t] < j := by
              intro hlt
              have := (hlt_between t ht).1 ⟨hi_lt, hlt⟩
              omega
            exact lt_of_le_of_ne (not_lt.1 hnot_lt) hne_j.symm
          split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 <;>
            try omega
          · exact hr_lt a b ha' hb' hab
          · exact hr_lt a (b + 1) ha' (by omega) (by omega)
          · exact lt_trans (hr_idx ▸ hr_lt a idx ha' hidx h1) hij
          · exact hr_lt a b ha' hb' hab
          · exact hr_lt (a + 1) (b + 1) (by omega) (by omega) (by omega)
          · exact ((hlt_between (a + 1) (by omega)).2 ⟨by omega, by omega⟩).2
          · exact hr_lt (a + 1) b (by omega) hb' (by omega)
          · exact hgt_j b hb' (by omega)
          · exact hr_lt a b ha' hb' hab
        have htarget_eq_r' : target = r' := by
          have hmem_t : ∀ x : Fin n, x ∈ target ↔ x ∈ r' := by
            intro x
            rw [hmem_r', List.mem_iff_getElem]
            constructor
            · rintro ⟨a, ha, rfl⟩
              have ha' : a < r.length := htarget_len ▸ ha
              rw [htarget_get a ha']
              split_ifs with h1 h2 h3
              · left; exact ⟨List.getElem_mem ha', fun h => by
                  have := (huniq ⟨a, ha'⟩).1 h; simp [idxF] at this; omega⟩
              · left; exact ⟨List.getElem_mem (by omega), fun h => by
                  have := (huniq ⟨a + 1, by omega⟩).1 h; simp [idxF] at this; omega⟩
              · right; rfl
              · left; exact ⟨List.getElem_mem ha', fun h => by
                  have := (huniq ⟨a, ha'⟩).1 h; simp [idxF] at this; omega⟩
            · rintro (⟨hx, hxi⟩ | rfl)
              · rcases List.mem_iff_getElem.1 hx with ⟨t, ht, rfl⟩
                have hne_idx : t ≠ idx := fun h => hxi (by simpa [h] using hr_idx)
                by_cases ht1 : t < idx
                · refine ⟨t, htarget_len.symm ▸ ht, ?_⟩
                  rw [htarget_get t ht]; simp only [ht1, ↓reduceIte]
                · by_cases ht2 : t ≤ idx + k
                  · refine ⟨t - 1, htarget_len.symm ▸ (by omega), ?_⟩
                    rw [htarget_get (t - 1) (by omega)]
                    have hlt1 : ¬ t - 1 < idx := by omega
                    have hlt2 : t - 1 < idx + k := by omega
                    simp only [hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
                    congr 1; omega
                  · refine ⟨t, htarget_len.symm ▸ ht, ?_⟩
                    rw [htarget_get t ht]
                    have hlt2 : ¬ t < idx + k := by omega
                    have hne3 : t ≠ idx + k := by omega
                    simp only [ht1, hlt2, hne3, ↓reduceIte, ↓reduceDIte]
              · refine ⟨idx + k, htarget_len.symm ▸ hidx_k, ?_⟩
                rw [htarget_get (idx + k) hidx_k]
                have hlt1 : ¬ idx + k < idx := by omega
                have hlt2 : ¬ idx + k < idx + k := by omega
                simp only [hlt1, hlt2, ↓reduceIte, ↓reduceDIte]
          have hperm := (List.perm_ext_iff_of_nodup (htarget_inc.imp ne_of_lt)
            (hr'_inc.imp ne_of_lt)).2 hmem_t
          exact hperm.eq_of_sortedLE
            (List.sortedLE_iff_pairwise.2 (htarget_inc.imp le_of_lt))
            (List.sortedLE_iff_pairwise.2 (hr'_inc.imp le_of_lt))
        let shiftR : ∀ d : ℕ, idx + d < r.length → Equiv.Perm (Fin r.length) :=
          Nat.rec (fun _ => 1) fun d ihd hd =>
            ihd (by omega) * Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩
        have hshift_sign : ∀ (d : ℕ) (hd : idx + d < r.length),
            Equiv.Perm.sign (shiftR d hd) = (-1 : ℤˣ) ^ d := by
          intro d
          induction d with
          | zero => intro _; simp [shiftR]
          | succ d ihd =>
            intro hd
            have hne : (⟨idx + d, by omega⟩ : Fin r.length) ≠ ⟨idx + d + 1, hd⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            change Equiv.Perm.sign
              (shiftR d (by omega) *
                Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩) = _
            rw [map_mul, ihd (by omega), Equiv.Perm.sign_swap hne, pow_succ]
        have hshift_val : ∀ (d : ℕ) (hd : idx + d < r.length) (a : Fin r.length),
            (shiftR d hd a).1 =
              if a.1 < idx then a.1
              else if a.1 < idx + d then a.1 + 1
              else if a.1 = idx + d then idx
              else a.1 := by
          intro d
          induction d with
          | zero =>
            intro _ a
            change a.1 = _
            split_ifs <;> omega
          | succ d ihd =>
            intro hd a
            change (shiftR d (by omega)
              (Equiv.swap (⟨idx + d, by omega⟩ : Fin r.length) ⟨idx + d + 1, hd⟩ a)).1 = _
            rw [ihd (by omega), Equiv.swap_apply_def]
            by_cases h1 : a = ⟨idx + d, by omega⟩
            · simp only [h1, ↓reduceIte]
              have h1' : a.1 = idx + d := congrArg Fin.val h1
              split_ifs <;> omega
            · simp only [h1, ↓reduceIte]
              have h1' : a.1 ≠ idx + d := fun h => h1 (Fin.ext h)
              by_cases h2 : a = ⟨idx + d + 1, hd⟩
              · simp only [h2, ↓reduceIte]
                have h2' : a.1 = idx + d + 1 := congrArg Fin.val h2
                split_ifs <;> omega
              · simp only [h2, ↓reduceIte]
                have h2' : a.1 ≠ idx + d + 1 := fun h => h2 (Fin.ext h)
                split_ifs <;> omega
        let π : Equiv.Perm (Fin r.length) := shiftR k hidx_k
        have hsign_π : Equiv.Perm.sign π = (-1 : ℤˣ) ^ k := hshift_sign k hidx_k
        have hmat_perm : (M₀.updateRow idxF vJ).submatrix π id =
            Matrix.of fun (a b : Fin r.length) =>
              MvPolynomial.X (r'[a]'(hr'_len.symm ▸ a.2), c[b]'(hlen ▸ b.2)) := by
          refine Matrix.ext fun a b => ?_
          simp only [Matrix.submatrix_apply, id_eq, Matrix.updateRow_apply, Matrix.of_apply,
            M₀, vJ, ← htarget_eq_r', Fin.getElem_fin]
          rw [htarget_get a.1 a.2]
          have hπv : (π a).1 =
              if a.1 < idx then a.1
              else if a.1 < idx + k then a.1 + 1
              else if a.1 = idx + k then idx
              else a.1 := hshift_val k hidx_k a
          by_cases h1 : a.1 < idx
          · have hπe : (π a).1 = a.1 := by simpa [h1] using hπv
            have hne : π a ≠ idxF := fun h => by
              have := congrArg Fin.val h; simp only [idxF] at this; omega
            simp only [h1, hne, ↓reduceIte, hπe]
          · simp only [h1, ↓reduceIte]
            by_cases h2 : a.1 < idx + k
            · have hπe : (π a).1 = a.1 + 1 := by simpa [h1, h2] using hπv
              have hne : π a ≠ idxF := fun h => by
                have := congrArg Fin.val h; simp only [idxF] at this; omega
              simp only [h2, hne, ↓reduceIte, ↓reduceDIte, hπe]
            · simp only [h2, ↓reduceDIte]
              by_cases h3 : a.1 = idx + k
              · have hπe : (π a).1 = idx := by simpa [h1, h2, h3] using hπv
                have heq : π a = idxF := Fin.ext hπe
                simp only [h3, heq, ↓reduceIte]
              · have hπe : (π a).1 = a.1 := by simpa [h1, h2, h3] using hπv
                have hne : π a ≠ idxF := fun h => by
                  have := congrArg Fin.val h; simp only [idxF] at this; omega
                simp only [h3, hne, ↓reduceIte, hπe]
        have hdet_perm := Matrix.det_permute π (M₀.updateRow idxF vJ)
        rw [hmat_perm, hsign_π] at hdet_perm
        have hr'_det : (Matrix.of fun (a b : Fin r.length) =>
            MvPolynomial.X (r'[a]'(hr'_len.symm ▸ a.2), c[b]'(hlen ▸ b.2))).det =
            rowMinor S r' c := by
          simp only [rowMinor_def]
          have hlen' : r'.length = c.length := hr'_len.trans hlen
          simp only [hlen', ↓reduceDIte]
          let e : Fin r.length ≃ Fin r'.length := finCongr hr'_len.symm
          rw [← Matrix.det_reindex_self e]
          exact congrArg Matrix.det (Matrix.ext fun a b => by simp [e])
        rw [hr'_det] at hdet_perm
        have hrowSign : (rowSubSign i j r : ℤ) = ((-1 : ℤˣ) ^ k : ℤˣ) := by
          simp [rowSubSign, hi, hj, k]
        rw [hrowSign]
        have hmul_sign : ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin m) S) *
            (((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin m) S)) = 1 := by
          rw [← Int.cast_mul, ← Units.val_mul]
          have : ((-1 : ℤˣ) ^ k) * ((-1 : ℤˣ) ^ k) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [this]; simp
        have hdet_eq : (M₀.updateRow idxF vJ).det =
            ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin m) S) * rowMinor S r' c := by
          calc (M₀.updateRow idxF vJ).det
              = 1 * (M₀.updateRow idxF vJ).det := (one_mul _).symm
            _ = ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin m) S) *
                (((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) : MvPolynomial (Fin n × Fin m) S) *
                  (M₀.updateRow idxF vJ).det) := by
                rw [← mul_assoc, hmul_sign, one_mul]
            _ = _ := by rw [← hdet_perm]
        rw [hdet_eq]
        ring
    · -- `i ∉ r`: `M` is unchanged!
      simp only [hi, false_and, ↓reduceIte, add_zero]
      simp only [rowMinor_def]
      simp only [hlen, ↓reduceDIte]
      congr 1; refine Matrix.ext fun a b => ?_
      have hne : r[a.1] ≠ i := fun h => hi (h ▸ List.getElem_mem _)
      simp [Matrix.of_apply, hne]
  · simp only [rowMinor_def]
    have hlen' : (rowSub i j r).length ≠ c.length := by rw [length_rowSub]; exact hlen
    simp [hlen, hlen']

/-- Action of `revMat n` on `rowMinor` for the reversed canonical row `[n - k, ..., n - 1]`. -/
theorem substLeftMat_revMat_rowMinor_revCanon {S : Type*} [CommRing S] {n m : ℕ}
    {k : ℕ} (hk : k ≤ n) (c : List (Fin m)) :
    substLeftMat (revMat (S := S) n)
      (rowMinor S ((List.finRange k).map fun i => ⟨n - k + i.1, by omega⟩) c) =
      MvPolynomial.C ((revRowSign k : ℤ) : S) *
        rowMinor S ((List.finRange k).map fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩) c := by
  let rRev : List (Fin n) := (List.finRange k).map fun i => ⟨n - k + i.1, by omega⟩
  let rCan : List (Fin n) := (List.finRange k).map fun i => ⟨i.1, lt_of_lt_of_le i.2 hk⟩
  change substLeftMat (revMat (S := S) n) (rowMinor S rRev c) =
    MvPolynomial.C ((revRowSign k : ℤ) : S) * rowMinor S rCan c
  by_cases hlen : k = c.length
  · have hlen1 : rRev.length = c.length := by simp [rRev, hlen]
    have hlen2 : rCan.length = c.length := by simp [rCan, hlen]
    simp only [rowMinor_def]
    simp only [hlen1, hlen2, ↓reduceDIte]
    rw [AlgHom.map_det]
    let e1 : Fin rRev.length ≃ Fin k := finCongr (by simp [rRev])
    let e2 : Fin rCan.length ≃ Fin k := finCongr (by simp [rCan])
    rw [← Matrix.det_reindex_self e1, ← Matrix.det_reindex_self e2]
    let Mcan : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin m) S) :=
      Matrix.of fun a b => MvPolynomial.X (⟨a.1, lt_of_lt_of_le a.2 hk⟩, c[b.1]'(hlen ▸ b.2))
    have hRHS : Matrix.reindex e2 e2 (Matrix.of fun (a b : Fin rCan.length) =>
        MvPolynomial.X (rCan[a], c[Fin.cast hlen2 b])) = Mcan := by
      refine Matrix.ext fun a b => ?_
      simp [e2, rCan, Mcan]
    have hLHS : Matrix.reindex e1 e1 ((substLeftMat (revMat n)).mapMatrix
        (Matrix.of fun (a b : Fin rRev.length) =>
          MvPolynomial.X (rRev[a], c[Fin.cast hlen1 b]))) =
        Mcan.submatrix (revPerm k) id := by
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AlgHom.mapMatrix_apply,
        Matrix.map_apply, Matrix.of_apply, substLeftMat, revMat, id_eq, Mcan, revPerm,
        MvPolynomial.aeval_X, Equiv.coe_fn_mk]
      rw [Finset.sum_eq_single (Fin.rev (rRev[e1.symm a]))]
      · simp only [↓reduceIte, map_one, one_mul]
        congr 1
        refine Prod.ext (Fin.ext ?_) ?_
        · simp only [rRev, e1, Fin.getElem_fin, List.getElem_map, List.getElem_finRange,
            Fin.val_rev, finCongr_symm, finCongr_apply, Fin.val_cast]
          omega
        · simp [e1]
      · intro l _ hne
        simp only [Fin.getElem_fin] at hne
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hLHS, hRHS, Matrix.det_permute]
    have hsign_rev : Equiv.Perm.sign (revPerm k) = revRowSign k := by
      clear hRHS hLHS Mcan e1 e2 hlen1 hlen2 hlen rRev rCan c hk
      induction k with
      | zero =>
        have h1 : revPerm 0 = 1 := by ext a; exact a.elim0
        rw [h1, map_one]; rfl
      | succ k ih =>
        let emb : Equiv.Perm (Fin (k + 1)) :=
          ⟨fun a => if h : a.1 < k then ⟨(revPerm k ⟨a.1, h⟩).1, by omega⟩ else ⟨k, by omega⟩,
           fun a => if h : a.1 < k then ⟨(revPerm k ⟨a.1, h⟩).1, by omega⟩ else ⟨k, by omega⟩,
           fun a => by
             apply Fin.ext; dsimp only [revPerm, Equiv.coe_fn_mk]
             split_ifs with h1 h2 <;> dsimp at * <;> simp [Fin.val_rev] at * <;> omega,
           fun a => by
             apply Fin.ext; dsimp only [revPerm, Equiv.coe_fn_mk]
             split_ifs with h1 h2 <;> dsimp at * <;> simp [Fin.val_rev] at * <;> omega⟩
        let shiftCycle : ∀ d : ℕ, d ≤ k → Equiv.Perm (Fin (k + 1)) :=
          Nat.rec (fun _ => 1) fun d ihd hd =>
            Equiv.swap (⟨d, by omega⟩ : Fin (k + 1)) ⟨d + 1, by omega⟩ * ihd (by omega)
        have hshift_sign : ∀ (d : ℕ) (hd : d ≤ k),
            Equiv.Perm.sign (shiftCycle d hd) = (-1 : ℤˣ) ^ d := by
          intro d
          induction d with
          | zero => intro _; simp [shiftCycle]
          | succ d ihd =>
            intro hd
            have hne : (⟨d, by omega⟩ : Fin (k + 1)) ≠ ⟨d + 1, by omega⟩ := by
              intro h; have := congrArg Fin.val h; dsimp at this; omega
            change Equiv.Perm.sign
              (Equiv.swap (⟨d, by omega⟩ : Fin (k + 1)) ⟨d + 1, by omega⟩ *
                shiftCycle d (by omega)) = _
            rw [map_mul, Equiv.Perm.sign_swap hne, ihd (by omega), pow_succ, mul_comm]
        have hshift_val : ∀ (d : ℕ) (hd : d ≤ k) (a : Fin (k + 1)),
            (shiftCycle d hd a).1 =
              if a.1 = 0 then d else if a.1 ≤ d then a.1 - 1 else a.1 := by
          intro d
          induction d with
          | zero =>
            intro _ a
            change a.1 = _
            split_ifs <;> omega
          | succ d ihd =>
            intro hd a
            change (Equiv.swap (⟨d, by omega⟩ : Fin (k + 1)) ⟨d + 1, by omega⟩
              (shiftCycle d (by omega) a)).1 = _
            have hprev := ihd (by omega) a
            rw [Equiv.swap_apply_def]
            by_cases h1 : shiftCycle d (by omega) a = ⟨d, by omega⟩
            · simp only [h1, ↓reduceIte]
              have h1' : (shiftCycle d (by omega) a).1 = d := congrArg Fin.val h1
              split_ifs at hprev ⊢ <;> omega
            · simp only [h1, ↓reduceIte]
              have h1' : (shiftCycle d (by omega) a).1 ≠ d := fun h => h1 (Fin.ext h)
              by_cases h2 : shiftCycle d (by omega) a = ⟨d + 1, by omega⟩
              · simp only [h2, ↓reduceIte]
                have h2' : (shiftCycle d (by omega) a).1 = d + 1 := congrArg Fin.val h2
                split_ifs at hprev ⊢ <;> omega
              · simp only [h2, ↓reduceIte]
                have h2' : (shiftCycle d (by omega) a).1 ≠ d + 1 := fun h => h2 (Fin.ext h)
                split_ifs at hprev ⊢ <;> omega
        let cyc : Equiv.Perm (Fin (k + 1)) := shiftCycle k le_rfl
        have hfact : revPerm (k + 1) = emb * cyc := by
          ext a
          simp only [Equiv.Perm.mul_apply, revPerm, emb, Equiv.coe_fn_mk, Fin.val_rev]
          have hc : (cyc a).1 = if a.1 = 0 then k else if a.1 ≤ k then a.1 - 1 else a.1 :=
            hshift_val k le_rfl a
          change _ = (if h : (cyc a).1 < k then
            (⟨(revPerm k ⟨(cyc a).1, h⟩).1, by omega⟩ : Fin (k + 1)) else ⟨k, by omega⟩).1
          split_ifs with h1
          · simp only [revPerm, Equiv.coe_fn_mk, Fin.val_rev]
            split_ifs at hc <;> omega
          · dsimp only
            split_ifs at hc <;> omega
        have hemb_sign : Equiv.Perm.sign emb = Equiv.Perm.sign (revPerm k) := by
          let f : Fin k ↪ Fin (k + 1) := Fin.castSuccEmb
          have heq : emb = Equiv.Perm.extendDomain (revPerm k)
              (Equiv.ofInjective f f.injective) := by
            ext a
            by_cases ha : a.1 < k
            · have hmem : a ∈ Set.range f := ⟨⟨a.1, ha⟩, Fin.ext rfl⟩
              rw [Equiv.Perm.extendDomain_apply_subtype _ _ hmem]
              have hpre : (Equiv.ofInjective f f.injective).symm ⟨a, hmem⟩ = ⟨a.1, ha⟩ := by
                apply (Equiv.ofInjective f f.injective).injective
                simp only [Equiv.apply_symm_apply]
                exact Subtype.ext (Fin.ext rfl)
              rw [hpre]
              simp only [emb, ha, Equiv.coe_fn_mk, dite_true, Equiv.ofInjective_apply, f,
                Fin.castSuccEmb_apply, Fin.val_castSucc]
            · have hnot : a ∉ Set.range f := by
                rintro ⟨x, hx⟩; have := congrArg Fin.val hx; dsimp [f] at this; omega
              rw [Equiv.Perm.extendDomain_apply_not_subtype _ _ hnot]
              simp only [emb, ha, Equiv.coe_fn_mk, dite_false]
              have := a.isLt; omega
          rw [heq, Equiv.Perm.sign_extendDomain]
        have hcyc_sign : Equiv.Perm.sign cyc = (-1 : ℤˣ) ^ k := hshift_sign k le_rfl
        rw [hfact, map_mul, hemb_sign, ih, hcyc_sign]
        unfold revRowSign
        rw [← pow_add]
        congr 1
        have htri : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
          cases k with
          | zero => rfl
          | succ m =>
            simp only [Nat.add_sub_cancel]
            have h1 : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
            omega
        simpa [Nat.add_sub_cancel] using htri
    rw [hsign_rev]
    simp
  · simp only [rowMinor_def]
    have h1 : rRev.length ≠ c.length := by simp [rRev, hlen]
    have h2 : rCan.length ≠ c.length := by simp [rCan, hlen]
    simp [h1, h2]

theorem substLeftMat_revMat_bidet_revCanon {S : Type*} [CommRing S] {n m : ℕ}
    (σ : List ℕ) (hσ : ∀ x ∈ σ, x ≤ n) (T : List (List (Fin m)))
    (hlen : σ.length = T.length) :
    substLeftMat (revMat (S := S) n) (bidet S (revCanonTableau n σ hσ) T) =
      MvPolynomial.C ((revTabSign σ : ℤ) : S) * bidet S (stdCanonTab σ hσ) T := by
  induction σ generalizing T with
  | nil =>
    cases T with
    | nil => simp [revCanonTableau_def, stdCanonTab, revTabSign]
    | cons _ _ => simp at hlen
  | cons k σ' ih =>
    cases T with
    | nil => simp at hlen
    | cons c T' =>
      have hk : k ≤ n := hσ k (List.mem_cons_self ..)
      have hσ' : ∀ x ∈ σ', x ≤ n := fun x hx => hσ x (List.mem_cons_of_mem _ hx)
      have hrc : revCanonTableau n (k :: σ') hσ =
          ((List.finRange k).map fun i => (⟨n - k + i.1, by omega⟩ : Fin n)) ::
            revCanonTableau n σ' hσ' := by
        simp [revCanonTableau_def]
      have hsc : stdCanonTab (k :: σ') hσ =
          ((List.finRange k).map fun i => (⟨i.1, lt_of_lt_of_le i.2 hk⟩ : Fin n)) ::
            stdCanonTab σ' hσ' := by
        simp [stdCanonTab]
      rw [hrc, hsc, bidet_cons, bidet_cons, map_mul,
        substLeftMat_revMat_rowMinor_revCanon hk c, ih hσ' T' (Nat.succ.inj hlen)]
      simp only [revTabSign, List.map_cons, List.prod_cons, Units.val_mul, Int.cast_mul, map_mul]
      ring

end ElementaryTransforms

end Papers.arxiv_2112_00792
