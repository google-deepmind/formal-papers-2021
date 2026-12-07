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

public import Papers.arxiv_2112_00792.RowColTransform
public import Papers.arxiv_2112_00792.Straightening
public import Papers.arxiv_2112_00792.MatrixRank

import Papers.arxiv_2112_00792.Laplace

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Straightening Basis, Determinantal Ideals, and Matrix Generator Vanishing

This module proves the full straightening basis theorem (`thm:straightening`), the exact signed
leading-coefficient forms of `lem:row/col transform`, the determinantal ideal width
characterization (`cor:width of I_r`), and the matrix-generator vanishing characterization
(`lem:vanish on matrix generator`) over every commutative ring `R`
(`arXiv:2112.00792`, §2.3, §2.5, §3.1).
-/

public section

namespace Papers.arxiv_2112_00792

open scoped BigOperators Matrix MonomialOrder
open MvPolynomial

section DiagonalSpecialization

/-! ### 1. Diagonal Specialization and Conjugate Partitions -/

/-- Specialize the `n × m` matrix `X` to `diag(y_0, ..., y_{B-1}, 0, ..., 0)` for `B ≤ min n m`. -/
noncomputable def diagEval (R : Type*) [CommRing R] (n m B : ℕ) :
    MvPolynomial (Fin n × Fin m) R →ₐ[R] MvPolynomial (Fin B) R :=
  MvPolynomial.aeval fun p =>
    if h : p.1.1 = p.2.1 ∧ p.1.1 < B then MvPolynomial.X ⟨p.1.1, h.2⟩ else 0

/-- The conjugate partition vector `σ' : Fin B →₀ ℕ` where `σ'_j = #{k | σ_k > j}`. -/
@[expose] noncomputable def conjVec (B : ℕ) (σ : List ℕ) : Fin B →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j => (σ.filter fun x => decide (j.1 < x)).length

theorem conjVec_def (B : ℕ) (σ : List ℕ) :
    conjVec B σ =
      Finsupp.equivFunOnFinite.symm fun j => (σ.filter fun x => decide (j.1 < x)).length := rfl

/-- Two partitions with all parts `≤ B` and the same `conjVec B` are equal. -/
theorem conjVec_injective {B : ℕ} {σ τ : List ℕ}
    (hσ : IsPartition σ) (hτ : IsPartition τ)
    (hσB : ∀ x ∈ σ, x ≤ B) (hτB : ∀ x ∈ τ, x ≤ B)
    (heq : conjVec B σ = conjVec B τ) : σ = τ := by
  have hfilt : ∀ k : ℕ, (σ.filter fun x => decide (k < x)).length =
      (τ.filter fun x => decide (k < x)).length := by
    intro k
    by_cases hk : k < B
    · have h := congrArg (fun f : Fin B →₀ ℕ => f ⟨k, hk⟩) heq
      simpa [conjVec] using h
    · have h1 : σ.filter (fun x => decide (k < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [show ¬ k < x by have := hσB x hx; omega]
      have h2 : τ.filter (fun x => decide (k < x)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; simp [show ¬ k < x by have := hτB x hx; omega]
      rw [h1, h2]
  have hcnt : ∀ m : ℕ, σ.count m = τ.count m := by
    intro m
    cases m with
    | zero =>
      have h1 : 0 ∉ σ := fun h => lt_irrefl 0 (hσ.2 0 h)
      have h2 : 0 ∉ τ := fun h => lt_irrefl 0 (hτ.2 0 h)
      rw [List.count_eq_zero.2 h1, List.count_eq_zero.2 h2]
    | succ k =>
      have hsplit : ∀ l : List ℕ,
          (l.filter fun x => decide (k < x)).length =
            l.count (k + 1) + (l.filter fun x => decide (k + 1 < x)).length := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.filter_cons, List.count_cons, beq_iff_eq]
          by_cases h1 : k < a
          · by_cases h2 : k + 1 < a
            · have hne : a ≠ k + 1 := by omega
              simp [h1, h2, hne, ih]; omega
            · have heq : a = k + 1 := by omega
              simp [heq, ih]; omega
          · have h2 : ¬ k + 1 < a := by omega
            have hne : a ≠ k + 1 := by omega
            simp [h1, h2, hne, ih]
      have h1 := hsplit σ
      have h2 := hsplit τ
      have hf1 := hfilt k
      have hf2 := hfilt (k + 1)
      omega
  have hperm : σ.Perm τ := List.perm_iff_count.2 hcnt
  have hrev_perm : σ.reverse.Perm τ.reverse :=
    (List.reverse_perm (l := σ)).trans (hperm.trans (List.reverse_perm (l := τ)).symm)
  have hrev_eq : σ.reverse = τ.reverse := hrev_perm.eq_of_sortedLE
    (List.sortedLE_iff_pairwise.2 (List.pairwise_reverse.2 hσ.1))
    (List.sortedLE_iff_pairwise.2 (List.pairwise_reverse.2 hτ.1))
  exact List.reverse_injective hrev_eq

/-- Evaluating a canonical bideterminant `(K_σ | K_σ)` at `diag(y_0, ..., y_{B-1}, 0, ...)`
yields the single monomial `y^{σ'}` whenever all parts of `σ` are `≤ B ≤ min n m`. -/
theorem diagEval_canonBidet {R : Type*} [CommRing R] {n m B : ℕ}
    (hBn : B ≤ n) (hBm : B ≤ m) {σ : List ℕ} (hσB : ∀ x ∈ σ, x ≤ B) :
    diagEval R n m B (bidet R (canonTab n σ) (canonTab m σ)) =
      MvPolynomial.monomial (conjVec B σ) 1 := by
  induction σ with
  | nil =>
    simp only [canonTab_def, List.map_nil, bidet_nil, map_one]
    have h0 : conjVec B [] = (0 : Fin B →₀ ℕ) := by ext j; simp [conjVec]
    rw [h0]; simp
  | cons k σ' ih =>
    have hkB : k ≤ B := hσB k (List.mem_cons_self ..)
    have hσ'B : ∀ x ∈ σ', x ≤ B := fun x hx => hσB x (List.mem_cons_of_mem _ hx)
    let rN : List (Fin n) := (List.finRange (min k n)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩
    let rM : List (Fin m) := (List.finRange (min k m)).map fun i =>
      ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k m)⟩
    have hconsN : canonTab n (k :: σ') = rN :: canonTab n σ' := rfl
    have hconsM : canonTab m (k :: σ') = rM :: canonTab m σ' := rfl
    rw [hconsN, hconsM, bidet_cons, map_mul, ih hσ'B]
    have hkn : min k n = k := min_eq_left (le_trans hkB hBn)
    have hkm : min k m = k := min_eq_left (le_trans hkB hBm)
    have hlen : rN.length = rM.length := by simp [rN, rM, hkn, hkm]
    have hminor : diagEval R n m B (rowMinor R rN rM) =
        MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm fun j : Fin B =>
          if j.1 < k then 1 else 0) 1 := by
      simp only [rowMinor_def]
      simp only [hlen, ↓reduceDIte]
      rw [AlgHom.map_det]
      let e : Fin rN.length ≃ Fin k := finCongr (by simp [rN, hkn])
      rw [← Matrix.det_reindex_self e]
      have hdiag : Matrix.reindex e e ((diagEval R n m B).mapMatrix
          (Matrix.of fun (a b : Fin rN.length) => MvPolynomial.X (rN[a], rM[Fin.cast hlen b]))) =
          Matrix.diagonal fun i : Fin k =>
            MvPolynomial.X (⟨i.1, lt_of_lt_of_le i.2 hkB⟩ : Fin B) := by
        refine Matrix.ext fun a b => ?_
        by_cases hab : a = b
        · subst hab
          have haB : a.1 < B := lt_of_lt_of_le a.2 hkB
          simp [diagEval, rN, rM, e, haB]
        · have hne : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
          simp [diagEval, rN, rM, e, hab, hne]
      rw [hdiag, Matrix.det_diagonal]
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
      have hsupp : (Finsupp.equivFunOnFinite.symm fun j : Fin B =>
          if j.1 < k then 1 else 0).support =
          Finset.univ.image fun i : Fin k => (⟨i.1, lt_of_lt_of_le i.2 hkB⟩ : Fin B) := by
        ext j
        simp only [Finsupp.mem_support_iff, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hj
          have hj' : (if j.1 < k then 1 else 0) ≠ 0 := by simpa using hj
          have hjk : j.1 < k := by by_contra h; simp [h] at hj'
          exact ⟨⟨j.1, hjk⟩, Fin.ext rfl⟩
        · rintro ⟨i, rfl⟩; simp [i.2]
      rw [hsupp, Finset.prod_image]
      · refine Finset.prod_congr rfl fun i _ => ?_
        simp [i.2]
      · intro i₁ _ i₂ _ hEq
        have hv : i₁.1 = i₂.1 := congrArg (Fin.val : Fin B → ℕ) hEq
        exact Fin.ext hv
    rw [hminor, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun u => MvPolynomial.monomial u (1 : R)) ?_
    ext j
    simp only [conjVec, Finsupp.add_apply, List.filter_cons]
    change (if j.1 < k then 1 else 0) + (σ'.filter fun x => decide (j.1 < x)).length =
      (if decide (j.1 < k) = true then k :: σ'.filter fun x => decide (j.1 < x)
        else σ'.filter fun x => decide (j.1 < x)).length
    by_cases hjk : j.1 < k <;> simp [hjk]; omega

end DiagonalSpecialization

section StraighteningBasis

/-! ### 2. Linear Independence and Full Straightening Basis (`thm:straightening`) -/

/-- **Linear independence of standard bideterminants (`thm:straightening`, independence part)**
over every commutative ring `R`. -/
theorem standardBidet_linearIndependent {R : Type*} [CommRing R] {n m : ℕ} {ι : Type*}
    (s : Finset ι) (α : ι → R)
    (S : ι → List (List (Fin n))) (T : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardBitableau (S k) (T k))
    (hinj : Set.InjOn (fun k => (S k, T k)) (s : Set ι))
    (hsum : ∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k) = 0) :
    ∀ k ∈ s, α k = 0 := by
  classical
  let s' := s.filter fun k => α k ≠ 0
  suffices hs' : s' = ∅ by
    intro k hk
    by_contra hne
    have : k ∈ s' := Finset.mem_filter.2 ⟨hk, hne⟩
    rw [hs'] at this; simp at this
  by_contra hne_empty
  have hs'_ne : s'.Nonempty := Finset.nonempty_iff_ne_empty.2 hne_empty
  have hsum' : ∑ k ∈ s', MvPolynomial.C (α k) * bidet R (S k) (T k) = 0 := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun k => α k ≠ 0)]
    have h0 : ∑ k ∈ s.filter (fun k => ¬ α k ≠ 0),
        MvPolynomial.C (α k) * bidet R (S k) (T k) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hα : α k = 0 := not_not.1 (Finset.mem_filter.1 hk).2
      simp [hα]
    rw [h0, add_zero]
  have hstd' : ∀ k ∈ s', IsStandardBitableau (S k) (T k) := fun k hk =>
    hstd k (Finset.mem_filter.1 hk).1
  have hrow := row_transform_top_coeff (R := R) s' hs'_ne α S T hstd'
  set eMaxL := MonomialOrder.lex.toSyn.symm
    (s'.sup' hs'_ne fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
  set A := s'.filter fun k => traceExp (S k) = eMaxL
  have hA_ne : A.Nonempty := hrow.1
  have hA_sum : ∑ k ∈ A, MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
      bidet R (canonTab n (tabShape (S k))) (T k) = 0 := by
    have h1 := hrow.2.2
    rw [hsum', map_zero] at h1
    simpa using h1.symm
  have hstdA : ∀ k ∈ A, IsStandardBitableau (canonTab n (tabShape (S k))) (T k) := by
    intro k hk
    have hk' := (Finset.mem_filter.1 hk).1
    have hbd := tabShape_le_of_isConjSemistandard (hstd' k hk').2.1
    exact ⟨(tabShape_canonTab hbd).trans (hstd' k hk').1,
      isConjSemistandard_canonTab (hstd' k hk').2.1.1 hbd, (hstd' k hk').2.2⟩
  let β : ι → R := fun k => ((compositeSign (S k) : ℤ) : R) * α k
  have hcol := col_transform_top_coeff (R := R) A hA_ne β
    (fun k => canonTab n (tabShape (S k))) T hstdA
  set eMaxR := MonomialOrder.lex.toSyn.symm
    (A.sup' hA_ne fun k => MonomialOrder.lex.toSyn (traceExp (T k)))
  set Bset := A.filter fun k => traceExp (T k) = eMaxR
  have hB_ne : Bset.Nonempty := hcol.1
  have hB_sum : ∑ k ∈ Bset, MvPolynomial.C (((compositeSign (T k) : ℤ) : R) * β k) *
      bidet R (canonTab n (tabShape (S k))) (canonTab m (tabShape (S k))) = 0 := by
    have h1 : ∑ k ∈ Bset, MvPolynomial.C (((compositeSign (T k) : ℤ) : R) * β k) *
        bidet R (canonTab n (tabShape (S k))) (canonTab m (tabShape (T k))) = 0 := by
      have hc := hcol.2.2
      rw [hA_sum, map_zero] at hc
      simpa using hc.symm
    rw [← h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkA := (Finset.mem_filter.1 hk).1
    have hk' := (Finset.mem_filter.1 hkA).1
    rw [(hstd' k hk').1]
  have hshape_inj : Set.InjOn (fun k => tabShape (S k)) (Bset : Set ι) := by
    intro k₁ hk₁ k₂ hk₂ hsh
    have hk₁A := (Finset.mem_filter.1 hk₁).1
    have hk₂A := (Finset.mem_filter.1 hk₂).1
    have hk₁' := (Finset.mem_filter.1 hk₁A).1
    have hk₂' := (Finset.mem_filter.1 hk₂A).1
    have htrS : subCountTrace (orderedPairs n) (S k₁) =
        subCountTrace (orderedPairs n) (S k₂) :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hk₁A).2.trans (Finset.mem_filter.1 hk₂A).2.symm)
    have htrT : subCountTrace (orderedPairs m) (T k₁) =
        subCountTrace (orderedPairs m) (T k₂) :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm)
    have hS_eq : S k₁ = S k₂ :=
      compositeSub_injective (hstd' k₁ hk₁').2.1 (hstd' k₂ hk₂').2.1 hsh htrS
    have hshT : tabShape (T k₁) = tabShape (T k₂) :=
      (hstd' k₁ hk₁').1.symm.trans (hsh.trans (hstd' k₂ hk₂').1)
    have hT_eq : T k₁ = T k₂ :=
      compositeSub_injective (hstd' k₁ hk₁').2.2 (hstd' k₂ hk₂').2.2 hshT htrT
    exact hinj (Finset.mem_filter.1 hk₁').1 (Finset.mem_filter.1 hk₂').1
      (Prod.ext hS_eq hT_eq)
  rcases hB_ne with ⟨k₀, hk₀⟩
  have hdiag0 := congrArg (diagEval R n m (min n m)) hB_sum
  rw [map_zero, map_sum] at hdiag0
  have hB_le : ∀ k ∈ Bset, ∀ x ∈ tabShape (S k), x ≤ min n m := by
    intro k hk x hx
    have hk' := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
    have h1 := tabShape_le_of_isConjSemistandard (hstd' k hk').2.1 x hx
    have h2 := tabShape_le_of_isConjSemistandard (hstd' k hk').2.2 x ((hstd' k hk').1 ▸ hx)
    exact le_min h1 h2
  have hdiag_eq : ∑ k ∈ Bset, MvPolynomial.monomial (conjVec (min n m) (tabShape (S k)))
      (((compositeSign (T k) : ℤ) : R) * β k) = 0 := by
    rw [← hdiag0]
    refine Finset.sum_congr rfl fun k hk => ?_
    symm
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      diagEval_canonBidet (min_le_left n m) (min_le_right n m) (hB_le k hk),
      MvPolynomial.C_mul_monomial, mul_one]
  have hcoeff0 := congrArg
    (fun p : MvPolynomial (Fin (min n m)) R => p.coeff (conjVec (min n m) (tabShape (S k₀))))
    hdiag_eq
  simp only [MvPolynomial.coeff_sum] at hcoeff0
  rw [Finset.sum_eq_single k₀] at hcoeff0
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff0
    have hα0 : α k₀ = 0 := by
      have hu1 : IsUnit (((compositeSign (T k₀) : ℤ) : R)) :=
        (compositeSign (T k₀)).isUnit.map (Int.castRingHom R)
      have hu2 : IsUnit (((compositeSign (S k₀) : ℤ) : R)) :=
        (compositeSign (S k₀)).isUnit.map (Int.castRingHom R)
      have hprod : IsUnit (((compositeSign (T k₀) : ℤ) : R) *
          ((compositeSign (S k₀) : ℤ) : R)) := hu1.mul hu2
      have hmul : (((compositeSign (T k₀) : ℤ) : R) * ((compositeSign (S k₀) : ℤ) : R)) *
          α k₀ = 0 := by
        simpa [β, mul_assoc] using hcoeff0
      exact hprod.mul_right_eq_zero.1 hmul
    have hk₀' := (Finset.mem_filter.1 (Finset.mem_filter.1 hk₀).1).1
    exact (Finset.mem_filter.1 hk₀').2 hα0
  · intro k hk hne
    rw [MvPolynomial.coeff_monomial]
    have hncv : conjVec (min n m) (tabShape (S k)) ≠ conjVec (min n m) (tabShape (S k₀)) := by
      intro hcv
      have hk' := (Finset.mem_filter.1 (Finset.mem_filter.1 hk).1).1
      have hk₀' := (Finset.mem_filter.1 (Finset.mem_filter.1 hk₀).1).1
      have hsh := conjVec_injective (hstd' k hk').2.1.1 (hstd' k₀ hk₀').2.1.1
        (hB_le k hk) (hB_le k₀ hk₀) hcv
      exact hne (hshape_inj hk hk₀ hsh)
    simp [hncv]
  · intro h; exact absurd hk₀ h

/-- **Lemma `lem:row/col transform` (left half, exact signed leading-coefficient form).** -/
theorem row_transform_leadingCoeff {R : Type*} [CommRing R] {n m : ℕ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (α : ι → R)
    (S : ι → List (List (Fin n))) (T : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardBitableau (S k) (T k))
    (hinj : Set.InjOn (fun k => (S k, T k)) (s : Set ι))
    (hα : ∀ k ∈ s, α k ≠ 0) :
    let F := evalLeftPoly (leftTransformMat R n)
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
    ∃ A : Finset ι, A ⊆ s ∧ A.Nonempty ∧
      MonomialOrder.lex.leadingCoeff F =
        ∑ k ∈ A, MvPolynomial.C (((compositeSign (S k) : ℤ) : R) * α k) *
          bidet R (canonTab n (tabShape (S k))) (T k) := by
  classical
  have hrow := row_transform_top_coeff (R := R) s hs α S T hstd
  set eMax := MonomialOrder.lex.toSyn.symm
    (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (S k)))
  set A := s.filter fun k => traceExp (S k) = eMax
  refine ⟨A, Finset.filter_subset _ _, hrow.1, ?_⟩
  set F := evalLeftPoly (leftTransformMat R n)
    (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
  have hne : F.coeff eMax ≠ 0 := by
    rw [hrow.2.2]
    intro h0
    have hstdA : ∀ k ∈ A, IsStandardBitableau (canonTab n (tabShape (S k))) (T k) := by
      intro k hk
      have hks := (Finset.mem_filter.1 hk).1
      have hbd := tabShape_le_of_isConjSemistandard (hstd k hks).2.1
      exact ⟨(tabShape_canonTab hbd).trans (hstd k hks).1,
        isConjSemistandard_canonTab (hstd k hks).2.1.1 hbd, (hstd k hks).2.2⟩
    have hinjA : Set.InjOn (fun k => (canonTab n (tabShape (S k)), T k)) (A : Set ι) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have hsh : tabShape (S k₁) = tabShape (S k₂) := by
        have h1 := congrArg (tabShape ∘ Prod.fst) hEq
        simp only [Function.comp_apply] at h1
        rw [tabShape_canonTab
              (tabShape_le_of_isConjSemistandard (hstd k₁ (Finset.mem_filter.1 hk₁).1).2.1),
            tabShape_canonTab
              (tabShape_le_of_isConjSemistandard (hstd k₂ (Finset.mem_filter.1 hk₂).1).2.1)] at h1
        exact h1
      have htrS : subCountTrace (orderedPairs n) (S k₁) =
          subCountTrace (orderedPairs n) (S k₂) :=
        (traceExp_eq_iff_subCountTrace_eq _ _).1
          ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm)
      have hS_eq : S k₁ = S k₂ := compositeSub_injective
        (hstd k₁ (Finset.mem_filter.1 hk₁).1).2.1
        (hstd k₂ (Finset.mem_filter.1 hk₂).1).2.1 hsh htrS
      have hT_eq : T k₁ = T k₂ := congrArg Prod.snd hEq
      exact hinj (Finset.mem_filter.1 hk₁).1 (Finset.mem_filter.1 hk₂).1
        (Prod.ext hS_eq hT_eq)
    rcases hrow.1 with ⟨k₀, hk₀⟩
    have hzero := standardBidet_linearIndependent A
      (fun k => ((compositeSign (S k) : ℤ) : R) * α k)
      (fun k => canonTab n (tabShape (S k))) T hstdA hinjA h0 k₀ hk₀
    have hu : IsUnit (((compositeSign (S k₀) : ℤ) : R)) :=
      (compositeSign (S k₀)).isUnit.map (Int.castRingHom R)
    exact hα k₀ (Finset.mem_filter.1 hk₀).1 (hu.mul_right_eq_zero.1 hzero)
  have hdeg : MonomialOrder.lex.degree F = eMax := by
    apply MonomialOrder.lex.toSyn.injective
    apply le_antisymm
    · exact MonomialOrder.lex.degree_le_iff.2 fun e he => hrow.2.1 e he
    · exact MonomialOrder.lex.le_degree (MvPolynomial.mem_support_iff.2 hne)
  rw [MonomialOrder.leadingCoeff, hdeg, hrow.2.2]

/-- **Lemma `lem:row/col transform` (right half, exact signed leading-coefficient form).** -/
theorem col_transform_leadingCoeff {R : Type*} [CommRing R] {n m : ℕ} {ι : Type*}
    (s : Finset ι) (hs : s.Nonempty) (α : ι → R)
    (S : ι → List (List (Fin n))) (T : ι → List (List (Fin m)))
    (hstd : ∀ k ∈ s, IsStandardBitableau (S k) (T k))
    (hinj : Set.InjOn (fun k => (S k, T k)) (s : Set ι))
    (hα : ∀ k ∈ s, α k ≠ 0) :
    let G := evalRightPoly (rightTransformMat R m)
      (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
    ∃ B : Finset ι, B ⊆ s ∧ B.Nonempty ∧
      MonomialOrder.lex.leadingCoeff G =
        ∑ k ∈ B, MvPolynomial.C (((compositeSign (T k) : ℤ) : R) * α k) *
          bidet R (S k) (canonTab m (tabShape (T k))) := by
  classical
  have hcol := col_transform_top_coeff (R := R) s hs α S T hstd
  set eMax := MonomialOrder.lex.toSyn.symm
    (s.sup' hs fun k => MonomialOrder.lex.toSyn (traceExp (T k)))
  set B := s.filter fun k => traceExp (T k) = eMax
  refine ⟨B, Finset.filter_subset _ _, hcol.1, ?_⟩
  set G := evalRightPoly (rightTransformMat R m)
    (∑ k ∈ s, MvPolynomial.C (α k) * bidet R (S k) (T k))
  have hne : G.coeff eMax ≠ 0 := by
    rw [hcol.2.2]
    intro h0
    have hstdB : ∀ k ∈ B, IsStandardBitableau (S k) (canonTab m (tabShape (T k))) := by
      intro k hk
      have hks := (Finset.mem_filter.1 hk).1
      have hbd := tabShape_le_of_isConjSemistandard (hstd k hks).2.2
      exact ⟨(hstd k hks).1.trans (tabShape_canonTab hbd).symm,
        (hstd k hks).2.1, isConjSemistandard_canonTab (hstd k hks).2.2.1 hbd⟩
    have hinjB : Set.InjOn (fun k => (S k, canonTab m (tabShape (T k)))) (B : Set ι) := by
      intro k₁ hk₁ k₂ hk₂ hEq
      have hsh : tabShape (T k₁) = tabShape (T k₂) := by
        have h1 := congrArg (tabShape ∘ Prod.snd) hEq
        simp only [Function.comp_apply] at h1
        rw [tabShape_canonTab
              (tabShape_le_of_isConjSemistandard (hstd k₁ (Finset.mem_filter.1 hk₁).1).2.2),
            tabShape_canonTab
              (tabShape_le_of_isConjSemistandard (hstd k₂ (Finset.mem_filter.1 hk₂).1).2.2)] at h1
        exact h1
      have htrT : subCountTrace (orderedPairs m) (T k₁) =
          subCountTrace (orderedPairs m) (T k₂) :=
        (traceExp_eq_iff_subCountTrace_eq _ _).1
          ((Finset.mem_filter.1 hk₁).2.trans (Finset.mem_filter.1 hk₂).2.symm)
      have hT_eq : T k₁ = T k₂ := compositeSub_injective
        (hstd k₁ (Finset.mem_filter.1 hk₁).1).2.2
        (hstd k₂ (Finset.mem_filter.1 hk₂).1).2.2 hsh htrT
      have hS_eq : S k₁ = S k₂ := congrArg Prod.fst hEq
      exact hinj (Finset.mem_filter.1 hk₁).1 (Finset.mem_filter.1 hk₂).1
        (Prod.ext hS_eq hT_eq)
    rcases hcol.1 with ⟨k₀, hk₀⟩
    have hzero := standardBidet_linearIndependent B
      (fun k => ((compositeSign (T k) : ℤ) : R) * α k)
      S (fun k => canonTab m (tabShape (T k))) hstdB hinjB h0 k₀ hk₀
    have hu : IsUnit (((compositeSign (T k₀) : ℤ) : R)) :=
      (compositeSign (T k₀)).isUnit.map (Int.castRingHom R)
    exact hα k₀ (Finset.mem_filter.1 hk₀).1 (hu.mul_right_eq_zero.1 hzero)
  have hdeg : MonomialOrder.lex.degree G = eMax := by
    apply MonomialOrder.lex.toSyn.injective
    apply le_antisymm
    · exact MonomialOrder.lex.degree_le_iff.2 fun e he => hcol.2.1 e he
    · exact MonomialOrder.lex.le_degree (MvPolynomial.mem_support_iff.2 hne)
  rw [MonomialOrder.leadingCoeff, hdeg, hcol.2.2]

/-- Standard bitableau type on `Fin n × Fin m`. -/
abbrev StdBitableau (n m : ℕ) :=
  {p : List (List (Fin n)) × List (List (Fin m)) // IsStandardBitableau p.1 p.2}

/-- Pack an integer-weighted list of standard bideterminants into a `Finsupp` over `R`. -/
private noncomputable def packStdList (R : Type*) [CommRing R] {n m : ℕ}
    (l : List (ℤ × List (List (Fin n)) × List (List (Fin m))))
    (hstd : ∀ t ∈ l, IsStandardBitableau t.2.1 t.2.2) :
    StdBitableau n m →₀ R :=
  l.attach.foldr
    (fun t acc => acc + Finsupp.single ⟨(t.1.2.1, t.1.2.2), hstd t.1 t.2⟩ (t.1.1 : R)) 0

private theorem packStdList_sum (R : Type*) [CommRing R] {n m : ℕ}
    (l : List (ℤ × List (List (Fin n)) × List (List (Fin m))))
    (hstd : ∀ t ∈ l, IsStandardBitableau t.2.1 t.2.2) :
    (packStdList R l hstd).sum (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) =
      (l.map fun t => (t.1 : MvPolynomial (Fin n × Fin m) R) * bidet R t.2.1 t.2.2).sum := by
  induction l with
  | nil => simp [packStdList]
  | cons a tl ih =>
    have hstd' : ∀ t ∈ tl, IsStandardBitableau t.2.1 t.2.2 :=
      fun t ht => hstd t (List.mem_cons_of_mem _ ht)
    have hstep : packStdList R (a :: tl) hstd =
        packStdList R tl hstd' +
          Finsupp.single ⟨(a.2.1, a.2.2), hstd a (List.mem_cons_self ..)⟩ (a.1 : R) := by
      simp only [packStdList, List.attach_cons, List.foldr_cons, List.foldr_map]
    rw [hstep, Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, add_mul]),
      Finsupp.sum_single_index (by simp), ih hstd', List.map_cons, List.sum_cons, map_intCast,
      add_comm]

private theorem packStdList_support (R : Type*) [CommRing R] {n m : ℕ}
    (l : List (ℤ × List (List (Fin n)) × List (List (Fin m))))
    (hstd : ∀ t ∈ l, IsStandardBitableau t.2.1 t.2.2)
    {p : StdBitableau n m} (hp : p ∈ (packStdList R l hstd).support) :
    ∃ t ∈ l, p.1 = (t.2.1, t.2.2) := by
  induction l with
  | nil =>
    change p ∈ (0 : StdBitableau n m →₀ R).support at hp
    simp at hp
  | cons a tl ih =>
    have hstd' : ∀ t ∈ tl, IsStandardBitableau t.2.1 t.2.2 :=
      fun t ht => hstd t (List.mem_cons_of_mem _ ht)
    have hstep : packStdList R (a :: tl) hstd =
        packStdList R tl hstd' +
          Finsupp.single ⟨(a.2.1, a.2.2), hstd a (List.mem_cons_self ..)⟩ (a.1 : R) := by
      simp only [packStdList, List.attach_cons, List.foldr_cons, List.foldr_map]
    rw [hstep] at hp
    rcases Finset.mem_union.1 (Finsupp.support_add hp) with h1 | h2
    · rcases ih hstd' h1 with ⟨t, ht, hEq⟩
      exact ⟨t, List.mem_cons_of_mem _ ht, hEq⟩
    · have hEq := Finset.mem_singleton.1 (Finsupp.support_single_subset h2)
      exact ⟨a, List.mem_cons_self .., congrArg Subtype.val hEq⟩

/-- **Theorem `thm:straightening` (full spanning part over any `CommRing R`)**:
every polynomial `f ∈ R[X]` can be written as a finite `R`-linear combination of distinct
standard bideterminants, uniquely by `standardBidet_linearIndependent`. -/
theorem standardBidet_span_all {R : Type*} [CommRing R] {n m : ℕ}
    (f : MvPolynomial (Fin n × Fin m) R) :
    ∃ (c : StdBitableau n m →₀ R),
      f = c.sum fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2 := by
  classical
  have hmon : ∀ (e : Fin n × Fin m →₀ ℕ) (a : R),
      ∃ c : StdBitableau n m →₀ R,
        MvPolynomial.monomial e a =
          c.sum fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2 := by
    intro e a
    have hprod : ∀ (s : Finset (Fin n × Fin m)),
        ∃ (S : List (List (Fin n))) (T : List (List (Fin m))),
          tabShape S = tabShape T ∧ (∀ y ∈ tabShape S, y = 1) ∧
          (∏ x ∈ s, (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ e x) =
            bidet R S T := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact ⟨[], [], rfl, by simp [tabShape_def], by simp⟩
      | insert x s' hx ih =>
        rcases ih with ⟨S', T', hsh', hones', hEq'⟩
        let S := List.replicate (e x) [x.1] ++ S'
        let T := List.replicate (e x) [x.2] ++ T'
        have hrep_bid : ∀ k : ℕ,
            bidet R (List.replicate k [x.1]) (List.replicate k [x.2]) =
              (MvPolynomial.X x : MvPolynomial (Fin n × Fin m) R) ^ k := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            simp only [List.replicate_succ, bidet_cons, ihk, pow_succ']
            congr 1
            simp only [rowMinor_def]
            simp
        have hlen_rep : (List.replicate (e x) [x.1]).length =
            (List.replicate (e x) [x.2]).length := by simp
        refine ⟨S, T, ?_, ?_, ?_⟩
        · simp only [S, T, tabShape_def, List.map_append, List.map_replicate, List.length_cons,
            List.length_nil]
          congr 1
        · intro y hy
          simp only [S, tabShape_def, List.map_append, List.mem_append, List.map_replicate,
            List.mem_replicate] at hy
          rcases hy with ⟨_, rfl⟩ | hy'
          · rfl
          · exact hones' y hy'
        · rw [Finset.prod_insert hx, hEq', ← hrep_bid (e x), bidet_append R hlen_rep]
    rcases hprod e.support with ⟨S, T, hsh, hones, hEq⟩
    have hpart : IsPartition (tabShape S) := by
      refine ⟨?_, fun y hy => by rw [hones y hy]; omega⟩
      exact List.pairwise_iff_getElem.2 fun i j _ hj _ => by
        rw [hones _ (List.getElem_mem _), hones _ (List.getElem_mem _)]
    rcases straightening_span (R := R) S T hsh hpart with ⟨l, hl_std, hsum⟩
    let c := a • packStdList R l (fun t ht => (hl_std t ht).1)
    refine ⟨c, ?_⟩
    have hsmul : c.sum (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) =
        MvPolynomial.C a *
          (packStdList R l (fun t ht => (hl_std t ht).1)).sum
            (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) := by
      rw [show c = a • packStdList R l (fun t ht => (hl_std t ht).1) from rfl,
        Finsupp.sum_smul_index'
          (h := fun (p : StdBitableau n m) (r : R) => MvPolynomial.C r * bidet R p.1.1 p.1.2)
          (by intro _; simp)]
      simp only [smul_eq_mul, map_mul, mul_assoc]
      rw [← Finsupp.mul_sum]
    rw [hsmul, packStdList_sum, ← hsum, ← hEq, MvPolynomial.monomial_eq]
    rfl
  rw [f.as_sum]
  choose c hc using fun e => hmon e (f.coeff e)
  refine ⟨∑ e ∈ f.support, c e, ?_⟩
  have hfin : ∀ s : Finset (Fin n × Fin m →₀ ℕ),
      (∑ e ∈ s, c e).sum (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) =
        ∑ e ∈ s, (c e).sum (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s' he ih =>
      rw [Finset.sum_insert he, Finset.sum_insert he,
        Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, add_mul]), ih]
  rw [hfin]
  exact Finset.sum_congr rfl fun e _ => hc e

/-- The unique standard bideterminant expansion `stdBidetCoeff f : StdBitableau n m →₀ R`. -/
noncomputable def stdBidetCoeff {R : Type*} [CommRing R] {n m : ℕ}
    (f : MvPolynomial (Fin n × Fin m) R) : StdBitableau n m →₀ R :=
  Classical.choose (standardBidet_span_all f)

theorem stdBidetCoeff_spec {R : Type*} [CommRing R] {n m : ℕ}
    (f : MvPolynomial (Fin n × Fin m) R) :
    f = (stdBidetCoeff f).sum fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2 :=
  Classical.choose_spec (standardBidet_span_all f)

theorem stdBidetCoeff_unique {R : Type*} [CommRing R] {n m : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} {c : StdBitableau n m →₀ R}
    (hc : f = c.sum fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) :
    c = stdBidetCoeff f := by
  classical
  have hdiff : (c - stdBidetCoeff f).sum
      (fun p r => MvPolynomial.C r * bidet R p.1.1 p.1.2) = 0 := by
    rw [Finsupp.sum_sub_index (by intro _ _ _; rw [map_sub, sub_mul]), ← hc, ← stdBidetCoeff_spec,
      sub_self]
  ext p
  by_cases hp : p ∈ (c - stdBidetCoeff f).support
  · have hzero := standardBidet_linearIndependent (c - stdBidetCoeff f).support
      (fun q => (c - stdBidetCoeff f) q) (fun q => q.1.1) (fun q => q.1.2)
      (fun q _ => q.2) (fun q₁ _ q₂ _ h => Subtype.ext h) hdiff p hp
    exact sub_eq_zero.1 hzero
  · exact sub_eq_zero.1 (Finsupp.notMem_support_iff.1 hp)

theorem stdBidetCoeff_add {R : Type*} [CommRing R] {n m : ℕ}
    (f g : MvPolynomial (Fin n × Fin m) R) :
    stdBidetCoeff (f + g) = stdBidetCoeff f + stdBidetCoeff g := by
  symm
  apply stdBidetCoeff_unique
  rw [Finsupp.sum_add_index' (by intro _; simp) (by intro _ _ _; rw [map_add, add_mul]),
    ← stdBidetCoeff_spec f, ← stdBidetCoeff_spec g]

theorem stdBidetCoeff_C_mul {R : Type*} [CommRing R] {n m : ℕ}
    (a : R) (f : MvPolynomial (Fin n × Fin m) R) :
    stdBidetCoeff (MvPolynomial.C a * f) = a • stdBidetCoeff f := by
  symm
  apply stdBidetCoeff_unique
  rw [Finsupp.sum_smul_index'
    (h := fun (p : StdBitableau n m) (r : R) => MvPolynomial.C r * bidet R p.1.1 p.1.2)
    (by intro _; simp)]
  simp only [smul_eq_mul, map_mul, mul_assoc]
  rw [← Finsupp.mul_sum, ← stdBidetCoeff_spec f]

end StraighteningBasis

section DeterminantalIdeal

/-! ### 3. Determinantal Ideals, Ideal Width (`cor:width of I_r`), and Matrix Generator Vanishing -/

/-- The determinantal ideal `I^{det}_{n,m,r} ⊆ R[X]` generated by all `r × r` minors of the
generic `n × m` matrix `X`. -/
noncomputable def determinantalIdeal (R : Type*) [CommRing R] (n m r : ℕ) :
    Ideal (MvPolynomial (Fin n × Fin m) R) :=
  Ideal.span {f | ∃ (row : List (Fin n)) (col : List (Fin m)),
    row.length = r ∧ col.length = r ∧ f = rowMinor R row col}

/-- Every `k × k` minor with `k ≥ r` lies in `determinantalIdeal R n m r` (via Laplace expansion
along the first `r` rows). -/
theorem rowMinor_mem_determinantalIdeal_of_ge {R : Type*} [CommRing R] {n m r : ℕ}
    (row : List (Fin n)) (col : List (Fin m)) (hr : r ≤ row.length) :
    rowMinor R row col ∈ determinantalIdeal R n m r := by
  simp only [rowMinor_def]
  split_ifs with hlen
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr
    let e : Fin row.length ≃ Fin (r + d) := finCongr hd
    let M : Matrix (Fin (r + d)) (Fin (r + d)) (MvPolynomial (Fin n × Fin m) R) :=
      Matrix.reindex e e (Matrix.of fun i j => MvPolynomial.X (row[i], col[Fin.cast hlen j]))
    have hdet_eq : (Matrix.of fun (i j : Fin row.length) =>
        MvPolynomial.X (R := R) (row[i], col[Fin.cast hlen j])).det = M.det := by
      simp [M]
    rw [hdet_eq, det_laplace_rows M]
    refine Ideal.sum_mem _ fun s _ => ?_
    refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ ?_)
    let row' : List (Fin n) := (List.finRange r).map fun i => row[e.symm (Fin.castAdd d i)]
    let col' : List (Fin m) :=
      (List.finRange r).map fun j => col[Fin.cast hlen (e.symm (embLeft s j))]
    have hrow'_len : row'.length = r := by simp [row']
    have hcol'_len : col'.length = r := by simp [col']
    have hsub_eq : (M.submatrix (Fin.castAdd d) (embLeft s)).det = rowMinor R row' col' := by
      simp only [rowMinor_def]
      have hlen' : row'.length = col'.length := by rw [hrow'_len, hcol'_len]
      simp only [hlen', ↓reduceDIte]
      let e' : Fin row'.length ≃ Fin r := finCongr hrow'_len
      rw [← Matrix.det_reindex_self e']
      congr 1
      refine Matrix.ext fun a b => ?_
      simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.of_apply, M, row', col', e',
        Fin.getElem_fin, List.getElem_map, List.getElem_finRange]
      congr 2
    rw [hsub_eq]
    exact Ideal.subset_span ⟨row', col', hrow'_len, hcol'_len, rfl⟩
  · exact Ideal.zero_mem _

/-- Every bideterminant of partition shape and width `≥ r` lies in `determinantalIdeal R n m r`. -/
theorem bidet_mem_determinantalIdeal_of_width_ge {R : Type*} [CommRing R] {n m r : ℕ}
    {S : List (List (Fin n))} {T : List (List (Fin m))}
    (hsh : tabShape S = tabShape T) (hw : r ≤ tabWidth S) :
    bidet R S T ∈ determinantalIdeal R n m r := by
  cases S with
  | nil =>
    have hr0 : r = 0 := by simpa [tabWidth_def, tabShape_def] using hw
    subst hr0
    have h1 : (1 : MvPolynomial (Fin n × Fin m) R) ∈ determinantalIdeal R n m 0 :=
      Ideal.subset_span ⟨[], [], rfl, rfl, by simp [rowMinor_def]⟩
    simp [Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one]
  | cons row S' =>
    cases T with
    | nil => simp [tabShape_def] at hsh
    | cons col T' =>
      rw [bidet_cons]
      have hrow_ge : r ≤ row.length := by simpa [tabWidth_def, tabShape_def] using hw
      exact Ideal.mul_mem_right _ _ (rowMinor_mem_determinantalIdeal_of_ge row col hrow_ge)

theorem tabWidth_eq_headD {α : Type*} (S : List (List α)) :
    tabWidth S = (tabShape S).headD 0 := by
  cases S <;> simp [tabWidth_def, tabShape_def]

/-- **Corollary `cor:width of I_r` (Andrews–Forbes, §2.3, over every `CommRing R`)**:
a polynomial `f ∈ R[X]` belongs to the determinantal ideal `I^{det}_{n,m,r}` if and only if
every standard bideterminant in the support of `f` has width at least `r`. -/
theorem mem_determinantalIdeal_iff_width_ge {R : Type*} [CommRing R] {n m r : ℕ}
    (f : MvPolynomial (Fin n × Fin m) R) :
    f ∈ determinantalIdeal R n m r ↔
      ∀ p ∈ (stdBidetCoeff f).support, r ≤ tabWidth p.1.1 := by
  classical
  constructor
  · intro hf
    let J_carrier : Set (MvPolynomial (Fin n × Fin m) R) :=
      {g | ∀ p ∈ (stdBidetCoeff g).support, r ≤ tabWidth p.1.1}
    have hJ_zero : (0 : MvPolynomial (Fin n × Fin m) R) ∈ J_carrier := by
      intro p hp
      have h0 : stdBidetCoeff (0 : MvPolynomial (Fin n × Fin m) R) = 0 :=
        (stdBidetCoeff_unique (c := 0) (by simp)).symm
      rw [h0] at hp; simp at hp
    have hJ_add : ∀ {g₁ g₂}, g₁ ∈ J_carrier → g₂ ∈ J_carrier → g₁ + g₂ ∈ J_carrier := by
      intro g₁ g₂ h₁ h₂ p hp
      rw [stdBidetCoeff_add] at hp
      rcases Finset.mem_union.1 (Finsupp.support_add hp) with h | h
      · exact h₁ p h
      · exact h₂ p h
    have hJ_C_mul : ∀ (a : R) {g}, g ∈ J_carrier → MvPolynomial.C a * g ∈ J_carrier := by
      intro a g hg p hp
      rw [stdBidetCoeff_C_mul] at hp
      exact hg p (Finsupp.support_smul hp)
    have hJ_bidet : ∀ {S : List (List (Fin n))} {T : List (List (Fin m))},
        tabShape S = tabShape T → IsPartition (tabShape S) → r ≤ tabWidth S →
        bidet R S T ∈ J_carrier := by
      intro S T hsh hpart hw p hp
      rcases straightening_span (R := R) S T hsh hpart with ⟨l, hl, hsum⟩
      have hcoeff : stdBidetCoeff (bidet R S T) = packStdList R l (fun t ht => (hl t ht).1) :=
        (stdBidetCoeff_unique (hsum.trans (packStdList_sum R l _).symm)).symm
      rw [hcoeff] at hp
      rcases packStdList_support R l _ hp with ⟨t, ht, hEq⟩
      have hle := headD_le_of_shapeLe (hl t ht).2
      rw [hEq, tabWidth_eq_headD]
      rw [tabWidth_eq_headD] at hw
      exact le_trans hw hle
    have hJ_X_mul : ∀ (x : Fin n × Fin m) {g}, g ∈ J_carrier →
        MvPolynomial.X x * g ∈ J_carrier := by
      intro x g hg
      rw [stdBidetCoeff_spec g, Finsupp.mul_sum]
      refine Finset.sum_induction _ (fun q => q ∈ J_carrier)
        (fun _ _ h₁ h₂ => hJ_add h₁ h₂) hJ_zero fun p hp => ?_
      have hmul : MvPolynomial.X x * (MvPolynomial.C (stdBidetCoeff g p) * bidet R p.1.1 p.1.2) =
          MvPolynomial.C (stdBidetCoeff g p) *
            bidet R (p.1.1 ++ [[x.1]]) (p.1.2 ++ [[x.2]]) := by
        have hlen : p.1.1.length = p.1.2.length := by
          have := congrArg List.length p.2.1; simpa [tabShape_def] using this
        rw [bidet_append R hlen, bidet_cons, bidet_nil, mul_one]
        have h11 : rowMinor R [x.1] [x.2] = MvPolynomial.X x := by
          simp only [rowMinor_def]; simp
        rw [h11]; ring
      dsimp only
      rw [hmul]
      refine hJ_C_mul _ (hJ_bidet ?_ ?_ ?_)
      · have hsh0 : List.map List.length p.1.1 = List.map List.length p.1.2 := p.2.1
        simp [tabShape_def, hsh0]
      · refine ⟨?_, ?_⟩
        · rw [tabShape_def, List.map_append, List.pairwise_append]
          refine ⟨p.2.2.1.1.1, by simp, fun a ha b hb => ?_⟩
          have hb1 : b = 1 := by simpa using hb
          have ha_pos : 0 < a := p.2.2.1.1.2 a ha
          omega
        · intro y hy
          simp only [tabShape_def, List.map_append, List.mem_append, List.map_singleton,
            List.mem_singleton] at hy
          rcases hy with hy | rfl
          · exact p.2.2.1.1.2 y hy
          · simp
      · have hw := hg p hp
        cases hS : p.1.1 with
        | nil =>
          have hr0 : r = 0 := by simpa [tabWidth_def, tabShape_def, hS] using hw
          subst hr0; exact Nat.zero_le _
        | cons row rest =>
          simpa [tabWidth_def, tabShape_def, hS] using hw
    have hJ_mul : ∀ (q : MvPolynomial (Fin n × Fin m) R) {g}, g ∈ J_carrier →
        q * g ∈ J_carrier := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C a => intro g hg; exact hJ_C_mul a hg
      | add q₁ q₂ hq₁ hq₂ => intro g hg; rw [add_mul]; exact hJ_add (hq₁ hg) (hq₂ hg)
      | mul_X q x hq => intro g hg; rw [mul_assoc]; exact hq (hJ_X_mul x hg)
    let J : Ideal (MvPolynomial (Fin n × Fin m) R) :=
      { carrier := J_carrier
        zero_mem' := hJ_zero
        add_mem' := hJ_add
        smul_mem' := fun q _ hg => hJ_mul q hg }
    have hle : determinantalIdeal R n m r ≤ J := by
      rw [determinantalIdeal, Ideal.span_le]
      rintro g ⟨row, col, hrow, hcol, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0
        intro p _; exact Nat.zero_le _
      · have hbid : rowMinor R row col = bidet R [row] [col] := by simp [bidet_cons]
        rw [hbid]
        exact hJ_bidet (by simp [tabShape_def, hrow, hcol])
          ⟨by simp [tabShape_def], by simp [tabShape_def, hrow]; omega⟩
          (by simp [tabWidth_def, hrow])
    exact hle hf
  · intro h
    rw [stdBidetCoeff_spec f]
    refine Ideal.sum_mem _ fun p hp => ?_
    exact Ideal.mul_mem_left _ _ (bidet_mem_determinantalIdeal_of_width_ge p.2.1 (h p hp))

/-- Over any commutative ring `S`, the product of an `(r + 1) × r` matrix and an `r × (r + 1)`
matrix has determinant `0`. -/
theorem det_mul_rect_eq_zero {S : Type*} [CommRing S] {r : ℕ}
    (A : Matrix (Fin (r + 1)) (Fin r) S) (B : Matrix (Fin r) (Fin (r + 1)) S) :
    (A * B).det = 0 := by
  let A' : Matrix (Fin (r + 1)) (Fin (r + 1)) S :=
    Matrix.of fun i k => if h : k.1 < r then A i ⟨k.1, h⟩ else 0
  let B' : Matrix (Fin (r + 1)) (Fin (r + 1)) S :=
    Matrix.of fun k j => if h : k.1 < r then B ⟨k.1, h⟩ j else 0
  have hmul : A * B = A' * B' := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.mul_apply, A', B', Matrix.of_apply, Fin.sum_univ_castSucc, Fin.val_castSucc,
      Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_irrefl, mul_zero, add_zero]
  rw [hmul, Matrix.det_mul]
  have hA'0 : A'.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.last r) fun i => by simp [A']
  rw [hA'0, zero_mul]

/-- Every polynomial in `determinantalIdeal R n m (r + 1)` vanishes on `matrixGenerator n m r R`. -/
theorem aeval_matrixGenerator_eq_zero_of_mem {R : Type*} [CommRing R] {n m r : ℕ}
    {f : MvPolynomial (Fin n × Fin m) R} (hf : f ∈ determinantalIdeal R n m (r + 1)) :
    MvPolynomial.aeval (matrixGenerator n m r R) f = 0 := by
  let ker : Ideal (MvPolynomial (Fin n × Fin m) R) :=
    RingHom.ker (MvPolynomial.aeval (R := R) (matrixGenerator n m r R)).toRingHom
  suffices hle : determinantalIdeal R n m (r + 1) ≤ ker from hle hf
  rw [determinantalIdeal, Ideal.span_le]
  rintro g ⟨row, col, hrow, hcol, rfl⟩
  change MvPolynomial.aeval (matrixGenerator n m r R) (rowMinor R row col) = 0
  simp only [rowMinor_def]
  have hlen : row.length = col.length := hrow.trans hcol.symm
  simp only [hlen, ↓reduceDIte]
  rw [AlgHom.map_det]
  let e : Fin row.length ≃ Fin (r + 1) := finCongr hrow
  rw [← Matrix.det_reindex_self e]
  let A : Matrix (Fin (r + 1)) (Fin r) (MvPolynomial ((Fin n × Fin r) ⊕ (Fin r × Fin m)) R) :=
    Matrix.of fun i k => MvPolynomial.X (Sum.inl (row[e.symm i], k))
  let B : Matrix (Fin r) (Fin (r + 1)) (MvPolynomial ((Fin n × Fin r) ⊕ (Fin r × Fin m)) R) :=
    Matrix.of fun k j => MvPolynomial.X (Sum.inr (k, col[Fin.cast hlen (e.symm j)]))
  have hAB : Matrix.reindex e e ((MvPolynomial.aeval (R := R) (matrixGenerator n m r R)).mapMatrix
      (Matrix.of fun (i j : Fin row.length) => MvPolynomial.X (row[i], col[Fin.cast hlen j]))) =
      A * B := by
    refine Matrix.ext fun i j => ?_
    simp [A, B, Matrix.mul_apply, matrixGenerator_def]
  rw [hAB]
  exact det_mul_rect_eq_zero A B

/-- **Lemma `lem:vanish on matrix generator` (Andrews–Forbes, §2.5, over every `CommRing R`)**:
a polynomial `f ∈ R[X]` vanishes on the rank-`r` matrix generator `G_{n,m,r}(Y, Z) = Y · Z`
if and only if `f ∈ I^{det}_{n,m,r+1}`. -/
theorem aeval_matrixGenerator_eq_zero_iff {R : Type*} [CommRing R] {n m r : ℕ}
    (f : MvPolynomial (Fin n × Fin m) R) :
    MvPolynomial.aeval (matrixGenerator n m r R) f = 0 ↔
      f ∈ determinantalIdeal R n m (r + 1) := by
  classical
  refine ⟨?_, aeval_matrixGenerator_eq_zero_of_mem⟩
  intro hvan
  let c := stdBidetCoeff f
  let s_lo := c.support.filter fun p => tabWidth p.1.1 ≤ r
  let s_hi := c.support.filter fun p => ¬ tabWidth p.1.1 ≤ r
  let f_lo := ∑ p ∈ s_lo, MvPolynomial.C (c p) * bidet R p.1.1 p.1.2
  let f_hi := ∑ p ∈ s_hi, MvPolynomial.C (c p) * bidet R p.1.1 p.1.2
  have hf_split : f = f_lo + f_hi := by
    rw [stdBidetCoeff_spec f]
    exact (Finset.sum_filter_add_sum_filter_not c.support _ _).symm
  have hf_hi_mem : f_hi ∈ determinantalIdeal R n m (r + 1) := by
    refine Ideal.sum_mem _ fun p hp => Ideal.mul_mem_left _ _ ?_
    have hgt : r + 1 ≤ tabWidth p.1.1 := by
      have := (Finset.mem_filter.1 hp).2; omega
    exact bidet_mem_determinantalIdeal_of_width_ge p.2.1 hgt
  have hlo_van : MvPolynomial.aeval (matrixGenerator n m r R) f_lo = 0 := by
    have h1 := congrArg (MvPolynomial.aeval (matrixGenerator n m r R)) hf_split
    rw [hvan, map_add, aeval_matrixGenerator_eq_zero_of_mem hf_hi_mem, add_zero] at h1
    exact h1.symm
  suffices hs_lo : s_lo = ∅ by
    have hf_eq : f = f_hi := by simp [hf_split, f_lo, hs_lo]
    rwa [hf_eq]
  by_contra hne
  have hs_ne : s_lo.Nonempty := Finset.nonempty_iff_ne_empty.2 hne
  let B := min r (min n m)
  have hrow := row_transform_top_coeff (R := R) s_lo hs_ne (fun p => c p)
    (fun p => p.1.1) (fun p => p.1.2) (fun p _ => p.2)
  set eMaxL := MonomialOrder.lex.toSyn.symm
    (s_lo.sup' hs_ne fun p => MonomialOrder.lex.toSyn (traceExp p.1.1))
  set A := s_lo.filter fun p => traceExp p.1.1 = eMaxL
  have hA_ne : A.Nonempty := hrow.1
  have hstdA : ∀ p ∈ A, IsStandardBitableau (canonTab n (tabShape p.1.1)) p.1.2 := by
    intro p hp
    have hbd := tabShape_le_of_isConjSemistandard p.2.2.1
    exact ⟨(tabShape_canonTab hbd).trans p.2.1,
      isConjSemistandard_canonTab p.2.2.1.1 hbd, p.2.2.2⟩
  let β : StdBitableau n m → R := fun p => ((compositeSign p.1.1 : ℤ) : R) * c p
  have hcol := col_transform_top_coeff (R := R) A hA_ne β
    (fun p => canonTab n (tabShape p.1.1)) (fun p => p.1.2) hstdA
  set eMaxR := MonomialOrder.lex.toSyn.symm
    (A.sup' hA_ne fun p => MonomialOrder.lex.toSyn (traceExp p.1.2))
  set Bset := A.filter fun p => traceExp p.1.2 = eMaxR
  have hB_ne : Bset.Nonempty := hcol.1
  let L₁ := (orderedPairs n).length
  let L₂ := (orderedPairs m).length
  let S_ring := MvPolynomial (Fin L₁) (MvPolynomial (Fin L₂) (MvPolynomial (Fin B) R))
  let Φ : MvPolynomial (Fin n × Fin m) R →+* S_ring :=
    (MvPolynomial.map ((MvPolynomial.map (diagEval R n m B).toRingHom).comp
      (evalRightPoly (rightTransformMat R m)))).comp (evalLeftPoly (leftTransformMat R n))
  have hΦ_zero : Φ f_lo = 0 := by
    let liftL : MvPolynomial (Fin L₁) R →+* S_ring :=
      MvPolynomial.map (MvPolynomial.C.comp (MvPolynomial.C (R := R)))
    let liftR : MvPolynomial (Fin L₂) R →+* S_ring :=
      MvPolynomial.C.comp (MvPolynomial.map (MvPolynomial.C (R := R)))
    let yVar : Fin B → S_ring := fun i => MvPolynomial.C (MvPolynomial.C (MvPolynomial.X i))
    let Ymat : Matrix (Fin n) (Fin r) S_ring := Matrix.of fun i k =>
      ∑ a : Fin n, liftL (leftTransformMat R n i a) *
        if h : a.1 = k.1 ∧ a.1 < B then yVar ⟨a.1, h.2⟩ else 0
    let Zmat : Matrix (Fin r) (Fin m) S_ring := Matrix.of fun k j =>
      ∑ b : Fin m, (if k.1 = b.1 ∧ k.1 < B then (1 : S_ring) else 0) *
        liftR (rightTransformMat R m b j)
    let c3 : R →+* S_ring :=
      MvPolynomial.C.comp (MvPolynomial.C.comp (MvPolynomial.C (R := R) (σ := Fin B)))
    let ψ : MvPolynomial ((Fin n × Fin r) ⊕ (Fin r × Fin m)) R →+* S_ring :=
      MvPolynomial.eval₂Hom c3 (Sum.elim (fun p => Ymat p.1 p.2) (fun q => Zmat q.1 q.2))
    have hΦ_eq : Φ = ψ.comp (MvPolynomial.aeval (R := R) (matrixGenerator n m r R)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [Φ, ψ, c3, evalLeftPoly_def, evalRightPoly_def, diagEval]
      · intro ⟨i, j⟩
        change Φ (MvPolynomial.X (i, j)) =
          ψ (MvPolynomial.aeval (R := R) (matrixGenerator n m r R) (MvPolynomial.X (i, j)))
        rw [MvPolynomial.aeval_X]
        have hliftL : ∀ q : MvPolynomial (Fin L₁) R,
            MvPolynomial.map ((MvPolynomial.map (diagEval R n m B).toRingHom).comp
              (evalRightPoly (rightTransformMat R m))) (q.map MvPolynomial.C) = liftL q := by
          intro q
          rw [MvPolynomial.map_map]
          exact congrArg (fun φ => MvPolynomial.map φ q)
            (RingHom.ext fun a => by simp [evalRightPoly_def, diagEval])
        have hliftR : ∀ q : MvPolynomial (Fin L₂) R,
            MvPolynomial.C (MvPolynomial.map (diagEval R n m B).toRingHom (q.map MvPolynomial.C)) =
              liftR q := by
          intro q
          rw [MvPolynomial.map_map]
          simp only [liftR, RingHom.comp_apply]
          congr 1
          exact congrArg (fun φ => MvPolynomial.map φ q)
            (RingHom.ext fun a => by simp [diagEval])
        have hLHS : Φ (MvPolynomial.X (i, j)) =
            ∑ a : Fin n, liftL (leftTransformMat R n i a) *
              ∑ b : Fin m, liftR (rightTransformMat R m b j) *
                if h : a.1 = b.1 ∧ a.1 < B then yVar ⟨a.1, h.2⟩ else 0 := by
          simp only [Φ, RingHom.comp_apply, evalLeftPoly_def, MvPolynomial.eval₂Hom_X', map_sum,
            map_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hliftL, MvPolynomial.map_C]
          congr 1
          simp only [RingHom.comp_apply, evalRightPoly_def, MvPolynomial.eval₂Hom_X',
            map_sum, map_mul]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [hliftR, MvPolynomial.map_C]
          congr 1
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, diagEval, MvPolynomial.aeval_X,
            yVar]
          split_ifs <;> simp
        have hRHS : ψ (matrixGenerator n m r R (i, j)) =
            ∑ a : Fin n, liftL (leftTransformMat R n i a) *
              ∑ b : Fin m, liftR (rightTransformMat R m b j) *
                if h : a.1 = b.1 ∧ a.1 < B then yVar ⟨a.1, h.2⟩ else 0 := by
          simp only [matrixGenerator_def, map_sum, map_mul, ψ, MvPolynomial.eval₂Hom_X',
            Sum.elim_inl, Sum.elim_inr, Ymat, Zmat, Matrix.of_apply]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hcond : a.1 = b.1 ∧ a.1 < B
          · have har : a.1 < r := lt_of_lt_of_le hcond.2 (min_le_left r _)
            have hbB : b.1 < B := hcond.1 ▸ hcond.2
            rw [Finset.sum_eq_single (⟨a.1, har⟩ : Fin r)]
            · simp only [hcond.1, hbB, and_self, ↓reduceDIte, ↓reduceIte]
              ring
            · intro k _ hk
              have hne : a.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
              simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp only [hcond, ↓reduceDIte, mul_zero]
            refine Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : a.1 = k.1 ∧ a.1 < B
            · have h2 : ¬ (k.1 = b.1 ∧ k.1 < B) := fun h => hcond ⟨h1.1.trans h.1, h1.2⟩
              simp [h1, h2]
            · simp [h1]
        rw [hLHS, hRHS]
    rw [hΦ_eq, RingHom.comp_apply]
    change ψ (MvPolynomial.aeval (matrixGenerator n m r R) f_lo) = 0
    rw [hlo_van, map_zero]
  have hB_diag0 : diagEval R n m B
      (∑ p ∈ Bset, MvPolynomial.C (((compositeSign p.1.2 : ℤ) : R) * β p) *
        bidet R (canonTab n (tabShape p.1.1)) (canonTab m (tabShape p.1.1))) = 0 := by
    have hc1 := congrArg (fun P : S_ring => (P.coeff eMaxL).coeff eMaxR) hΦ_zero
    have h0' : (((0 : S_ring).coeff eMaxL).coeff eMaxR) = 0 := by simp
    rw [h0'] at hc1
    simp only [Φ, RingHom.comp_apply, MvPolynomial.coeff_map] at hc1
    change diagEval R n m B
      ((evalRightPoly (rightTransformMat R m)
        ((evalLeftPoly (leftTransformMat R n) f_lo).coeff eMaxL)).coeff eMaxR) = 0 at hc1
    rw [hrow.2.2, hcol.2.2] at hc1
    rw [← hc1]
    congr 1
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [p.2.1]
  have hshape_inj : Set.InjOn (fun p : StdBitableau n m => tabShape p.1.1) (Bset : Set _) := by
    intro p₁ hp₁ p₂ hp₂ hsh
    have hp₁A := (Finset.mem_filter.1 hp₁).1
    have hp₂A := (Finset.mem_filter.1 hp₂).1
    have htrS : subCountTrace (orderedPairs n) p₁.1.1 = subCountTrace (orderedPairs n) p₂.1.1 :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hp₁A).2.trans (Finset.mem_filter.1 hp₂A).2.symm)
    have htrT : subCountTrace (orderedPairs m) p₁.1.2 = subCountTrace (orderedPairs m) p₂.1.2 :=
      (traceExp_eq_iff_subCountTrace_eq _ _).1
        ((Finset.mem_filter.1 hp₁).2.trans (Finset.mem_filter.1 hp₂).2.symm)
    have hS_eq := compositeSub_injective p₁.2.2.1 p₂.2.2.1 hsh htrS
    have hshT : tabShape p₁.1.2 = tabShape p₂.1.2 := p₁.2.1.symm.trans (hsh.trans p₂.2.1)
    have hT_eq := compositeSub_injective p₁.2.2.2 p₂.2.2.2 hshT htrT
    exact Subtype.ext (Prod.ext hS_eq hT_eq)
  have hB_le : ∀ p ∈ Bset, ∀ x ∈ tabShape p.1.1, x ≤ B := by
    intro p hp x hx
    have hp_lo := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have hw : tabWidth p.1.1 ≤ r := (Finset.mem_filter.1 hp_lo).2
    have hx_le_w : x ≤ tabWidth p.1.1 := by
      cases hS : p.1.1 with
      | nil => simp [tabShape_def, hS] at hx
      | cons row rest =>
        simp only [tabShape_def, hS, List.map_cons, List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact le_rfl
        · have hp_pw := p.2.2.1.1.1
          simp only [tabShape_def, hS, List.map_cons, List.pairwise_cons] at hp_pw
          exact hp_pw.1 x hx'
    have h1 := tabShape_le_of_isConjSemistandard p.2.2.1 x hx
    have h2 := tabShape_le_of_isConjSemistandard p.2.2.2 x (p.2.1 ▸ hx)
    exact le_min (le_trans hx_le_w hw) (le_min h1 h2)
  have hBn : B ≤ n := le_trans (min_le_right _ _) (min_le_left _ _)
  have hBm : B ≤ m := le_trans (min_le_right _ _) (min_le_right _ _)
  rw [map_sum] at hB_diag0
  have hdiag_eq : ∑ p ∈ Bset, MvPolynomial.monomial (conjVec B (tabShape p.1.1))
      (((compositeSign p.1.2 : ℤ) : R) * β p) = 0 := by
    rw [← hB_diag0]
    refine Finset.sum_congr rfl fun p hp => ?_
    symm
    rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      diagEval_canonBidet hBn hBm (hB_le p hp), MvPolynomial.C_mul_monomial, mul_one]
  rcases hB_ne with ⟨p₀, hp₀⟩
  have hcoeff0 := congrArg
    (fun q : MvPolynomial (Fin B) R => q.coeff (conjVec B (tabShape p₀.1.1))) hdiag_eq
  simp only [MvPolynomial.coeff_sum] at hcoeff0
  rw [Finset.sum_eq_single p₀] at hcoeff0
  · simp only [MvPolynomial.coeff_monomial, ↓reduceIte] at hcoeff0
    have hu1 : IsUnit (((compositeSign p₀.1.2 : ℤ) : R)) :=
      (compositeSign p₀.1.2).isUnit.map (Int.castRingHom R)
    have hu2 : IsUnit (((compositeSign p₀.1.1 : ℤ) : R)) :=
      (compositeSign p₀.1.1).isUnit.map (Int.castRingHom R)
    have hc0 : c p₀ = 0 :=
      (hu1.mul hu2).mul_right_eq_zero.1 (by simpa [β, mul_assoc] using hcoeff0)
    have hp₀_lo := (Finset.mem_filter.1 (Finset.mem_filter.1 hp₀).1).1
    exact (Finsupp.mem_support_iff.1 (Finset.mem_filter.1 hp₀_lo).1) hc0
  · intro p hp hne
    rw [MvPolynomial.coeff_monomial]
    have hncv : conjVec B (tabShape p.1.1) ≠ conjVec B (tabShape p₀.1.1) := fun hcv =>
      hne (hshape_inj hp hp₀
        (conjVec_injective p.2.2.1.1 p₀.2.2.1.1 (hB_le p hp) (hB_le p₀ hp₀) hcv))
    simp [hncv]
  · intro h; exact absurd hp₀ h

end DeterminantalIdeal

end Papers.arxiv_2112_00792
