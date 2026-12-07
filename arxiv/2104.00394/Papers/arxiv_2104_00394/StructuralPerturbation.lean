module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Usman A.
   Khan, Mohammad Pirani, Themistoklis Charalambous, "Consensus-Based Distributed Estimation in
   the Presence of Heterogeneous, Time-Invariant Delays", arXiv:2104.00394 (v2),
   https://arxiv.org/abs/2104.00394. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_00394.DistributedEstimator

import PaperLib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Perturbation Construction and Unconditional Digraph Structural Observability

This module proves the core existence theorem underlying Lemma 1 and
Section III.D item 2 of `arXiv:2104.00394v2`: for any strongly connected self-damped digraph `D`
on `Fin N`, invertible plant matrix `A`, and observable multi-sensor pair `(A, C)`, there exists
an entrywise nonnegative structured matrix `W ∈ structuredMatrices D ℝ` such that
`(W ⊗ₖ A, obsDiagGram C)` is observable (`exists_structuredMatrices_isObservable`).

The proof constructs an explicit arc-supported perturbation `W(δ)` around exponentially separated
positive diagonal weights `d_m = R^{m+1}` with binary-encoded off-diagonal exponents
`δ^{2^{enc(i,j)}}`. Root continuity clusters the eigenvalues of `W(δ)` near `d_m` (forcing
pairwise coprime scaled plant characteristic polynomials), while Cramér's rule and uniqueness of
sums of distinct powers of `2` along simple directed paths force every eigenvector entry to be
nonzero for small `δ > 0`.

## Main declarations

* `Papers.arxiv_2104_00394.exists_structuredMatrices_isObservable`

## Source correspondence

Corresponds to `dist_delay12.tex` (`arXiv:2104.00394v2`),
Section III, Lemma 1 and Section III.D, item 2.
-/

@[expose] public section

open Filter Polynomial
open scoped Kronecker Matrix NNReal ENNReal Topology

namespace Papers.arxiv_2104_00394

/-! ### 1. Private Kronecker Eigenbasis Observability Criterion -/

section EigenbasisHelper

private lemma map_ofRealHom_mulVec_re {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (x : ι → ℂ)
    (r : κ) : (((B.map Complex.ofRealHom) *ᵥ x) r).re = (B *ᵥ fun i ↦ (x i).re) r := by
  simp [Matrix.mulVec, dotProduct, Complex.re_sum]

private lemma map_ofRealHom_mulVec_im {ι κ : Type*} [Fintype ι] (B : Matrix κ ι ℝ) (x : ι → ℂ)
    (r : κ) : (((B.map Complex.ofRealHom) *ᵥ x) r).im = (B *ᵥ fun i ↦ (x i).im) r := by
  simp [Matrix.mulVec, dotProduct, Complex.im_sum]

private lemma isObservable_map_ofRealHom_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (G : Matrix κ ι ℝ) :
    Matrix.IsObservable (M.map Complex.ofRealHom) (G.map Complex.ofRealHom) ↔
      Matrix.IsObservable M G := by
  simp only [Matrix.isObservable_iff_forall_eq_zero]
  have hpow : ∀ k : ℕ, G.map Complex.ofRealHom * (M.map Complex.ofRealHom) ^ k =
      (G * M ^ k).map Complex.ofRealHom := fun k ↦ by
    have hm : (M.map Complex.ofRealHom) ^ k = (M ^ k).map Complex.ofRealHom :=
      (map_pow (RingHom.mapMatrix Complex.ofRealHom) M k).symm
    rw [hm]
    ext r j
    simp [Matrix.mul_apply]
  refine ⟨fun hℂ x hx ↦ ?_, fun hℝ x hx ↦ ?_⟩
  · have hxℂ : (fun i ↦ (x i : ℂ)) = 0 := by
      refine hℂ _ fun k ↦ ?_
      rw [hpow k]
      ext r
      apply Complex.ext
      · rw [map_ofRealHom_mulVec_re, Pi.zero_apply, Complex.zero_re]
        exact congrFun (hx k) r
      · rw [map_ofRealHom_mulVec_im, Pi.zero_apply, Complex.zero_im]
        simp [Matrix.mulVec]
    ext i
    simpa using congrFun hxℂ i
  · have hre : (fun i ↦ (x i).re) = 0 := by
      refine hℝ _ fun k ↦ ?_
      ext r
      have hk := congrFun (hx k) r
      rw [hpow k] at hk
      rw [← map_ofRealHom_mulVec_re, hk]
      simp
    have him : (fun i ↦ (x i).im) = 0 := by
      refine hℝ _ fun k ↦ ?_
      ext r
      have hk := congrFun (hx k) r
      rw [hpow k] at hk
      rw [← map_ofRealHom_mulVec_im, hk]
      simp
    ext i
    exact Complex.ext (congrFun hre i) (congrFun him i)

private def tensorVec {N n : ℕ} (u : Fin N → ℂ) (v : Fin n → ℂ) : Fin N × Fin n → ℂ :=
  fun p ↦ u p.1 * v p.2

private lemma kronecker_pow_mulVec_tensorVec {N n : ℕ}
    {Pℂ : Matrix (Fin N) (Fin N) ℂ} (Aℂ : Matrix (Fin n) (Fin n) ℂ)
    {u : Fin N → ℂ} {μ : ℂ} (hu : Pℂ *ᵥ u = μ • u) (v : Fin n → ℂ) (k : ℕ) :
    ((Pℂ ⊗ₖ Aℂ) ^ k) *ᵥ tensorVec u v = tensorVec u (((μ • Aℂ) ^ k) *ᵥ v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    change (Pℂ ⊗ₖ Aℂ) *ᵥ (fun ij ↦ u ij.1 * (((μ • Aℂ) ^ k) *ᵥ v) ij.2) = _
    rw [Matrix.kronecker_mulVec_mul, hu]
    ext ⟨i, j⟩
    simp only [tensorVec, Pi.smul_apply, smul_eq_mul, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.smul_mulVec]
    ring

private lemma aeval_kronecker_mulVec_tensorVec {N n : ℕ}
    {Pℂ : Matrix (Fin N) (Fin N) ℂ} (Aℂ : Matrix (Fin n) (Fin n) ℂ)
    {u : Fin N → ℂ} {μ : ℂ} (hu : Pℂ *ᵥ u = μ • u) (v : Fin n → ℂ) (q : ℂ[X]) :
    (Polynomial.aeval (Pℂ ⊗ₖ Aℂ) q) *ᵥ tensorVec u v =
      tensorVec u ((Polynomial.aeval (μ • Aℂ) q) *ᵥ v) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum,
    Polynomial.sum_def, Polynomial.sum_def, Matrix.sum_mulVec, Matrix.sum_mulVec]
  ext ⟨i, j⟩
  simp only [tensorVec, Finset.sum_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := congrFun (kronecker_pow_mulVec_tensorVec Aℂ hu v k) (i, j)
  dsimp only [tensorVec] at hk
  rw [hk]
  ring

private lemma aeval_mem_unobservableSubmodule {ι κ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι R) (G : Matrix κ ι R) (q : R[X])
    {x : ι → R} (hx : x ∈ Matrix.unobservableSubmodule M G) :
    (Polynomial.aeval M q) *ᵥ x ∈ Matrix.unobservableSubmodule M G := by
  have hpow : ∀ k : ℕ, (M ^ k) *ᵥ x ∈ Matrix.unobservableSubmodule M G := fun k ↦ by
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact Matrix.map_mulVecLin_unobservableSubmodule_le M G ⟨(M ^ k) *ᵥ x, ih, rfl⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Matrix.sum_mulVec]
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ (q.coeff k) (hpow k)

private theorem isObservable_kronecker_obsDiagGram_of_eigenbasis {N n : ℕ}
    {P : Matrix (Fin N) (Fin N) ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    {C : Matrix (Fin N) (Fin n) ℝ} (hAC : Matrix.IsObservable A C)
    (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)) (lam : Fin N → ℂ)
    (heig : ∀ m : Fin N, (P.map Complex.ofRealHom) *ᵥ b m = lam m • b m)
    (hlam : ∀ m : Fin N, lam m ≠ 0) (hb : ∀ (m : Fin N) (i : Fin N), b m i ≠ 0)
    (hcop : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ →
      IsCoprime ((lam m₁) • (A.map Complex.ofRealHom)).charpoly
        ((lam m₂) • (A.map Complex.ofRealHom)).charpoly) :
    Matrix.IsObservable (P ⊗ₖ A) (obsDiagGram C) := by
  rw [isObservable_obsDiagGram_iff, ← isObservable_map_ofRealHom_iff]
  let Pℂ := P.map Complex.ofRealHom
  let Aℂ := A.map Complex.ofRealHom
  let Cℂ := C.map Complex.ofRealHom
  let Dℂ := (obsDiagMatrix C).map Complex.ofRealHom
  have hk_map : (P ⊗ₖ A).map Complex.ofRealHom = Pℂ ⊗ₖ Aℂ := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp [Pℂ, Aℂ]
  have hACℂ : Matrix.IsObservable Aℂ Cℂ := (isObservable_map_ofRealHom_iff A C).mpr hAC
  rw [hk_map, Matrix.isObservable_iff, Submodule.eq_bot_iff]
  intro x hx
  let y : Fin N → Fin n → ℂ := fun m j ↦ b.repr (fun i ↦ x (i, j)) m
  have hx_eq : x = ∑ m : Fin N, tensorVec (b m) (y m) := by
    ext ⟨i, j⟩
    have hsum := congrFun (b.sum_repr (fun i' ↦ x (i', j))) i
    simpa [tensorVec, y, Finset.sum_apply, mul_comm] using hsum.symm
  have hy_zero : ∀ m₀ : Fin N, y m₀ = 0 := fun m₀ ↦ by
    let p : Fin N → ℂ[X] := fun m ↦ (lam m • Aℂ).charpoly
    let Q : ℂ[X] := ∏ m ∈ Finset.univ.erase m₀, p m
    obtain ⟨u, w, huw⟩ : IsCoprime (p m₀) Q :=
      IsCoprime.prod_right fun m hm ↦ hcop m₀ m (Finset.ne_of_mem_erase hm).symm
    let q : ℂ[X] := w * Q
    have hqx : (Polynomial.aeval (Pℂ ⊗ₖ Aℂ) q) *ᵥ x = tensorVec (b m₀) (y m₀) := by
      have hlin : (Polynomial.aeval (Pℂ ⊗ₖ Aℂ) q) *ᵥ x =
          ∑ m : Fin N, (Polynomial.aeval (Pℂ ⊗ₖ Aℂ) q) *ᵥ tensorVec (b m) (y m) := by
        rw [hx_eq]
        exact map_sum (Polynomial.aeval (Pℂ ⊗ₖ Aℂ) q).mulVecLin _ _
      rw [hlin, Finset.sum_eq_single m₀]
      · rw [aeval_kronecker_mulVec_tensorVec Aℂ (heig m₀)]
        have hq_eq : q = 1 - u * p m₀ := eq_sub_of_add_eq' huw
        rw [hq_eq, map_sub, map_one, map_mul, Matrix.aeval_self_charpoly (lam m₀ • Aℂ),
          mul_zero, sub_zero, Matrix.one_mulVec]
      · intro m _ hm
        rw [aeval_kronecker_mulVec_tensorVec Aℂ (heig m)]
        obtain ⟨r_poly, hr_eq⟩ := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p
          (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)) w
        change tensorVec (b m) ((Polynomial.aeval (lam m • Aℂ) (w * Q)) *ᵥ y m) = 0
        rw [hr_eq, map_mul, Matrix.aeval_self_charpoly (lam m • Aℂ), zero_mul,
          Matrix.zero_mulVec]
        ext ⟨i, j⟩
        simp [tensorVec]
      · intro hm₀
        exact absurd (Finset.mem_univ m₀) hm₀
    have hmem : tensorVec (b m₀) (y m₀) ∈ Matrix.unobservableSubmodule (Pℂ ⊗ₖ Aℂ) Dℂ := by
      rw [← hqx]
      exact aeval_mem_unobservableSubmodule (Pℂ ⊗ₖ Aℂ) Dℂ q hx
    refine (Matrix.isObservable_iff_forall_eq_zero.mp hACℂ) (y m₀) fun k ↦ ?_
    have hk0 := (Matrix.mem_unobservableSubmodule_iff.mp hmem) k
    rw [← Matrix.mulVec_mulVec, kronecker_pow_mulVec_tensorVec Aℂ (heig m₀), smul_pow,
      Matrix.smul_mulVec] at hk0
    ext i
    have hentry := congrFun hk0 (i, 0)
    have hD_map : Dℂ = blockDiagMatrix fun i' ↦ (sensorRow C i').map Complex.ofRealHom := by
      dsimp only [Dℂ]
      rw [obsDiagMatrix_def, blockDiagMatrix_map _ _ (map_zero _)]
    rw [hD_map, blockDiagMatrix_mulVec] at hentry
    have hprod_zero : (lam m₀ ^ k * b m₀ i) * ((Cℂ * Aℂ ^ k) *ᵥ y m₀) i = 0 := by
      simp only [tensorVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.map_apply, sensorRow_apply, Complex.ofRealHom_eq_coe, Cℂ, Aℂ, Matrix.mul_apply,
        Finset.sum_mul, Finset.mul_sum] at hentry ⊢
      rw [Finset.sum_comm]
      convert hentry using 1
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    exact (mul_eq_zero.mp hprod_zero).resolve_left
      (mul_ne_zero (pow_ne_zero k (hlam m₀)) (hb m₀ i))
  rw [hx_eq]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  ext ⟨i, j⟩
  simp [tensorVec, hy_zero m]

end EigenbasisHelper

/-! ### 2. Perturbation Construction and Cramér Minor Asymptotics on Digraphs -/

section PerturbationConstruction

private lemma sum_two_pow_lt {M : ℕ} (S : Finset (Fin M)) :
    (∑ x ∈ S, 2 ^ x.val) < 2 ^ M := by
  have hrange : ∀ k : ℕ, (∑ x ∈ Finset.range k, 2 ^ x) < 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc (∑ x ∈ Finset.range m, 2 ^ x) + 2 ^ m
          < 2 ^ m + 2 ^ m := Nat.add_lt_add_right ih (2 ^ m)
        _ = 2 ^ (m + 1) := by ring
  have hsub : (∑ x ∈ S, 2 ^ x.val) ≤ ∑ x : Fin M, 2 ^ x.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ S)
  refine lt_of_le_of_lt hsub ?_
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ 2 ^ k)]
  exact hrange M

private lemma sum_two_pow_inj : ∀ {M : ℕ} {S₁ S₂ : Finset (Fin M)},
    (∑ x ∈ S₁, 2 ^ x.val) = (∑ x ∈ S₂, 2 ^ x.val) → S₁ = S₂
  | 0, S₁, S₂, _ => Subsingleton.elim S₁ S₂
  | m + 1, S₁, S₂, hsum => by
    let last : Fin (m + 1) := Fin.last m
    let proj (S : Finset (Fin (m + 1))) : Finset (Fin m) :=
      Finset.univ.filter fun i : Fin m ↦ i.castSucc ∈ S
    have hsplit : ∀ S : Finset (Fin (m + 1)),
        (∑ x ∈ S, 2 ^ x.val) =
          (if last ∈ S then 2 ^ m else 0) + ∑ i ∈ proj S, 2 ^ i.val := by
      intro S
      have hmap : (∑ i ∈ proj S, 2 ^ i.val) = ∑ x ∈ S.erase last, 2 ^ x.val := by
        refine Finset.sum_bij (fun i _ ↦ i.castSucc) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi
          exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hi.2⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.castSucc_inj.mp heq
        · intro x hx
          obtain ⟨hx_ne, hx_mem⟩ := Finset.mem_erase.mp hx
          obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hx_ne
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx_mem⟩, rfl⟩
        · intro _ _
          rfl
      rw [hmap]
      by_cases hmem : last ∈ S
      · simp only [hmem, ↓reduceIte]
        have hins := Finset.add_sum_erase S (fun x : Fin (m + 1) ↦ 2 ^ x.val) hmem
        simpa [last] using hins.symm
      · simp [hmem]
    have hlt₁ : (∑ i ∈ proj S₁, 2 ^ i.val) < 2 ^ m := sum_two_pow_lt (proj S₁)
    have hlt₂ : (∑ i ∈ proj S₂, 2 ^ i.val) < 2 ^ m := sum_two_pow_lt (proj S₂)
    have hlast_iff : last ∈ S₁ ↔ last ∈ S₂ := by
      rw [hsplit S₁, hsplit S₂] at hsum
      by_cases h1 : last ∈ S₁
      · by_cases h2 : last ∈ S₂
        · exact ⟨fun _ ↦ h2, fun _ ↦ h1⟩
        · simp only [h1, h2, ↓reduceIte, zero_add] at hsum
          omega
      · by_cases h2 : last ∈ S₂
        · simp only [h1, h2, ↓reduceIte, zero_add] at hsum
          omega
        · exact ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩
    have hproj_sum : (∑ i ∈ proj S₁, 2 ^ i.val) = ∑ i ∈ proj S₂, 2 ^ i.val := by
      rw [hsplit S₁, hsplit S₂] at hsum
      by_cases h1 : last ∈ S₁
      · have h2 : last ∈ S₂ := hlast_iff.mp h1
        simp only [h1, h2, ↓reduceIte] at hsum
        omega
      · have h2 : last ∉ S₂ := fun h ↦ h1 (hlast_iff.mpr h)
        simp only [h1, h2, ↓reduceIte, zero_add] at hsum
        exact hsum
    have hproj_eq : proj S₁ = proj S₂ := sum_two_pow_inj hproj_sum
    ext x
    rcases Fin.eq_castSucc_or_eq_last x with ⟨i, rfl⟩ | rfl
    · have hi := Finset.ext_iff.mp hproj_eq i
      simpa [proj] using hi
    · exact hlast_iff

private lemma exists_nodup_directed_path {V : Type*} {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.head? = some u ∧ l.getLast? = some v ∧
      l.IsChain R := by
  classical
  induction h with
  | refl =>
    exact ⟨[u], List.cons_ne_nil u [], List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, hl_ne, hl_nodup, hl_head, hl_last, hl_chain⟩ := ih
    by_cases hc : c ∈ l
    · let k := l.idxOf c
      have hk_lt : k < l.length := List.idxOf_lt_length_iff.mpr hc
      let l' := l.take (k + 1)
      have hl'_ne : l' ≠ [] := by simp [l', hl_ne]
      have hl'_nodup : l'.Nodup := hl_nodup.take
      have hl'_head : l'.head? = some u := by
        rcases l with _ | ⟨hd, tl⟩
        · exact absurd rfl hl_ne
        · simpa [l'] using hl_head
      have hl'_last : l'.getLast? = some c := by
        have hlen : k + 1 ≤ l.length := Nat.succ_le_of_lt hk_lt
        rw [List.getLast?_eq_getElem?, List.length_take_of_le hlen, Nat.add_sub_cancel,
          List.getElem?_take_of_lt (Nat.lt_succ_self k), List.getElem?_eq_getElem hk_lt]
        exact congrArg some (List.getElem_idxOf hk_lt)
      have hl'_chain : l'.IsChain R := hl_chain.take (k + 1)
      exact ⟨l', hl'_ne, hl'_nodup, hl'_head, hl'_last, hl'_chain⟩
    · refine ⟨l ++ [c], by simp, ?_, ?_, by simp, ?_⟩
      · exact List.Nodup.append hl_nodup (List.nodup_singleton c)
          fun x hx hxc ↦ hc (List.mem_singleton.mp hxc ▸ hx)
      · rcases l with _ | ⟨hd, tl⟩
        · exact absurd rfl hl_ne
        · simpa using hl_head
      · refine List.IsChain.append hl_chain (List.isChain_singleton c) ?_
        intro x hx y hy
        rw [hl_last, Option.mem_def, Option.some.injEq] at hx
        rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
        subst hx
        subst hy
        exact hbc

private lemma isCoprime_of_no_common_root {p q : ℂ[X]}
    (hno : ∀ z : ℂ, ¬ (p.IsRoot z ∧ q.IsRoot z)) : IsCoprime p q := by
  classical
  rw [← EuclideanDomain.gcd_isUnit_iff]
  by_contra hnu
  have hgcd_dvd_p : EuclideanDomain.gcd p q ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hgcd_dvd_q : EuclideanDomain.gcd p q ∣ q := EuclideanDomain.gcd_dvd_right p q
  have hdeg_ne : (EuclideanDomain.gcd p q).degree ≠ 0 :=
    mt Polynomial.isUnit_iff_degree_eq_zero.mpr hnu
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd p q) hdeg_ne
  obtain ⟨r₁, hr₁⟩ := hgcd_dvd_p
  obtain ⟨r₂, hr₂⟩ := hgcd_dvd_q
  have hpz : p.IsRoot z := by
    rw [Polynomial.IsRoot, hr₁, Polynomial.eval_mul, hz.eq_zero, zero_mul]
  have hqz : q.IsRoot z := by
    rw [Polynomial.IsRoot, hr₂, Polynomial.eval_mul, hz.eq_zero, zero_mul]
  exact hno z ⟨hpz, hqz⟩

private lemma isRoot_charpoly_smul_iff {n : ℕ} (Aℂ : Matrix (Fin n) (Fin n) ℂ)
    {c z : ℂ} (hc : c ≠ 0) :
    (c • Aℂ).charpoly.IsRoot z ↔ Aℂ.charpoly.IsRoot (c⁻¹ * z) := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, ← Matrix.mem_spectrum_iff_isRoot_charpoly,
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul, Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  refine ⟨fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, ?_⟩, fun ⟨v, hv, heq⟩ ↦ ⟨v, hv, ?_⟩⟩
  · have h1 := congrArg (c⁻¹ • ·) heq
    rw [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul, smul_smul] at h1
    exact h1
  · have h1 := congrArg (c • ·) heq
    rw [← Matrix.smul_mulVec, smul_smul, mul_inv_cancel_left₀ hc] at h1
    exact h1

private noncomputable def arcExp {N : ℕ} (i j : Fin N) : ℕ :=
  2 ^ (finProdFinEquiv (i, j)).val

private lemma one_le_arcExp {N : ℕ} (i j : Fin N) : 1 ≤ arcExp i j :=
  Nat.one_le_pow _ 2 (by decide)

private noncomputable def perturbedStructuredMatrix {N : ℕ} (D : Digraph (Fin N))
    (d : Fin N → ℝ) (δ : ℝ) : Matrix (Fin N) (Fin N) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i = j then d i else if D.Adj j i then δ ^ arcExp i j else 0

private lemma perturbedStructuredMatrix_apply {N : ℕ} (D : Digraph (Fin N)) [DecidableRel D.Adj]
    (d : Fin N → ℝ) (δ : ℝ) (i j : Fin N) :
    perturbedStructuredMatrix D d δ i j =
      if i = j then d i else if D.Adj j i then δ ^ arcExp i j else 0 := by
  dsimp [perturbedStructuredMatrix]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]
    by_cases hadj : D.Adj j i
    · simp [hadj]
    · simp [hadj]

private lemma perturbedStructuredMatrix_mem_structuredMatrices {N : ℕ} (D : Digraph (Fin N))
    (hSelf : ∀ i : Fin N, D.Adj i i) {d : Fin N → ℝ} (hd : ∀ i : Fin N, 0 < d i)
    {δ : ℝ} (hδ : 0 < δ) :
    perturbedStructuredMatrix D d δ ∈ structuredMatrices D ℝ ∧
      ∀ i j : Fin N, 0 ≤ perturbedStructuredMatrix D d δ i j := by
  classical
  refine ⟨(mem_structuredMatrices_iff D).mpr fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [perturbedStructuredMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [(hd i).ne', hSelf i]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : D.Adj j i
      · simp [hadj, (pow_pos hδ _).ne']
      · simp [hadj]
  · rw [perturbedStructuredMatrix_apply]
    by_cases hij : i = j
    · subst hij
      simp [(hd i).le]
    · simp only [hij, ↓reduceIte]
      by_cases hadj : D.Adj j i
      · simp [hadj, (pow_pos hδ _).le]
      · simp [hadj]

private lemma tendsto_perturbedStructuredMatrix_ofReal {N : ℕ} (D : Digraph (Fin N))
    (d : Fin N → ℝ) :
    Tendsto (fun δ : ℝ ↦ (perturbedStructuredMatrix D d δ).map Complex.ofRealHom)
      (𝓝 (0 : ℝ)) (𝓝 (Matrix.diagonal fun m : Fin N ↦ (d m : ℂ))) := by
  classical
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  by_cases hij : i = j
  · subst hij
    refine tendsto_const_nhds.congr fun δ ↦ ?_
    simp [perturbedStructuredMatrix_apply]
  · rw [Matrix.diagonal_apply_ne _ hij]
    by_cases hadj : D.Adj j i
    · have hexp : arcExp i j ≠ 0 := Nat.pos_iff_ne_zero.mp (one_le_arcExp i j)
      have hp : Tendsto (fun δ : ℝ ↦ (δ : ℂ) ^ arcExp i j) (𝓝 0) (𝓝 0) := by
        simpa [zero_pow hexp] using (Complex.continuous_ofReal.tendsto 0).pow (arcExp i j)
      refine hp.congr fun δ ↦ ?_
      simp [perturbedStructuredMatrix_apply, hij, hadj]
    · refine tendsto_const_nhds.congr fun δ ↦ ?_
      simp [perturbedStructuredMatrix_apply, hij, hadj]

private lemma count_roots_diagonal_eq_one {N : ℕ} {d : Fin N → ℝ}
    (hd_inj : Function.Injective d) (m : Fin N) :
    (Matrix.diagonal fun k : Fin N ↦ (d k : ℂ)).charpoly.roots.count (d m : ℂ) = 1 := by
  classical
  rw [Matrix.charpoly_diagonal]
  have hne : (∏ k : Fin N, (Polynomial.X - Polynomial.C (d k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (d k : ℂ)
  rw [Polynomial.roots_prod (fun k : Fin N ↦ Polynomial.X - Polynomial.C (d k : ℂ))
    Finset.univ hne, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
  rw [Finset.sum_eq_single m]
  · rw [Polynomial.roots_X_sub_C, Multiset.count_singleton_self]
  · intro k _ hkm
    have hne_c : (d m : ℂ) ≠ (d k : ℂ) :=
      fun hc ↦ hkm (hd_inj (Complex.ofReal_injective hc)).symm
    rw [Polynomial.roots_X_sub_C, Multiset.count_singleton]
    simp [hne_c]
  · intro hm
    exact absurd (Finset.mem_univ m) hm

private lemma disjoint_balls_of_sep {N : ℕ} {d : Fin N → ℝ}
    (hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → 1 < |d m₁ - d m₂|)
    {r : ℝ} (hr_le : r ≤ 1 / 2) {m₁ m₂ : Fin N} (hne : m₁ ≠ m₂) :
    Disjoint (Metric.ball (d m₁ : ℂ) r) (Metric.ball (d m₂ : ℂ) r) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [Metric.mem_ball, dist_eq_norm] at hz₁ hz₂
  have htri : ‖(d m₁ : ℂ) - (d m₂ : ℂ)‖ ≤ ‖(d m₁ : ℂ) - z‖ + ‖z - (d m₂ : ℂ)‖ := by
    simpa using norm_sub_le_norm_sub_add_norm_sub (d m₁ : ℂ) z (d m₂ : ℂ)
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev (d m₁ : ℂ) z] at htri
  have h1 := hsep m₁ m₂ hne
  linarith

private lemma eventually_exists_unique_root_in_ball {N : ℕ} (D : Digraph (Fin N))
    {d : Fin N → ℝ} (hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → 1 < |d m₁ - d m₂|)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 1 / 2) :
    ∀ᶠ δ : ℝ in 𝓝 (0 : ℝ), ∀ m : Fin N,
      ∃ z ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots,
        z ∈ Metric.ball (d m : ℂ) r ∧
        ∀ w ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots,
          w ∈ Metric.ball (d m : ℂ) r → w = z := by
  classical
  have hd_inj : Function.Injective d := by
    intro m₁ m₂ heq
    by_contra hne
    have h1 := hsep m₁ m₂ hne
    rw [heq, sub_self, abs_zero] at h1
    linarith
  let Q : ℂ[X] := (Matrix.diagonal fun k : Fin N ↦ (d k : ℂ)).charpoly
  let P : ℝ → ℂ[X] := fun δ ↦ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly
  have hQ_mon : Q.Monic := Matrix.charpoly_monic _
  have hP_mon : ∀ δ : ℝ, (P δ).Monic := fun _ ↦ Matrix.charpoly_monic _
  have hQ_deg : Q.natDegree = N := by
    dsimp [Q]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hP_deg : ∀ δ : ℝ, (P δ).natDegree = N := fun δ ↦ by
    dsimp [P]
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hcoeff : ∀ k : ℕ, Tendsto (fun δ : ℝ ↦ (P δ).coeff k) (𝓝 0) (𝓝 (Q.coeff k)) :=
    fun k ↦ tendsto_charpoly_coeff' (tendsto_perturbedStructuredMatrix_ofReal D d) k
  have hQ_mem : ∀ ν ∈ Q.roots, ∃ m : Fin N, ν = (d m : ℂ) := by
    intro ν hν
    have hcnt : 0 < Q.roots.count ν := Multiset.count_pos.mpr hν
    by_contra hno
    push Not at hno
    have h0 : Q.roots.count ν = 0 := by
      dsimp [Q]
      rw [Matrix.charpoly_diagonal]
      have hne : (∏ k : Fin N, (Polynomial.X - Polynomial.C (d k : ℂ))) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ Polynomial.X_sub_C_ne_zero (d k : ℂ)
      rw [Polynomial.roots_prod (fun k : Fin N ↦ Polynomial.X - Polynomial.C (d k : ℂ))
        Finset.univ hne, Multiset.count_bind, ← Finset.sum_eq_multiset_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [Polynomial.roots_X_sub_C, Multiset.count_singleton]
      simp [hno k]
    omega
  have hsep_roots : ∀ ν₁ ∈ Q.roots, ∀ ν₂ ∈ Q.roots, ν₁ ≠ ν₂ → 2 * r ≤ ‖ν₁ - ν₂‖ := by
    intro ν₁ hν₁ ν₂ hν₂ hne
    obtain ⟨m₁, rfl⟩ := hQ_mem ν₁ hν₁
    obtain ⟨m₂, rfl⟩ := hQ_mem ν₂ hν₂
    have hm_ne : m₁ ≠ m₂ := fun hm ↦ hne (by rw [hm])
    have h1 := hsep m₁ m₂ hm_ne
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    linarith
  have hall : ∀ᶠ δ : ℝ in 𝓝 0, ∀ m : Fin N,
      Multiset.countP (· ∈ Metric.ball (d m : ℂ) r) (P δ).roots = 1 := by
    rw [eventually_all]
    intro m
    have hm_count : Q.roots.count (d m : ℂ) = 1 := count_roots_diagonal_eq_one hd_inj m
    have hm_mem : (d m : ℂ) ∈ Q.roots := Multiset.count_pos.mp (by omega)
    have hev_m := eventually_countP_roots_mem_ball_eq hP_mon hQ_mon hP_deg hQ_deg hcoeff
      hr_pos hsep_roots (d m : ℂ) hm_mem
    filter_upwards [hev_m] with δ hδ
    exact hδ.trans hm_count
  filter_upwards [hall] with δ hδ m
  let fm := (P δ).roots.filter (· ∈ Metric.ball (d m : ℂ) r)
  have hcard : Multiset.card fm = 1 := by
    simpa [fm, Multiset.countP_eq_card_filter] using hδ m
  obtain ⟨z, hz_eq⟩ := Multiset.card_eq_one.mp hcard
  have hz_mem_fm : z ∈ fm := by
    rw [hz_eq]
    exact Multiset.mem_singleton_self z
  obtain ⟨hz_root, hz_ball⟩ := Multiset.mem_filter.mp hz_mem_fm
  refine ⟨z, hz_root, hz_ball, fun w hw_root hw_ball ↦ ?_⟩
  have hw_fm : w ∈ fm := Multiset.mem_filter.mpr ⟨hw_root, hw_ball⟩
  rw [hz_eq] at hw_fm
  exact Multiset.mem_singleton.mp hw_fm

private lemma eventually_eigenvector_entry_ne_zero {N : ℕ} (D : Digraph (Fin N))
    (hSC : ∀ u v : Fin N, Relation.ReflTransGen D.Adj u v)
    {d : Fin N → ℝ} (hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → 1 < |d m₁ - d m₂|)
    {lam : ℝ → Fin N → ℂ}
    (hlam_lim : ∀ m : Fin N, Tendsto (fun δ : ℝ ↦ lam δ m) (𝓝[>] 0) (𝓝 (d m : ℂ)))
    (m i : Fin N) :
    ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      ∀ v : Fin N → ℂ, v ≠ 0 →
        ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom) *ᵥ v = lam δ m • v →
          v i ≠ 0 := by
  classical
  let Wℂ (δ : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
    (perturbedStructuredMatrix D d δ).map Complex.ofRealHom
  let J := {r : Fin N // r ≠ m}
  let M_sub (δ : ℝ) : Matrix J J ℂ :=
    (lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ).submatrix Subtype.val Subtype.val
  let M_lim : Matrix J J ℂ := Matrix.diagonal fun r : J ↦ ((d m : ℂ) - (d r.1 : ℂ))
  have hM_lim_tend : Tendsto M_sub (𝓝[>] 0) (𝓝 M_lim) := by
    refine tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun s ↦ ?_
    have hW_rs : Tendsto (fun δ : ℝ ↦ Wℂ δ r.1 s.1) (𝓝[>] 0)
        (𝓝 ((Matrix.diagonal fun k : Fin N ↦ (d k : ℂ)) r.1 s.1)) :=
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp
        (tendsto_perturbedStructuredMatrix_ofReal D d)) r.1)) s.1).mono_left nhdsWithin_le_nhds
    by_cases hrs : r = s
    · subst hrs
      simpa [M_sub, M_lim] using (hlam_lim m).sub hW_rs
    · have hrs_val : r.1 ≠ s.1 := fun heq ↦ hrs (Subtype.ext heq)
      simpa [M_sub, M_lim, hrs, hrs_val] using hW_rs.neg
  have hM_lim_det : M_lim.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr ?_
    intro hc
    have hd_eq : d m = d r.1 := Complex.ofReal_injective hc
    have h1 := hsep m r.1 r.2.symm
    rw [hd_eq, sub_self, abs_zero] at h1
    linarith
  have hev_det : ∀ᶠ δ : ℝ in 𝓝[>] 0, (M_sub δ).det ≠ 0 :=
    ((Continuous.matrix_det continuous_id).tendsto M_lim |>.comp hM_lim_tend).eventually_ne
      hM_lim_det
  have hvm_ne : ∀ δ : ℝ, (M_sub δ).det ≠ 0 →
      ∀ v : Fin N → ℂ, v ≠ 0 → Wℂ δ *ᵥ v = lam δ m • v → v m ≠ 0 := by
    intro δ hdet v hv_ne heig hvm0
    have hker : M_sub δ *ᵥ (fun s : J ↦ v s.1) = 0 := by
      ext r
      simp only [Pi.zero_apply]
      have hr0 : ((lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) *ᵥ v) r.1 = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self, Pi.zero_apply]
      rw [← hr0]
      simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ (lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) r.1 j * v j)
        (Finset.mem_univ m)
      rw [← hsplit, hvm0, mul_zero, zero_add]
      refine Finset.sum_bij (fun (s : J) _ ↦ s.1)
        (fun s _ ↦ Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ s.1⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hadj := congrArg ((M_sub δ).adjugate *ᵥ ·) hker
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at hadj
    have hu0 : (fun s : J ↦ v s.1) = 0 := (smul_eq_zero.mp hadj).resolve_left hdet
    apply hv_ne
    ext j
    by_cases hjm : j = m
    · subst hjm
      exact hvm0
    · exact congrFun hu0 ⟨j, hjm⟩
  by_cases him : i = m
  · subst him
    filter_upwards [hev_det] with δ hdet v hv_ne heig
    exact hvm_ne δ hdet v hv_ne heig
  · let iJ : J := ⟨i, him⟩
    let col_m (δ : ℝ) : J → ℂ := fun r ↦ Wℂ δ r.1 m
    let N_mat (δ : ℝ) : Matrix J J ℂ := (M_sub δ).updateCol iJ (col_m δ)
    let activeSet (σ : Equiv.Perm J) : Finset J :=
      Finset.univ.filter fun r : J ↦ r = iJ ∨ σ r ≠ r
    let colVertex (r : J) : Fin N := if r = iJ then m else r.1
    have hcolVertex_inj : Function.Injective colVertex := by
      intro r₁ r₂ heq
      dsimp [colVertex] at heq
      by_cases h1 : r₁ = iJ
      · by_cases h2 : r₂ = iJ
        · exact h1.trans h2.symm
        · simp only [h1, h2, ↓reduceIte] at heq
          exact absurd heq.symm r₂.2
      · by_cases h2 : r₂ = iJ
        · simp only [h1, h2, ↓reduceIte] at heq
          exact absurd heq r₁.2
        · simp only [h1, h2, ↓reduceIte] at heq
          exact Subtype.ext heq
    let ValidPerm (σ : Equiv.Perm J) : Prop :=
      ∀ r ∈ activeSet σ, D.Adj (colVertex r) (σ r).1
    let permExp (σ : Equiv.Perm J) : ℕ :=
      ∑ r ∈ activeSet σ, arcExp (σ r).1 (colVertex r)
    let permCoeff (σ : Equiv.Perm J) (δ : ℝ) : ℂ :=
      Equiv.Perm.sign σ •
        ((∏ r ∈ activeSet σ, if r = iJ then (1 : ℂ) else -1) *
          (∏ r ∈ Finset.univ \ activeSet σ, (lam δ m - (d r.1 : ℂ))))
    let permLim (σ : Equiv.Perm J) : ℂ :=
      Equiv.Perm.sign σ •
        ((∏ r ∈ activeSet σ, if r = iJ then (1 : ℂ) else -1) *
          (∏ r ∈ Finset.univ \ activeSet σ, ((d m : ℂ) - (d r.1 : ℂ))))
    have hentry : ∀ (δ : ℝ) (σ : Equiv.Perm J) (r : J),
        N_mat δ (σ r) r =
          if r ∈ activeSet σ then
            if D.Adj (colVertex r) (σ r).1 then
              (if r = iJ then (1 : ℂ) else -1) * (δ : ℂ) ^ arcExp (σ r).1 (colVertex r)
            else 0
          else lam δ m - (d r.1 : ℂ) := by
      intro δ σ r
      by_cases hr_i : r = iJ
      · subst hr_i
        have hmem : iJ ∈ activeSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        have hne_m : (σ iJ).1 ≠ m := (σ iJ).2
        simp only [N_mat, Matrix.updateCol_self, col_m, Wℂ, Matrix.map_apply,
          Complex.ofRealHom_eq_coe, perturbedStructuredMatrix_apply, hne_m, ↓reduceIte, hmem,
          colVertex]
        by_cases hadj : D.Adj m (σ iJ).1
        · simp [hadj]
        · simp [hadj]
      · by_cases hsr : σ r = r
        · have hnmem : r ∉ activeSet σ := by simp [activeSet, hr_i, hsr]
          simp [N_mat, hr_i, hsr, hnmem, M_sub, Wℂ, perturbedStructuredMatrix_apply]
        · have hmem : r ∈ activeSet σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr hsr⟩
          have hsr_val : (σ r).1 ≠ r.1 := fun heq ↦ hsr (Subtype.ext heq)
          simp only [N_mat, Matrix.updateCol_ne hr_i, hmem, ↓reduceIte, hr_i, colVertex, M_sub,
            Matrix.submatrix_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hsr_val,
            smul_zero, zero_sub, Wℂ, Matrix.map_apply, Complex.ofRealHom_eq_coe,
            perturbedStructuredMatrix_apply]
          by_cases hadj : D.Adj r.1 (σ r).1
          · simp [hadj]
          · simp [hadj]
    have hterm : ∀ (δ : ℝ) (σ : Equiv.Perm J),
        Equiv.Perm.sign σ • (∏ r : J, N_mat δ (σ r) r) =
          if ValidPerm σ then permCoeff σ δ * (δ : ℂ) ^ permExp σ else 0 := by
      intro δ σ
      by_cases hval : ValidPerm σ
      · simp only [hval, ↓reduceIte]
        have hpart : (∏ r : J, N_mat δ (σ r) r) =
            (∏ r ∈ activeSet σ, N_mat δ (σ r) r) *
              (∏ r ∈ Finset.univ \ activeSet σ, N_mat δ (σ r) r) := by
          rw [← Finset.prod_union (Finset.disjoint_sdiff)]
          congr 1
          ext r
          simp
        rw [hpart]
        have hact : (∏ r ∈ activeSet σ, N_mat δ (σ r) r) =
            (∏ r ∈ activeSet σ, if r = iJ then (1 : ℂ) else -1) * (δ : ℂ) ^ permExp σ := by
          calc (∏ r ∈ activeSet σ, N_mat δ (σ r) r)
              = ∏ r ∈ activeSet σ,
                  ((if r = iJ then (1 : ℂ) else -1) *
                    (δ : ℂ) ^ arcExp (σ r).1 (colVertex r)) := by
                refine Finset.prod_congr rfl fun r hr ↦ ?_
                have hadj_r : D.Adj (colVertex r) (σ r).1 := hval r hr
                rw [hentry δ σ r]
                simp [hr, hadj_r]
            _ = (∏ r ∈ activeSet σ, if r = iJ then (1 : ℂ) else -1) *
                  (∏ r ∈ activeSet σ, (δ : ℂ) ^ arcExp (σ r).1 (colVertex r)) :=
                Finset.prod_mul_distrib
            _ = (∏ r ∈ activeSet σ, if r = iJ then (1 : ℂ) else -1) *
                  (δ : ℂ) ^ permExp σ := by
                rw [Finset.prod_pow_eq_pow_sum]
        have hinact : (∏ r ∈ Finset.univ \ activeSet σ, N_mat δ (σ r) r) =
            ∏ r ∈ Finset.univ \ activeSet σ, (lam δ m - (d r.1 : ℂ)) := by
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hnact_r : r ∉ activeSet σ := (Finset.mem_sdiff.mp hr).2
          rw [hentry δ σ r]
          simp [hnact_r]
        rw [hact, hinact]
        dsimp [permCoeff]
        rw [Units.smul_def, Units.smul_def]
        ring
      · simp only [hval, ↓reduceIte]
        dsimp [ValidPerm] at hval
        push Not at hval
        obtain ⟨r₀, hr₀_mem, hr₀_nadj⟩ := hval
        have hprod0 : (∏ r : J, N_mat δ (σ r) r) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
          rw [hentry δ σ r₀]
          simp [hr₀_mem, hr₀_nadj]
        rw [hprod0, smul_zero]
    have hpermExp_inj : Function.Injective permExp := by
      intro σ₁ σ₂ hexp
      let pairFn (σ : Equiv.Perm J) (r : J) : Fin (N * N) :=
        finProdFinEquiv ((σ r).1, colVertex r)
      have hpair_inj : ∀ σ : Equiv.Perm J, Function.Injective (pairFn σ) := by
        intro σ r₁ r₂ heq
        have hp := finProdFinEquiv.injective heq
        exact hcolVertex_inj (Prod.mk.inj hp).2
      have himg_sum : ∀ σ : Equiv.Perm J,
          permExp σ = ∑ x ∈ (activeSet σ).image (pairFn σ), 2 ^ x.val := by
        intro σ
        rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ hpair_inj σ h)]
        rfl
      rw [himg_sum σ₁, himg_sum σ₂] at hexp
      have himg_eq : (activeSet σ₁).image (pairFn σ₁) = (activeSet σ₂).image (pairFn σ₂) :=
        sum_two_pow_inj hexp
      ext r : 1
      by_cases hr_i : r = iJ
      · subst hr_i
        have hm₁ : pairFn σ₁ iJ ∈ (activeSet σ₁).image (pairFn σ₁) :=
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩)
        rw [himg_eq, Finset.mem_image] at hm₁
        obtain ⟨r₂, _, hr₂_eq⟩ := hm₁
        have hp := finProdFinEquiv.injective hr₂_eq
        have hr₂_i : r₂ = iJ := hcolVertex_inj (Prod.mk.inj hp).2
        rw [hr₂_i] at hp
        exact Subtype.ext (Prod.mk.inj hp).1.symm
      · by_cases h1 : σ₁ r = r
        · by_cases h2 : σ₂ r = r
          · rw [h1, h2]
          · have hm₂ : pairFn σ₂ r ∈ (activeSet σ₂).image (pairFn σ₂) :=
              Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h2⟩)
            rw [← himg_eq, Finset.mem_image] at hm₂
            obtain ⟨r₁, hr₁_act, hr₁_eq⟩ := hm₂
            have hp := finProdFinEquiv.injective hr₁_eq
            have hr₁_r : r₁ = r := hcolVertex_inj (Prod.mk.inj hp).2
            rw [hr₁_r] at hr₁_act
            have hnact : r ∉ activeSet σ₁ := by simp [activeSet, hr_i, h1]
            exact absurd hr₁_act hnact
        · have hm₁ : pairFn σ₁ r ∈ (activeSet σ₁).image (pairFn σ₁) :=
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h1⟩)
          rw [himg_eq, Finset.mem_image] at hm₁
          obtain ⟨r₂, _, hr₂_eq⟩ := hm₁
          have hp := finProdFinEquiv.injective hr₂_eq
          have hr₂_r : r₂ = r := hcolVertex_inj (Prod.mk.inj hp).2
          rw [hr₂_r] at hp
          exact Subtype.ext (Prod.mk.inj hp).1.symm
    have hvalid_nonempty : (Finset.univ.filter ValidPerm).Nonempty := by
      obtain ⟨l, hl_ne, hl_nodup, hl_head, hl_last, hl_chain⟩ :=
        exists_nodup_directed_path (hSC m i)
      rcases l with _ | ⟨hd, tl⟩
      · exact absurd rfl hl_ne
      · rw [List.head?_cons, Option.some.injEq] at hl_head
        subst hd
        rcases tl with _ | ⟨u₁, tl'⟩
        · simp only [List.getLast?_singleton, Option.some.injEq] at hl_last
          exact absurd hl_last.symm him
        · let tailList : List (Fin N) := u₁ :: tl'
          have htail_nodup : tailList.Nodup := (List.nodup_cons.mp hl_nodup).2
          have hnot_m : ∀ x ∈ tailList, x ≠ m := by
            intro x hx hxm
            subst hxm
            exact (List.nodup_cons.mp hl_nodup).1 hx
          let u₁J : J := ⟨u₁, hnot_m u₁ List.mem_cons_self⟩
          let restJ : List J :=
            tl'.pmap Subtype.mk fun x hx ↦ hnot_m x (List.mem_cons_of_mem _ hx)
          let jList : List J := u₁J :: restJ
          have hj_eq_pmap : jList = tailList.pmap Subtype.mk hnot_m := rfl
          have hj_len : jList.length = tailList.length := by
            rw [hj_eq_pmap]
            exact List.length_pmap
          have hj_ne : jList ≠ [] := List.cons_ne_nil u₁J restJ
          have hj_get : ∀ (k : ℕ) (hk : k < jList.length),
              (jList[k]'(hk)).1 = tailList[k]'(hj_len ▸ hk) := by
            intro k hk
            simp [hj_eq_pmap]
          have hj_nodup : jList.Nodup := by
            rw [hj_eq_pmap]
            exact htail_nodup.pmap fun _ _ _ _ h ↦ congrArg Subtype.val h
          have hlast_i : tailList.getLast (List.cons_ne_nil u₁ tl') = i := by
            have hgl : (m :: tailList).getLast? = some i := hl_last
            rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil u₁ tl'),
              Option.some.injEq] at hgl
            exact hgl
          have hj_last : jList.getLast hj_ne = iJ := by
            apply Subtype.ext
            rw [List.getLast_eq_getElem hj_ne, hj_get]
            simpa [hj_len, List.getLast_eq_getElem] using hlast_i
          let σ₀ : Equiv.Perm J := jList.formPerm
          refine ⟨σ₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr ↦ ?_⟩⟩
          by_cases hr_i : r = iJ
          · subst hr_i
            have happ : σ₀ iJ = u₁J := by
              dsimp [σ₀, jList]
              rw [← hj_last]
              exact List.formPerm_apply_getLast u₁J restJ
            have hadj₀ : D.Adj m u₁ := (List.isChain_cons_cons.mp hl_chain).1
            simpa [colVertex, happ, u₁J] using hadj₀
          · have hsr : σ₀ r ≠ r := by
              rcases (Finset.mem_filter.mp hr).2 with h_eq | h_ne
              · exact absurd h_eq hr_i
              · exact h_ne
            have hr_mem : r ∈ jList := List.mem_of_formPerm_apply_ne hsr
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr_mem
            have hk_lt_pred : k + 1 < jList.length := by
              by_contra hge
              have hk_eq : k = jList.length - 1 := by omega
              have hlast_eq : jList[k] = iJ := by
                rw [← hj_last, List.getLast_eq_getElem hj_ne]
                congr 1
              exact hr_i hlast_eq
            have happ : σ₀ jList[k] = jList[k + 1] :=
              List.formPerm_apply_lt_getElem jList hj_nodup k hk_lt_pred
            have htail_chain : tailList.IsChain D.Adj := (List.isChain_cons_cons.mp hl_chain).2
            have hadj_k : D.Adj (tailList[k]'(hj_len ▸ hk))
                (tailList[k + 1]'(hj_len ▸ hk_lt_pred)) :=
              List.IsChain.getElem htail_chain k (hj_len ▸ hk_lt_pred)
            rw [← hj_get k hk, ← hj_get (k + 1) hk_lt_pred] at hadj_k
            simpa [colVertex, hr_i, happ] using hadj_k
    obtain ⟨σ_min, hσ_min_mem, hσ_min_le⟩ :=
      Finset.exists_min_image (Finset.univ.filter ValidPerm) permExp hvalid_nonempty
    have hfin_prod : ∀ (S : Finset J) (f : J → ℝ → ℂ) (g : J → ℂ),
        (∀ r ∈ S, Tendsto (f r) (𝓝[>] 0) (𝓝 (g r))) →
        Tendsto (fun δ : ℝ ↦ ∏ r ∈ S, f r δ) (𝓝[>] 0) (𝓝 (∏ r ∈ S, g r)) := by
      intro S f g hfg
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.prod_insert ha]
        exact (hfg a (Finset.mem_insert_self a s)).mul
          (ih fun r hr ↦ hfg r (Finset.mem_insert_of_mem hr))
    have hfin_sum : ∀ (S : Finset (Equiv.Perm J)) (f : Equiv.Perm J → ℝ → ℂ),
        (∀ σ ∈ S, Tendsto (f σ) (𝓝[>] 0) (𝓝 0)) →
        Tendsto (fun δ : ℝ ↦ ∑ σ ∈ S, f σ δ) (𝓝[>] 0) (𝓝 0) := by
      intro S f hf
      induction S using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        simpa using (hf a (Finset.mem_insert_self a s)).add
          (ih fun σ hσ ↦ hf σ (Finset.mem_insert_of_mem hσ))
    have hcoeff_tend : ∀ σ : Equiv.Perm J,
        Tendsto (permCoeff σ) (𝓝[>] 0) (𝓝 (permLim σ)) := by
      intro σ
      dsimp [permCoeff, permLim]
      have hprod_tend : Tendsto
          (fun δ : ℝ ↦ ∏ r ∈ Finset.univ \ activeSet σ, (lam δ m - (d r.1 : ℂ)))
          (𝓝[>] 0)
          (𝓝 (∏ r ∈ Finset.univ \ activeSet σ, ((d m : ℂ) - (d r.1 : ℂ)))) :=
        hfin_prod _ _ _ fun r _ ↦ (hlam_lim m).sub tendsto_const_nhds
      exact ((continuous_const_smul (Equiv.Perm.sign σ)).tendsto _).comp
        (tendsto_const_nhds.mul hprod_tend)
    have hpermLim_ne : permLim σ_min ≠ 0 := by
      dsimp [permLim]
      intro h0
      have hbody_ne :
          ((∏ r ∈ activeSet σ_min, if r = iJ then (1 : ℂ) else -1) *
            (∏ r ∈ Finset.univ \ activeSet σ_min, ((d m : ℂ) - (d r.1 : ℂ)))) ≠ 0 := by
        refine mul_ne_zero ?_ ?_
        · refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_
          by_cases hr : r = iJ
          · simp [hr]
          · simp [hr]
        · refine Finset.prod_ne_zero_iff.mpr fun r _ ↦ sub_ne_zero.mpr ?_
          intro hc
          have hd_eq : d m = d r.1 := Complex.ofReal_injective hc
          have h1 := hsep m r.1 r.2.symm
          rw [hd_eq, sub_self, abs_zero] at h1
          linarith
      have h1 := congrArg ((Equiv.Perm.sign σ_min)⁻¹ • ·) h0
      rw [inv_smul_smul, smul_zero] at h1
      exact hbody_ne h1
    let V_other := (Finset.univ.filter ValidPerm).erase σ_min
    let scaledSum (δ : ℝ) : ℂ :=
      permCoeff σ_min δ +
        ∑ σ ∈ V_other, permCoeff σ δ * (δ : ℂ) ^ (permExp σ - permExp σ_min)
    have hscaled_tend : Tendsto scaledSum (𝓝[>] 0) (𝓝 (permLim σ_min)) := by
      have hrest : Tendsto
          (fun δ : ℝ ↦ ∑ σ ∈ V_other, permCoeff σ δ * (δ : ℂ) ^ (permExp σ - permExp σ_min))
          (𝓝[>] 0) (𝓝 0) := by
        refine hfin_sum V_other _ fun σ hσ ↦ ?_
        obtain ⟨hσ_ne, hσ_val⟩ := Finset.mem_erase.mp hσ
        have hle : permExp σ_min ≤ permExp σ := hσ_min_le σ hσ_val
        have hne_exp : permExp σ_min ≠ permExp σ := fun heq ↦ hσ_ne (hpermExp_inj heq).symm
        have hdiff_ne : permExp σ - permExp σ_min ≠ 0 := by omega
        have hpow0 : Tendsto (fun δ : ℝ ↦ (δ : ℂ) ^ (permExp σ - permExp σ_min))
            (𝓝[>] 0) (𝓝 0) := by
          simpa [zero_pow hdiff_ne] using
            (((Complex.continuous_ofReal.tendsto 0).pow (permExp σ - permExp σ_min)).mono_left
              nhdsWithin_le_nhds)
        simpa using (hcoeff_tend σ).mul hpow0
      simpa [scaledSum] using (hcoeff_tend σ_min).add hrest
    have hev_scaled : ∀ᶠ δ : ℝ in 𝓝[>] 0, scaledSum δ ≠ 0 :=
      hscaled_tend.eventually_ne hpermLim_ne
    have hdet_eq : ∀ δ : ℝ,
        (N_mat δ).det = (δ : ℂ) ^ permExp σ_min * scaledSum δ := by
      intro δ
      rw [Matrix.det_apply]
      have hsum_val : (∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ r : J, N_mat δ (σ r) r) =
          ∑ σ ∈ Finset.univ.filter ValidPerm, permCoeff σ δ * (δ : ℂ) ^ permExp σ := by
        calc (∑ σ : Equiv.Perm J, Equiv.Perm.sign σ • ∏ r : J, N_mat δ (σ r) r)
            = ∑ σ : Equiv.Perm J,
                if ValidPerm σ then permCoeff σ δ * (δ : ℂ) ^ permExp σ else 0 :=
              Finset.sum_congr rfl fun σ _ ↦ hterm δ σ
          _ = ∑ σ ∈ Finset.univ.filter ValidPerm, permCoeff σ δ * (δ : ℂ) ^ permExp σ := by
              rw [Finset.sum_filter]
      rw [hsum_val, ← Finset.add_sum_erase _ _ hσ_min_mem]
      dsimp [scaledSum, V_other]
      rw [mul_add, mul_comm ((δ : ℂ) ^ permExp σ_min) (permCoeff σ_min δ), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun σ hσ ↦ ?_
      have hle : permExp σ_min ≤ permExp σ := hσ_min_le σ (Finset.mem_erase.mp hσ).2
      calc permCoeff σ δ * (δ : ℂ) ^ permExp σ
          = permCoeff σ δ * ((δ : ℂ) ^ permExp σ_min * (δ : ℂ) ^ (permExp σ - permExp σ_min)) := by
            rw [← pow_add, Nat.add_sub_of_le hle]
        _ = (δ : ℂ) ^ permExp σ_min * (permCoeff σ δ * (δ : ℂ) ^ (permExp σ - permExp σ_min)) := by
            ring
    filter_upwards [self_mem_nhdsWithin, hev_det, hev_scaled] with δ hδ_pos hdet hsc v hv_ne heig
    have hvm : v m ≠ 0 := hvm_ne δ hdet v hv_ne heig
    have hN_det : (N_mat δ).det ≠ 0 := by
      rw [hdet_eq δ]
      have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hδ_pos).ne'
      exact mul_ne_zero (pow_ne_zero _ hδc) hsc
    have hsys : M_sub δ *ᵥ (fun s : J ↦ v s.1) = v m • col_m δ := by
      ext r
      have hr0 : ((lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) *ᵥ v) r.1 = 0 := by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self, Pi.zero_apply]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun j : Fin N ↦ (lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) r.1 j * v j)
        (Finset.mem_univ m)
      have hrest_eq : (∑ j ∈ Finset.univ.erase m,
          (lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) r.1 j * v j) =
          (M_sub δ *ᵥ fun s : J ↦ v s.1) r := by
        simp only [M_sub, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
        refine Finset.sum_bij (fun (j : Fin N) (hj : j ∈ Finset.univ.erase m) ↦
            (⟨j, (Finset.mem_erase.mp hj).1⟩ : J))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ s.1⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      have hm_term : (lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) r.1 m * v m =
          -(v m * col_m δ r) := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, r.2, ↓reduceIte,
          smul_zero, zero_sub, col_m]
        ring
      change ((lam δ m • (1 : Matrix (Fin N) (Fin N) ℂ) - Wℂ δ) *ᵥ v) r.1 = 0 at hr0
      rw [Matrix.mulVec, dotProduct, ← hsplit, hm_term, hrest_eq] at hr0
      simp only [Pi.smul_apply, smul_eq_mul]
      linear_combination hr0
    have hcram : (M_sub δ).det * v i = v m * (N_mat δ).det := by
      have hadj := congrArg (fun w : J → ℂ ↦ ((M_sub δ).adjugate *ᵥ w) iJ) hsys
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_smul, ← Matrix.cramer_eq_adjugate_mulVec] at hadj
      simpa [iJ, N_mat, Matrix.cramer_apply] using hadj
    intro hvi0
    rw [hvi0, mul_zero] at hcram
    exact mul_ne_zero hvm hN_det hcram.symm

/-- **Unconditional structural observability on strongly connected self-damped digraphs**: if
`D` is strongly connected
(`∀ u v, Relation.ReflTransGen D.Adj u v`) and self-damped (`∀ i, D.Adj i i`), `A` is invertible
(`IsUnit A.det`), and `(A, C)` is observable, then there exists an entrywise nonnegative structured
matrix `W ∈ structuredMatrices D ℝ` such that `Matrix.IsObservable (W ⊗ₖ A) (obsDiagGram C)`. -/
theorem exists_structuredMatrices_isObservable {N n : ℕ} (D : Digraph (Fin N))
    (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin N) (Fin n) ℝ)
    (hSC : ∀ u v : Fin N, Relation.ReflTransGen D.Adj u v)
    (hSelf : ∀ i : Fin N, D.Adj i i)
    (hAdet : IsUnit A.det) (hAC : Matrix.IsObservable A C) :
    ∃ W ∈ structuredMatrices D ℝ,
      (∀ i j : Fin N, 0 ≤ W i j) ∧
      Matrix.IsObservable (W ⊗ₖ A) (obsDiagGram C) := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, (mem_structuredMatrices_iff D).mpr fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, ?_⟩
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x _
    ext ⟨i, _⟩
    exact Fin.elim0 i
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let W_triv : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if D.Adj j i then 1 else 0
    have hmem_triv : W_triv ∈ structuredMatrices D ℝ := by
      rw [mem_structuredMatrices_iff]
      intro i j
      by_cases h : D.Adj j i
      · simp [W_triv, h]
      · simp [W_triv, h]
    have hnn_triv : ∀ i j : Fin N, 0 ≤ W_triv i j := by
      intro i j
      by_cases h : D.Adj j i
      · simp [W_triv, h]
      · simp [W_triv, h]
    refine ⟨W_triv, hmem_triv, hnn_triv, ?_⟩
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x _
    ext ⟨_, j⟩
    exact Fin.elim0 j
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := A.map Complex.ofRealHom
  have hAℂ_det : Aℂ.det ≠ 0 := by
    have hmap : Aℂ.det = (A.det : ℂ) := by
      simpa [Aℂ] using (RingHom.map_det Complex.ofRealHom A).symm
    rw [hmap]
    exact Complex.ofReal_ne_zero.mpr hAdet.ne_zero
  let S : Finset ℂ := Aℂ.charpoly.roots.toFinset
  have hS_ne : S.Nonempty := by
    have hdeg : Aℂ.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr hn.ne'
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root Aℂ.charpoly hdeg
    exact ⟨μ, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic Aℂ).ne_zero).mpr hμ)⟩
  have hS_pos : ∀ μ ∈ S, 0 < ‖μ‖ := by
    intro μ hμ
    refine norm_pos_iff.mpr fun h0 ↦ ?_
    subst h0
    have hmem : (0 : ℂ) ∈ Aℂ.charpoly.roots := Multiset.mem_toFinset.mp hμ
    have hprod0 : Aℂ.charpoly.roots.prod = 0 := Multiset.prod_eq_zero hmem
    rw [← Matrix.det_eq_prod_roots_charpoly] at hprod0
    exact hAℂ_det hprod0
  let m_A : ℝ := S.inf' hS_ne (fun μ ↦ ‖μ‖)
  let M_A : ℝ := S.sup' hS_ne (fun μ ↦ ‖μ‖)
  have hm_A_pos : 0 < m_A := (Finset.lt_inf'_iff hS_ne).mpr hS_pos
  have hM_A_pos : 0 < M_A := by
    obtain ⟨μ₀, hμ₀⟩ := hS_ne
    exact lt_of_lt_of_le (hS_pos μ₀ hμ₀) (Finset.le_sup' (fun μ ↦ ‖μ‖) hμ₀)
  let R : ℝ := 2 * (M_A / m_A) + 4
  have hR_ge : 4 < R := by
    have hdiv : 0 < M_A / m_A := div_pos hM_A_pos hm_A_pos
    dsimp [R]
    linarith
  let d : Fin N → ℝ := fun m ↦ R ^ (m.val + 1)
  have hd_ge : ∀ m : Fin N, R ≤ d m := by
    intro m
    dsimp [d]
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ (m.val + 1) := pow_le_pow_right₀ (by linarith) (Nat.succ_le_succ (Nat.zero_le _))
  have hd_pos : ∀ m : Fin N, 0 < d m := fun m ↦ lt_of_lt_of_le (by linarith) (hd_ge m)
  have hd_mono : ∀ {m₁ m₂ : Fin N}, m₁.val < m₂.val → R * d m₁ ≤ d m₂ := by
    intro m₁ m₂ hlt
    dsimp [d]
    calc R * R ^ (m₁.val + 1) = R ^ (m₁.val + 2) := by ring
      _ ≤ R ^ (m₂.val + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hsep : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ → 1 < |d m₁ - d m₂| := by
    intro m₁ m₂ hne
    rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
    · have hmul := hd_mono hlt
      have hd1 := hd_ge m₁
      have hdiff : 1 < d m₂ - d m₁ := by nlinarith
      rw [abs_sub_comm, abs_of_pos (by linarith)]
      exact hdiff
    · exact absurd (Fin.ext heq) hne
    · have hmul := hd_mono hgt
      have hd2 := hd_ge m₂
      have hdiff : 1 < d m₁ - d m₂ := by nlinarith
      rw [abs_of_pos (by linarith)]
      exact hdiff
  have hev_half := (eventually_exists_unique_root_in_ball D hsep
    (by norm_num : (0 : ℝ) < 1 / 2) le_rfl).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  let lam (δ : ℝ) (m : Fin N) : ℂ :=
    if h : ∃ z ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots,
        z ∈ Metric.ball (d m : ℂ) (1 / 2)
    then Classical.choose h
    else (d m : ℂ)
  have hlam_spec : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ m : Fin N,
      lam δ m ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots ∧
        lam δ m ∈ Metric.ball (d m : ℂ) (1 / 2) := by
    filter_upwards [hev_half] with δ hδ m
    obtain ⟨z, hz_root, hz_ball, _⟩ := hδ m
    have hex : ∃ w ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots,
        w ∈ Metric.ball (d m : ℂ) (1 / 2) := ⟨z, hz_root, hz_ball⟩
    dsimp [lam]
    simp only [hex, ↓reduceDIte]
    exact Classical.choose_spec hex
  have hlam_lim : ∀ m : Fin N, Tendsto (fun δ : ℝ ↦ lam δ m) (𝓝[>] 0) (𝓝 (d m : ℂ)) := by
    intro m
    rw [Metric.tendsto_nhds]
    intro ε hε
    let r' : ℝ := min (ε / 2) (1 / 2)
    have hr'_pos : 0 < r' := lt_min (half_pos hε) (by norm_num)
    have hr'_le : r' ≤ 1 / 2 := min_le_right _ _
    have hev_r' := (eventually_exists_unique_root_in_ball D hsep hr'_pos hr'_le).filter_mono
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    filter_upwards [hev_half, hev_r', hlam_spec] with δ hhalf hr' hsp
    obtain ⟨z, hz_root, hz_ball, _⟩ := hr' m
    obtain ⟨z₀, _, _, hz₀_uniq⟩ := hhalf m
    have hz_half : z ∈ Metric.ball (d m : ℂ) (1 / 2) :=
      Metric.ball_subset_ball hr'_le hz_ball
    have heq_lam : lam δ m = z :=
      (hz₀_uniq (lam δ m) (hsp m).1 (hsp m).2).trans (hz₀_uniq z hz_root hz_half).symm
    rw [heq_lam]
    exact lt_of_lt_of_le (Metric.mem_ball.mp hz_ball)
      (le_trans (min_le_left _ _) (half_le_self hε.le))
  have hev_eig_nz : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), ∀ (m i : Fin N) (v : Fin N → ℂ),
      v ≠ 0 → ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom) *ᵥ v = lam δ m • v →
        v i ≠ 0 := by
    rw [eventually_all]
    intro m
    rw [eventually_all]
    intro i
    exact eventually_eigenvector_entry_ne_zero D hSC hsep hlam_lim m i
  have hev_all : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      0 < δ ∧
      (∀ m : Fin N,
        lam δ m ∈ ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom).charpoly.roots ∧
          lam δ m ∈ Metric.ball (d m : ℂ) (1 / 2)) ∧
      (∀ (m i : Fin N) (v : Fin N → ℂ),
        v ≠ 0 → ((perturbedStructuredMatrix D d δ).map Complex.ofRealHom) *ᵥ v = lam δ m • v →
          v i ≠ 0) := by
    filter_upwards [self_mem_nhdsWithin, hlam_spec, hev_eig_nz] with δ h1 h2 h3
    exact ⟨Set.mem_Ioi.mp h1, h2, h3⟩
  obtain ⟨W₀, lam₀, hW₀_mem, hW₀_nn, hlam₀_spec, hlam₀_nz⟩ :
      ∃ (W₀ : Matrix (Fin N) (Fin N) ℝ) (lam₀ : Fin N → ℂ),
        W₀ ∈ structuredMatrices D ℝ ∧
        (∀ i j : Fin N, 0 ≤ W₀ i j) ∧
        (∀ m : Fin N,
          lam₀ m ∈ (W₀.map Complex.ofRealHom).charpoly.roots ∧
            lam₀ m ∈ Metric.ball (d m : ℂ) (1 / 2)) ∧
        (∀ (m i : Fin N) (v : Fin N → ℂ),
          v ≠ 0 → (W₀.map Complex.ofRealHom) *ᵥ v = lam₀ m • v → v i ≠ 0) := by
    obtain ⟨δ₀, hδ₀_pos, hδ₀_spec, hδ₀_nz⟩ := hev_all.exists
    obtain ⟨hmem, hnn⟩ :=
      perturbedStructuredMatrix_mem_structuredMatrices D hSelf hd_pos hδ₀_pos
    exact ⟨perturbedStructuredMatrix D d δ₀, lam δ₀, hmem, hnn, hδ₀_spec, hδ₀_nz⟩
  let W₀ℂ := W₀.map Complex.ofRealHom
  have hlam₀_norm : ∀ m : Fin N, d m - 1 / 2 < ‖lam₀ m‖ ∧ ‖lam₀ m‖ < d m + 1 / 2 := by
    intro m
    have hb := Metric.mem_ball.mp (hlam₀_spec m).2
    rw [dist_eq_norm] at hb
    have hd_norm : ‖(d m : ℂ)‖ = d m := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hd_pos m).le]
    have h1 : ‖(d m : ℂ)‖ - ‖lam₀ m - (d m : ℂ)‖ ≤ ‖lam₀ m‖ := by
      have htri := norm_sub_le_norm_sub_add_norm_sub (d m : ℂ) (lam₀ m) 0
      rw [sub_zero, sub_zero, norm_sub_rev] at htri
      linarith
    have h2 : ‖lam₀ m‖ ≤ ‖(d m : ℂ)‖ + ‖lam₀ m - (d m : ℂ)‖ := by
      calc ‖lam₀ m‖ = ‖(d m : ℂ) + (lam₀ m - (d m : ℂ))‖ := by rw [add_sub_cancel]
        _ ≤ ‖(d m : ℂ)‖ + ‖lam₀ m - (d m : ℂ)‖ := norm_add_le _ _
    rw [hd_norm] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hlam₀_ne : ∀ m : Fin N, lam₀ m ≠ 0 := by
    intro m h0
    have hn0 := (hlam₀_norm m).1
    have hd4 := hd_ge m
    rw [h0, norm_zero] at hn0
    linarith
  have hlam₀_inj : Function.Injective lam₀ := by
    intro m₁ m₂ heq
    by_contra hne
    have hdisj := disjoint_balls_of_sep hsep le_rfl hne
    exact Set.disjoint_left.mp hdisj (hlam₀_spec m₁).2 (heq ▸ (hlam₀_spec m₂).2)
  have hex_eig : ∀ m : Fin N, ∃ v : Fin N → ℂ, v ≠ 0 ∧ W₀ℂ *ᵥ v = lam₀ m • v := by
    intro m
    have hroot : W₀ℂ.charpoly.IsRoot (lam₀ m) :=
      (Polynomial.mem_roots (Matrix.charpoly_monic W₀ℂ).ne_zero).mp (hlam₀_spec m).1
    exact Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mp
      ((Matrix.mem_spectrum_iff_isRoot_charpoly).mpr hroot)
  choose v hv_ne hv_eig using hex_eig
  have hv_lin : LinearIndependent ℂ v := by
    refine Module.End.eigenvectors_linearIndependent' W₀ℂ.mulVecLin lam₀ hlam₀_inj v ?_
    intro m
    refine ⟨?_, hv_ne m⟩
    rw [Module.End.mem_eigenspace_iff]
    exact hv_eig m
  let b : Module.Basis (Fin N) ℂ (Fin N → ℂ) :=
    basisOfLinearIndependentOfCardEqFinrank' v hv_lin (by simp)
  have hb_eq : ∀ m : Fin N, b m = v m := fun m ↦
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hv_lin _) m
  have hcop : ∀ m₁ m₂ : Fin N, m₁ ≠ m₂ →
      IsCoprime (lam₀ m₁ • Aℂ).charpoly (lam₀ m₂ • Aℂ).charpoly := by
    have hlt_cop : ∀ {m₁ m₂ : Fin N}, m₁.val < m₂.val →
        IsCoprime (lam₀ m₁ • Aℂ).charpoly (lam₀ m₂ • Aℂ).charpoly := by
      intro m₁ m₂ hlt
      refine isCoprime_of_no_common_root fun z ⟨hr₁, hr₂⟩ ↦ ?_
      have hμ₁_root : Aℂ.charpoly.IsRoot ((lam₀ m₁)⁻¹ * z) :=
        (isRoot_charpoly_smul_iff Aℂ (hlam₀_ne m₁)).mp hr₁
      have hμ₂_root : Aℂ.charpoly.IsRoot ((lam₀ m₂)⁻¹ * z) :=
        (isRoot_charpoly_smul_iff Aℂ (hlam₀_ne m₂)).mp hr₂
      let μ₁ := (lam₀ m₁)⁻¹ * z
      let μ₂ := (lam₀ m₂)⁻¹ * z
      have hμ₁_S : μ₁ ∈ S := Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic Aℂ).ne_zero).mpr hμ₁_root)
      have hμ₂_S : μ₂ ∈ S := Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic Aℂ).ne_zero).mpr hμ₂_root)
      have hμ₁_le : ‖μ₁‖ ≤ M_A := Finset.le_sup' (fun μ ↦ ‖μ‖) hμ₁_S
      have hμ₂_ge : m_A ≤ ‖μ₂‖ := Finset.inf'_le (fun μ ↦ ‖μ‖) hμ₂_S
      have hz₁ : z = lam₀ m₁ * μ₁ := by
        dsimp [μ₁]
        rw [mul_inv_cancel_left₀ (hlam₀_ne m₁)]
      have hz₂ : z = lam₀ m₂ * μ₂ := by
        dsimp [μ₂]
        rw [mul_inv_cancel_left₀ (hlam₀_ne m₂)]
      have hnorm_up : ‖z‖ < (d m₁ + 1) * M_A := by
        rw [hz₁, norm_mul]
        have hl₁ := (hlam₀_norm m₁).2
        calc ‖lam₀ m₁‖ * ‖μ₁‖ ≤ ‖lam₀ m₁‖ * M_A :=
              mul_le_mul_of_nonneg_left hμ₁_le (norm_nonneg _)
          _ < (d m₁ + 1) * M_A := mul_lt_mul_of_pos_right (by linarith) hM_A_pos
      have hnorm_lo : (d m₂ - 1) * m_A < ‖z‖ := by
        rw [hz₂, norm_mul]
        have hl₂ := (hlam₀_norm m₂).1
        have hd₂_ge := hd_ge m₂
        calc (d m₂ - 1) * m_A < ‖lam₀ m₂‖ * m_A :=
              mul_lt_mul_of_pos_right (by linarith) hm_A_pos
          _ ≤ ‖lam₀ m₂‖ * ‖μ₂‖ := mul_le_mul_of_nonneg_left hμ₂_ge (norm_nonneg _)
      have hmul_d : R * d m₁ ≤ d m₂ := hd_mono hlt
      have hd₁_ge := hd_ge m₁
      have hR_m : (2 * M_A + 4 * m_A) = R * m_A := by
        dsimp [R]
        field_simp [hm_A_pos.ne']
      have hgap : (d m₁ + 1) * M_A ≤ (d m₂ - 1) * m_A := by
        have hstep1 : R * d m₁ * m_A ≤ d m₂ * m_A :=
          mul_le_mul_of_nonneg_right hmul_d hm_A_pos.le
        have hstep2 : R * d m₁ * m_A = d m₁ * (2 * M_A + 4 * m_A) := by
          calc R * d m₁ * m_A = d m₁ * (R * m_A) := by ring
            _ = d m₁ * (2 * M_A + 4 * m_A) := by rw [← hR_m]
        nlinarith
      linarith
    intro m₁ m₂ hne
    rcases lt_trichotomy m₁.val m₂.val with hlt | heq | hgt
    · exact hlt_cop hlt
    · exact absurd (Fin.ext heq) hne
    · exact (hlt_cop hgt).symm
  have hobs : Matrix.IsObservable (W₀ ⊗ₖ A) (obsDiagGram C) :=
    isObservable_kronecker_obsDiagGram_of_eigenbasis hAC b lam₀
      (fun m ↦ by
        rw [hb_eq m]
        exact hv_eig m)
      hlam₀_ne
      (fun m i ↦ by
        rw [hb_eq m]
        exact hlam₀_nz m i (v m) (hv_ne m) (hv_eig m))
      hcop
  exact ⟨W₀, hW₀_mem, hW₀_nn, hobs⟩

end PerturbationConstruction

end Papers.arxiv_2104_00394
