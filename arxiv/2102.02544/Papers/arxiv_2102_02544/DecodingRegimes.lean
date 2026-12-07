module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Magali Bardet, Rocco Mora, Jean-Pierre
   Tillich, "Decoding Reed-Solomon codes by solving a bilinear system with a Gr\"obner basis
   approach", arXiv:2102.02544 (v3), https://arxiv.org/abs/2102.02544. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2102_02544.SudanElimination
public import Papers.arxiv_2102_02544.QuotientIdentities

/-!
# Bilinear Reduced Gröbner Basis Theorem, Linearized Degree Falls, and Decoding Regimes

This module proves:

1. **Ground-field reduced Gröbner basis of the bilinear system
   (`isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique`)**: when `a : Fin n → F` is
   injective and `t + k ≤ n`, if the bilinear ideal has a unique `F`-rational zero `r`, then every
   zero over `AlgebraicClosure F` coincides with `r` via Lagrange interpolation on the `≥ k`
   error-free positions; hence if the ideal is radical, its reduced Gröbner basis over `F` itself
   is `{X i - C (r i)}` for every monomial order `m`.
2. **General linearized degree fall (`isDegreeFall_linearized_elim`)**: when `1 ≤ k`, `1 ≤ t`, and
   `t + k ≤ n - 1`, weighting the bilinear equations by `TauCeti.grsNodalUnit` produces a genuine
   `IsDegreeFall` of degree `1` from degree-`2` equations.
3. **Concrete Reed–Solomon decoding regimes (`rs42_unique_and_radical_groebner_regime`,
   `rs83_beyond_unique_regime`, `rs63_beyond_sudan_regime`)**:
   - A `[4, 2]_7` Reed–Solomon instance with `t = 1` error (`2 t + k = 4 ≤ n`) jointly
     inhabiting codeword membership, unique decoding recovery, radicality and unique zero locus
     of the bilinear ideal with reduced Gröbner basis `{X_i}`, ground error evaluator
     divisibility and repaired interpolation, and Nielsen's identities.
   - An `[8, 3]_{11}` Reed–Solomon instance with `t = 3` errors (strictly above the unique decoding
     radius `⌊(8 - 3) / 2⌋ = 2`) jointly inhabiting all hypotheses of the bilinear system,
     linearized degree fall, Sudan `D = 2` elimination, `D = 3` high-degree and `D = 4` mixed
     identities, and quotient polynomial `M_{2, 2}` membership.
   - A `[6, 3]_7` Reed–Solomon regime with `t = 3` errors (strictly above Sudan's `D = 2` radius,
     where the `D = 2` degree interval is empty) in which `s = 2` (`D = 3`) yields nontrivial
     high-degree and quotient ideal memberships.

## Main declarations

- `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique`,
- `Papers.«arxiv-2102.02544».isDegreeFall_linearized_elim`,
- `Papers.«arxiv-2102.02544».linearOrderUnknown`,
- `Papers.«arxiv-2102.02544».wellFoundedGTUnknown`,
- `Papers.«arxiv-2102.02544».unknownDegRevLex`,
- `Papers.«arxiv-2102.02544».isGradedMonomialOrder_unknownDegRevLex`,
- `Papers.«arxiv-2102.02544».rs42_unique_and_radical_groebner_regime`,
- `Papers.«arxiv-2102.02544».rs83Support`,
- `Papers.«arxiv-2102.02544».rs83MessagePoly`,
- `Papers.«arxiv-2102.02544».rs83Codeword`,
- `Papers.«arxiv-2102.02544».rs83ErrorPos`,
- `Papers.«arxiv-2102.02544».rs83Received`,
- `Papers.«arxiv-2102.02544».rs83_beyond_unique_regime`,
- `Papers.«arxiv-2102.02544».rs63_beyond_sudan_regime`.

## Source correspondence

- `main.tex` (`arXiv:2102.02544v3`, Sections 2–4):
  - Section 2 (`\label{sec:algorithm}`, reduced Gröbner basis `{x_1 - r_1, ..., x_ℓ - r_ℓ}` of the
    radical bilinear system with a unique ground-field solution, and degree-1 fall from linearized
    equations):
    `Papers.«arxiv-2102.02544».isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique`,
    `Papers.«arxiv-2102.02544».isDegreeFall_linearized_elim`.
  - Sections 2–4 (joint intended-domain verification in the unique-decoding / radical Gröbner
    regime, beyond unique decoding, and beyond Sudan's `D = 2` radius):
    `Papers.«arxiv-2102.02544».rs42_unique_and_radical_groebner_regime`,
    `Papers.«arxiv-2102.02544».rs83_beyond_unique_regime`,
    `Papers.«arxiv-2102.02544».rs63_beyond_sudan_regime`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2102_02544

open Polynomial
open scoped BigOperators MonomialOrder

/-- Primality of `7` for finite-field Reed–Solomon instantiations over `ZMod 7`. -/
theorem fact_prime_seven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Primality of `11` for finite-field Reed–Solomon instantiations over `ZMod 11`. -/
theorem fact_prime_eleven : Fact (Nat.Prime 11) := ⟨by decide⟩

attribute [local instance] fact_prime_seven fact_prime_eleven

/-! ### 1. Ground-field reduced Gröbner basis of a radical bilinear system with unique solution -/

section BilinearReducedGroebner

private lemma aeval_eq_eval_dr {σ F : Type*} [CommSemiring F] (x : σ → F)
    (p : MvPolynomial σ F) :
    MvPolynomial.aeval x p = MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on <;> simp

private lemma eval_bilinearSystemEq_of_aeval {F K : Type*} [Field F] [Field K] [Algebra F K]
    {n : ℕ} (a b : Fin n → F) {k t : ℕ} (y : Unknown k t → K) (l : Fin n) :
    MvPolynomial.aeval y (bilinearSystemEq a b k t l) =
      ((reconstructedMessagePoly (fun i : Fin k ↦ y (Sum.inl i))).eval (algebraMap F K (a l)) -
          algebraMap F K (b l)) *
        (reconstructedErrorLocator (fun j : Fin t ↦ y (Sum.inr j))).eval
          (algebraMap F K (a l)) := by
  rw [bilinearSystemEq_def, map_sub, map_sum]
  simp_rw [map_sum]
  rw [eval_reconstructedMessagePoly, eval_reconstructedErrorLocator]
  have h1 : (∑ x : Fin k, ∑ x_1 : Fin (t + 1),
      (MvPolynomial.aeval y)
        (MvPolynomial.C (a l ^ ((x : ℕ) + (x_1 : ℕ))) * MvPolynomial.X (Sum.inl x) *
          if hj : (x_1 : ℕ) < t then MvPolynomial.X (Sum.inr ⟨x_1, hj⟩) else 1)) =
      (∑ i : Fin k, y (Sum.inl i) * (algebraMap F K (a l)) ^ (i : ℕ)) *
        ((algebraMap F K (a l)) ^ t +
          ∑ j : Fin t, y (Sum.inr j) * (algebraMap F K (a l)) ^ (j : ℕ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.eta, Fin.val_last, lt_irrefl,
      dite_false, mul_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow]
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    · rw [pow_add]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_add]
      ring
  have h2 : (∑ x : Fin (t + 1),
      (MvPolynomial.aeval y)
        (MvPolynomial.C (b l * a l ^ (x : ℕ)) *
          if hj : (x : ℕ) < t then MvPolynomial.X (Sum.inr ⟨x, hj⟩) else 1)) =
      algebraMap F K (b l) *
        ((algebraMap F K (a l)) ^ t +
          ∑ j : Fin t, y (Sum.inr j) * (algebraMap F K (a l)) ^ (j : ℕ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.is_lt, dite_true, Fin.eta, Fin.val_last, lt_irrefl,
      dite_false, mul_one, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X, map_pow]
    rw [mul_add, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1, h2, sub_mul]

private lemma eval_solution_of_zeroLocus {F : Type*} [Field F] {n : ℕ}
    (a b : Fin n → F) {k t : ℕ} {x : Unknown k t → F} :
    x ∈ MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t}) ↔
      ∀ l : Fin n, MvPolynomial.eval x (bilinearSystemEq a b k t l) = 0 := by
  refine ⟨fun hx l ↦ ?_, fun hx p hp ↦ ?_⟩
  · have hmem : bilinearSystemEq a b k t l ∈
        Ideal.span {f | f ∈ bilinearSystemList a b k t} :=
      Ideal.subset_span ((mem_bilinearSystemList a b k t _).mpr ⟨l, rfl⟩)
    rw [← aeval_eq_eval_dr]
    exact hx _ hmem
  · rw [aeval_eq_eval_dr]
    induction hp using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b k t f).mp hf
      exact hx l
    | zero => simp
    | add u v _ _ hu hv => simp [hu, hv]
    | smul c u _ hu => simp [hu]

private lemma zeroLocus_algebraicClosure_bilinearSystem_eq_singleton {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n)
    {r : Unknown k t → F}
    (huniq : MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t}) = {r}) :
    MvPolynomial.zeroLocus (AlgebraicClosure F)
      (Ideal.span {f | f ∈ bilinearSystemList a b k t}) =
      {fun i : Unknown k t ↦ algebraMap F (AlgebraicClosure F) (r i)} := by
  classical
  let K := AlgebraicClosure F
  let I : Ideal (MvPolynomial (Unknown k t) F) :=
    Ideal.span {f | f ∈ bilinearSystemList a b k t}
  let rK : Unknown k t → K := fun i ↦ algebraMap F K (r i)
  have hr_mem : r ∈ MvPolynomial.zeroLocus F I := by
    change r ∈ MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t})
    rw [huniq]
    exact Set.mem_singleton r
  have haeval_rK : ∀ p : MvPolynomial (Unknown k t) F,
      MvPolynomial.aeval rK p = algebraMap F K (MvPolynomial.eval r p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp, rK]
  apply Set.Subset.antisymm
  · intro y hy
    rw [Set.mem_singleton_iff]
    let aK : Fin n → K := fun l ↦ algebraMap F K (a l)
    have haK : Function.Injective aK := (RingHom.injective (algebraMap F K)).comp ha
    let PK : K[X] := reconstructedMessagePoly (fun i : Fin k ↦ y (Sum.inl i))
    let LamK : K[X] := reconstructedErrorLocator (fun j : Fin t ↦ y (Sum.inr j))
    have hy_eq : ∀ l : Fin n,
        (PK.eval (aK l) - algebraMap F K (b l)) * LamK.eval (aK l) = 0 := by
      intro l
      have hmem : bilinearSystemEq a b k t l ∈ I :=
        Ideal.subset_span ((mem_bilinearSystemList a b k t _).mpr ⟨l, rfl⟩)
      have h0 : MvPolynomial.aeval y (bilinearSystemEq a b k t l) = 0 := hy _ hmem
      rwa [eval_bilinearSystemEq_of_aeval] at h0
    let S : Finset (Fin n) := Finset.univ.filter fun l ↦ PK.eval (aK l) ≠ algebraMap F K (b l)
    have hLamK_ne : LamK ≠ 0 := (monic_reconstructedErrorLocator _).ne_zero
    have hLamK_deg : LamK.natDegree = t := natDegree_reconstructedErrorLocator _
    have hS_roots : Finset.image aK S ⊆ LamK.roots.toFinset := by
      intro z hz
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hz
      have hl' : PK.eval (aK l) ≠ algebraMap F K (b l) := (Finset.mem_filter.mp hl).2
      have h0 : LamK.eval (aK l) = 0 :=
        (mul_eq_zero.mp (hy_eq l)).resolve_left (sub_ne_zero.mpr hl')
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hLamK_ne).mpr h0)
    have hS_le : S.card ≤ t := by
      calc
        S.card = (Finset.image aK S).card := (Finset.card_image_of_injective S haK).symm
        _ ≤ LamK.roots.toFinset.card := Finset.card_le_card hS_roots
        _ ≤ Multiset.card LamK.roots := Multiset.toFinset_card_le _
        _ ≤ LamK.natDegree := Polynomial.card_roots' LamK
        _ = t := hLamK_deg
    let U : Finset (Fin n) := Finset.univ \ S
    have hU_card : k ≤ U.card := by
      have hcard : U.card = n - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq hU_card
    let P₀ : F[X] := Lagrange.interpolate U₀ a b
    have hP₀_deg : P₀ ∈ Polynomial.degreeLT F k := by
      rw [Polynomial.mem_degreeLT]
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hU₀_empty : U₀ = ∅ := Finset.card_eq_zero.mp hU₀_card
        subst hU₀_empty
        simp [P₀]
      · exact (Lagrange.degree_interpolate_lt b (ha.injOn)).trans_eq (by simp [hU₀_card])
    have hPK_eq : PK = P₀.map (algebraMap F K) := by
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hU₀_empty : U₀ = ∅ := Finset.card_eq_zero.mp hU₀_card
        subst hU₀_empty
        ext d
        simp [PK, P₀, coeff_reconstructedMessagePoly]
      · have hdeg_diff : (PK - P₀.map (algebraMap F K)).degree < U₀.card := by
          rw [hU₀_card]
          refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
          · exact Polynomial.mem_degreeLT.mp (mem_degreeLT_reconstructedMessagePoly _)
          · exact Polynomial.degree_map_le.trans_lt (Polynomial.mem_degreeLT.mp hP₀_deg)
        have hagree : ∀ l ∈ U₀, (PK - P₀.map (algebraMap F K)).eval (aK l) = 0 := by
          intro l hl
          have hlS : l ∉ S := (Finset.mem_sdiff.mp (hU₀_sub hl)).2
          have hPK_val : PK.eval (aK l) = algebraMap F K (b l) := by
            by_contra hne
            exact hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
          have hP₀_val : P₀.eval (a l) = b l :=
            Lagrange.eval_interpolate_at_node b (ha.injOn) hl
          rw [Polynomial.eval_sub, hPK_val, Polynomial.eval_map, Polynomial.eval₂_at_apply,
            hP₀_val, sub_self]
        exact sub_eq_zero.mp
          (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero U₀ haK.injOn hdeg_diff hagree)
    have hb_out_S : ∀ l ∉ S, b l = P₀.eval (a l) := by
      intro l hlS
      have hPK_val : PK.eval (aK l) = algebraMap F K (b l) := by
        by_contra hne
        exact hlS (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩)
      rw [hPK_eq, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hPK_val
      exact (RingHom.injective (algebraMap F K) hPK_val).symm
    have hS_eq_t : S.card = t := by
      refine le_antisymm hS_le ?_
      by_contra hlt
      push Not at hlt
      let d : ℕ := t - S.card
      have hd_pos : 1 ≤ d := by omega
      let Lam₁ : F[X] := groundErrorLocator a S * Polynomial.X ^ d
      let Lam₂ : F[X] := groundErrorLocator a S * (Polynomial.X ^ d + 1)
      have hLam₁_monic : Lam₁.Monic :=
        (monic_groundErrorLocator a S).mul (Polynomial.monic_X_pow d)
      have hLam₂_monic : Lam₂.Monic :=
        (monic_groundErrorLocator a S).mul
          (Polynomial.monic_X_pow_add (by simp [Nat.cast_pos.mpr hd_pos]))
      have hLam₁_deg : Lam₁.natDegree = t := by
        rw [(monic_groundErrorLocator a S).natDegree_mul (Polynomial.monic_X_pow d),
          natDegree_groundErrorLocator, Polynomial.natDegree_X_pow]
        omega
      have hLam₂_deg : Lam₂.natDegree = t := by
        have hd_deg : (Polynomial.X ^ d + 1 : F[X]).natDegree = d := by
          rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
          · exact Polynomial.natDegree_X_pow d
          · simp
            omega
        rw [(monic_groundErrorLocator a S).natDegree_mul
          (Polynomial.monic_X_pow_add (by simp [Nat.cast_pos.mpr hd_pos])),
          natDegree_groundErrorLocator, hd_deg]
        omega
      let x₁ : Unknown k t → F :=
        Sum.elim (fun i : Fin k ↦ P₀.coeff i) (fun j : Fin t ↦ Lam₁.coeff j)
      let x₂ : Unknown k t → F :=
        Sum.elim (fun i : Fin k ↦ P₀.coeff i) (fun j : Fin t ↦ Lam₂.coeff j)
      have hx_sol : ∀ (Lam : F[X]), Lam.Monic → Lam.natDegree = t →
          (∀ l ∈ S, Lam.eval (a l) = 0) →
          (Sum.elim (fun i : Fin k ↦ P₀.coeff i) (fun j : Fin t ↦ Lam.coeff j)) ∈
            MvPolynomial.zeroLocus F I := by
        intro Lam hmon hdeg hroots_S
        change _ ∈ MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t})
        rw [eval_solution_of_zeroLocus]
        intro l
        have hP_rec : reconstructedMessagePoly (fun i : Fin k ↦ P₀.coeff i) = P₀ := by
          ext m
          rw [coeff_reconstructedMessagePoly]
          split_ifs with hm
          · rfl
          · exact (Polynomial.coeff_eq_zero_of_degree_lt
              ((Polynomial.mem_degreeLT.mp hP₀_deg).trans_le
                (Nat.cast_le.mpr (not_lt.mp hm)))).symm
        have hLam_rec : reconstructedErrorLocator (fun j : Fin t ↦ Lam.coeff j) = Lam := by
          ext m
          rw [coeff_reconstructedErrorLocator]
          rcases lt_trichotomy m t with hmt | rfl | hmt
          · simp [hmt.ne, hmt]
          · have hlead : Lam.coeff m = 1 := by
              rw [← hdeg, ← Polynomial.leadingCoeff, hmon.leadingCoeff]
            simp [hlead]
          · have hzero : Lam.coeff m = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hmt)
            simp [hmt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hmt.le)), hzero]
        have heval_eq := eval_bilinearSystemEq_of_aeval (K := F) a b
          (Sum.elim (fun i : Fin k ↦ P₀.coeff i) (fun j : Fin t ↦ Lam.coeff j)) l
        rw [← aeval_eq_eval_dr, heval_eq]
        simp only [Sum.elim_inl, Sum.elim_inr, Algebra.algebraMap_self, RingHom.id_apply,
          hP_rec, hLam_rec]
        by_cases hl : l ∈ S
        · rw [hroots_S l hl, mul_zero]
        · rw [hb_out_S l hl, sub_self, zero_mul]
      have hx₁_mem : x₁ ∈ MvPolynomial.zeroLocus F I :=
        hx_sol Lam₁ hLam₁_monic hLam₁_deg fun l hl ↦ by
          simp [Lam₁, eval_groundErrorLocator_mem a hl]
      have hx₂_mem : x₂ ∈ MvPolynomial.zeroLocus F I :=
        hx_sol Lam₂ hLam₂_monic hLam₂_deg fun l hl ↦ by
          simp [Lam₂, eval_groundErrorLocator_mem a hl]
      change x₁ ∈ MvPolynomial.zeroLocus F (Ideal.span _) at hx₁_mem
      change x₂ ∈ MvPolynomial.zeroLocus F (Ideal.span _) at hx₂_mem
      rw [huniq, Set.mem_singleton_iff] at hx₁_mem hx₂_mem
      have hx₁₂ : x₁ = x₂ := hx₁_mem.trans hx₂_mem.symm
      have hLam_eq : Lam₁ = Lam₂ := by
        ext m
        rcases lt_trichotomy m t with hmt | rfl | hmt
        · have hj := congrFun hx₁₂ (Sum.inr ⟨m, hmt⟩)
          simpa [x₁, x₂] using hj
        · rw [← hLam₁_deg, ← Polynomial.leadingCoeff, hLam₁_monic.leadingCoeff,
            hLam₁_deg, ← hLam₂_deg, ← Polynomial.leadingCoeff, hLam₂_monic.leadingCoeff]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hLam₁_deg ▸ hmt),
            Polynomial.coeff_eq_zero_of_natDegree_lt (hLam₂_deg ▸ hmt)]
      have hmul_eq : groundErrorLocator a S * (Polynomial.X ^ d + 1 - Polynomial.X ^ d) = 0 := by
        rw [mul_sub]
        change Lam₂ - Lam₁ = 0
        rw [hLam_eq, sub_self]
      rw [add_sub_cancel_left, mul_one] at hmul_eq
      exact (monic_groundErrorLocator a S).ne_zero hmul_eq
    have hLamK_eq : LamK = (groundErrorLocator a S).map (algebraMap F K) := by
      have hdeg_diff : (LamK - (groundErrorLocator a S).map (algebraMap F K)).degree < S.card := by
        rw [hS_eq_t, Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        rw [Polynomial.coeff_sub, coeff_reconstructedErrorLocator, Polynomial.coeff_map]
        rcases eq_or_lt_of_le (Nat.cast_le.mp hm) with rfl | hgt
        · have hlead : (groundErrorLocator a S).coeff t = 1 := by
            have hnd : (groundErrorLocator a S).natDegree = t :=
              (natDegree_groundErrorLocator a S).trans hS_eq_t
            rw [← hnd, ← Polynomial.leadingCoeff, (monic_groundErrorLocator a S).leadingCoeff]
          simp [hlead]
        · have hzero : (groundErrorLocator a S).coeff m = 0 := by
            refine Polynomial.coeff_eq_zero_of_degree_lt ?_
            rw [degree_groundErrorLocator, hS_eq_t]
            exact Nat.cast_lt.mpr hgt
          simp [hgt.ne', dite_eq_right (fun h ↦ absurd h (not_lt.mpr hgt.le)), hzero]
      have hroots_diff : ∀ l ∈ S,
          (LamK - (groundErrorLocator a S).map (algebraMap F K)).eval (aK l) = 0 := by
        intro l hl
        have hl' : PK.eval (aK l) ≠ algebraMap F K (b l) := (Finset.mem_filter.mp hl).2
        have h0 : LamK.eval (aK l) = 0 :=
          (mul_eq_zero.mp (hy_eq l)).resolve_left (sub_ne_zero.mpr hl')
        rw [Polynomial.eval_sub, h0, Polynomial.eval_map, Polynomial.eval₂_at_apply,
          eval_groundErrorLocator_mem a hl, map_zero, sub_self]
      exact sub_eq_zero.mp
        (Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero S haK.injOn hdeg_diff hroots_diff)
    let x₀ : Unknown k t → F :=
      Sum.elim (fun i : Fin k ↦ P₀.coeff i)
        (fun j : Fin t ↦ (groundErrorLocator a S).coeff j)
    have hx₀_mem :
        x₀ ∈ MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t}) := by
      rw [eval_solution_of_zeroLocus]
      exact eval_bilinearSystemEq_eq_zero_of_poly hP₀_deg hS_eq_t hb_out_S
    have hx₀_eq : x₀ = r := by
      rw [huniq, Set.mem_singleton_iff] at hx₀_mem
      exact hx₀_mem
    ext u
    cases u with
    | inl i =>
      have hi := congrArg (fun Q : K[X] ↦ Q.coeff i) hPK_eq
      simp only [PK, coeff_reconstructedMessagePoly, i.isLt, dite_true,
        Polynomial.coeff_map] at hi
      rw [hi, ← hx₀_eq]
      rfl
    | inr j =>
      have hj := congrArg (fun Q : K[X] ↦ Q.coeff j) hLamK_eq
      simp only [LamK, coeff_reconstructedErrorLocator, j.isLt.ne, ite_false, j.isLt,
        dite_true, Polynomial.coeff_map] at hj
      rw [hj, ← hx₀_eq]
      rfl
  · intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    intro p hp
    rw [haeval_rK p, ← aeval_eq_eval_dr r p, hr_mem _ hp, map_zero]

/-- When `a : Fin n → F` is injective and `t + k ≤ n`, if the bilinear system ideal
`Ideal.span {f | f ∈ bilinearSystemList a b k t}` is radical and has a unique ground-field
solution `r : Unknown k t → F` (`MvPolynomial.zeroLocus F I = {r}`), then `I` equals
`Ideal.span {X i - C (r i)}` and `{X i - C (r i)}` is its reduced Gröbner basis for every
monomial order `m` over `F` itself. -/
theorem isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ} (htk : t + k ≤ n)
    (m : MonomialOrder (Unknown k t))
    (hrad : (Ideal.span {f | f ∈ bilinearSystemList a b k t}).IsRadical)
    {r : Unknown k t → F}
    (huniq : MvPolynomial.zeroLocus F (Ideal.span {f | f ∈ bilinearSystemList a b k t}) = {r}) :
    Ideal.span {f | f ∈ bilinearSystemList a b k t} =
        Ideal.span (Set.range fun i : Unknown k t ↦ MvPolynomial.X i - MvPolynomial.C (r i)) ∧
      m.IsReducedGroebnerBasis
        (Set.range fun i : Unknown k t ↦ MvPolynomial.X i - MvPolynomial.C (r i))
        (Ideal.span {f | f ∈ bilinearSystemList a b k t}) := by
  have hz := zeroLocus_algebraicClosure_bilinearSystem_eq_singleton ha b htk huniq
  exact ⟨ideal_eq_span_X_sub_C_of_isRadical_zeroLocus_algebraicClosure hrad r hz,
    isReducedGroebnerBasis_of_isRadical_zeroLocus_algebraicClosure m hrad r hz⟩

end BilinearReducedGroebner

/-! ### 2. Linearized degree-fall theorem and Reed–Solomon decoding regimes -/

section DecodingRegimes

private lemma eq_zero_of_sum_eval_eq_zero_dr {F ι : Type*} [Field F]
    (a : ι → F) (ha : Function.Injective a) (E : Finset ι) (w : ι → F)
    (hw : ∀ Q : F[X], Q.degree < E.card → ∑ l ∈ E, w l * Q.eval (a l) = 0)
    {l₀ : ι} (hl₀ : l₀ ∈ E) : w l₀ = 0 := by
  classical
  let Q : F[X] := ∏ l ∈ E.erase l₀, (Polynomial.X - Polynomial.C (a l))
  have hQ_deg : Q.degree < E.card := by
    have hcard : (E.erase l₀).card = E.card - 1 := Finset.card_erase_of_mem hl₀
    have hpos : 0 < E.card := Finset.card_pos.mpr ⟨l₀, hl₀⟩
    calc
      Q.degree ≤ ∑ _l ∈ E.erase l₀, (1 : WithBot ℕ) :=
        (Polynomial.degree_prod_le _ _).trans
          (Finset.sum_le_sum fun l _ ↦ Polynomial.degree_X_sub_C_le (a l))
      _ = ((E.erase l₀).card : WithBot ℕ) := by simp
      _ = ((E.card - 1 : ℕ) : WithBot ℕ) := by rw [hcard]
      _ < (E.card : WithBot ℕ) := Nat.cast_lt.mpr (Nat.sub_lt hpos Nat.zero_lt_one)
  have hsum := hw Q hQ_deg
  have hsingle : ∑ l ∈ E, w l * Q.eval (a l) = w l₀ * Q.eval (a l₀) := by
    rw [Finset.sum_eq_single l₀]
    · intro l hl hll₀
      have hmem : l ∈ E.erase l₀ := Finset.mem_erase.mpr ⟨hll₀, hl⟩
      have hroot : Q.eval (a l) = 0 := by
        rw [Polynomial.eval_prod]
        exact Finset.prod_eq_zero hmem (by simp)
      rw [hroot, mul_zero]
    · intro hnot
      exact absurd hl₀ hnot
  rw [hsingle] at hsum
  have hQ_ne : Q.eval (a l₀) ≠ 0 := by
    rw [Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun l hl ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hl).1.symm)
  exact (mul_eq_zero.mp hsum).resolve_right hQ_ne

/-- Under `1 ≤ k`, `1 ≤ t`, `t + k ≤ n - 1`, and an exact error set `E` of cardinality `t`
with `b l ≠ P_ground.eval (a l)` on `E` and `b l = P_ground.eval (a l)` outside `E`, the
barycentric combination of the linearized bilinear equations exhibits an `IsDegreeFall` of
degree `1` from degree `2` equations. -/
theorem isDegreeFall_linearized_elim {F : Type*} [Field F] {n : ℕ}
    {a : Fin n → F} (ha : Function.Injective a) (b : Fin n → F) {k t : ℕ}
    (hk : 1 ≤ k) (ht : 1 ≤ t) (htk : t + k ≤ n - 1)
    {P_ground : F[X]} (hP : P_ground ∈ Polynomial.degreeLT F k)
    {E : Finset (Fin n)} (hE : E.card = t)
    (hb_out : ∀ l ∉ E, b l = P_ground.eval (a l))
    (hb_in : ∀ l ∈ E, b l ≠ P_ground.eval (a l)) :
    IsDegreeFall Finset.univ
      (bilinearSystemEq a b k t)
      (fun l : Fin n ↦ MvPolynomial.C (TauCeti.grsNodalUnit ha l : F)) 1 := by
  classical
  let u : Fin n → F := fun l ↦ (TauCeti.grsNodalUnit ha l : F)
  let c₀ : F := ∑ l : Fin n, u l * (b l * a l ^ t)
  let c : Fin t → F := fun j ↦ ∑ l : Fin n, u l * (b l * a l ^ (j : ℕ))
  have hcomb : (∑ l : Fin n,
      (MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) * bilinearSystemEq a b k t l) =
      -(MvPolynomial.C c₀ + ∑ j : Fin t, MvPolynomial.C (c j) * MvPolynomial.X (Sum.inr j)) := by
    have hlin := linearized_elim_eq ha b htk
    have hsmul : ∀ l : Fin n,
        (u l : F) • bilinearSystemEq a b k t l =
          (MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) * bilinearSystemEq a b k t l :=
      fun l ↦ Algebra.smul_def _ _
    simp_rw [← hsmul]
    exact hlin
  have hdeg_le : (∑ l : Fin n,
      (MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) *
        bilinearSystemEq a b k t l).totalDegree ≤ 1 := by
    rw [hcomb]
    have hneg : ∀ p : MvPolynomial (Unknown k t) F, (-p).totalDegree = p.totalDegree :=
      fun p ↦ by simp only [MvPolynomial.totalDegree, MvPolynomial.support_neg]
    rw [hneg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.X]
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)
  have hne_zero : ∃ j : Fin t, c j ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hw : ∀ Q : F[X], Q.degree < E.card →
        ∑ l ∈ E, (u l * (b l - P_ground.eval (a l))) * Q.eval (a l) = 0 := by
      intro Q hQ
      have hQ_nat : Q.natDegree < t := by
        rw [hE] at hQ
        by_cases hQ0 : Q = 0
        · simp only [hQ0, Polynomial.natDegree_zero]
          exact ht
        · exact Nat.cast_lt.mp ((Polynomial.degree_eq_natDegree hQ0) ▸ hQ)
      have hQ_sum : Q = ∑ j ∈ Finset.range t, Polynomial.monomial j (Q.coeff j) :=
        Polynomial.as_sum_range' Q t hQ_nat
      have hinner : ∀ j < t,
          ∑ l ∈ E, u l * (b l - P_ground.eval (a l)) * a l ^ j = 0 := by
        intro j hj
        have hfull : (∑ l : Fin n, u l * (b l - P_ground.eval (a l)) * a l ^ j) =
            ∑ l ∈ E, u l * (b l - P_ground.eval (a l)) * a l ^ j := by
          rw [← Finset.sum_subset (Finset.subset_univ E)]
          intro l _ hlE
          rw [hb_out l hlE, sub_self, mul_zero, zero_mul]
        rw [← hfull]
        have hP_deg : (P_ground * Polynomial.X ^ j).degree < ↑(Fintype.card (Fin n) - 1) := by
          rw [Fintype.card_fin]
          calc
            (P_ground * Polynomial.X ^ j).degree
              ≤ P_ground.degree + (Polynomial.X ^ j : F[X]).degree :=
                Polynomial.degree_mul_le _ _
            _ = P_ground.degree + j := by rw [Polynomial.degree_X_pow]
            _ < (k : WithBot ℕ) + j :=
                WithBot.add_lt_add_right WithBot.coe_ne_bot (Polynomial.mem_degreeLT.mp hP)
            _ = ((k + j : ℕ) : WithBot ℕ) := by norm_cast
            _ < ((n - 1 : ℕ) : WithBot ℕ) := Nat.cast_lt.mpr (by omega)
        have hP_van := TauCeti.sum_grsNodalUnit_mul_eval_eq_zero ha hP_deg
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] at hP_van
        have hsplit : (∑ l : Fin n, u l * (b l - P_ground.eval (a l)) * a l ^ j) =
            c ⟨j, hj⟩ - ∑ l : Fin n, (TauCeti.grsNodalUnit ha l : F) *
              (P_ground.eval (a l) * a l ^ j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          dsimp [u, c]
          ring
        rw [hsplit, hnone ⟨j, hj⟩, hP_van, sub_self]
      have hQ_eval : ∀ x : F, Q.eval x = ∑ j ∈ Finset.range t, Q.coeff j * x ^ j := by
        intro x
        conv_lhs => rw [hQ_sum, Polynomial.eval_finsetSum]
        simp_rw [Polynomial.eval_monomial]
      calc
        ∑ l ∈ E, (u l * (b l - P_ground.eval (a l))) * Q.eval (a l)
          = ∑ l ∈ E, (u l * (b l - P_ground.eval (a l))) *
              ∑ j ∈ Finset.range t, Q.coeff j * a l ^ j := by
            simp_rw [hQ_eval]
        _ = ∑ j ∈ Finset.range t, Q.coeff j *
              ∑ l ∈ E, u l * (b l - P_ground.eval (a l)) * a l ^ j := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
            ring
        _ = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [hinner j (Finset.mem_range.mp hj), mul_zero]
    have hne : E.Nonempty := Finset.card_pos.mp (hE ▸ ht)
    obtain ⟨l₀, hl₀⟩ := hne
    have hw0 := eq_zero_of_sum_eval_eq_zero_dr a ha E
      (fun l ↦ u l * (b l - P_ground.eval (a l))) hw hl₀
    exact (mul_ne_zero (TauCeti.grsNodalUnit ha l₀).ne_zero
      (sub_ne_zero.mpr (hb_in l₀ hl₀))) hw0
  obtain ⟨j₀, hj₀⟩ := hne_zero
  have hcoeff_ne : (∑ l : Fin n,
      (MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) *
        bilinearSystemEq a b k t l).coeff (Finsupp.single (Sum.inr j₀) 1) ≠ 0 := by
    have hcoeff_add : ∀ p q : MvPolynomial (Unknown k t) F,
        (p + q).coeff (Finsupp.single (Sum.inr j₀) 1) =
          p.coeff (Finsupp.single (Sum.inr j₀) 1) +
            q.coeff (Finsupp.single (Sum.inr j₀) 1) :=
      fun p q ↦ by simp
    rw [hcomb, MvPolynomial.coeff_neg, hcoeff_add, MvPolynomial.coeff_C,
      ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)),
      zero_add, MvPolynomial.coeff_sum]
    have hsum_j : (∑ j : Fin t,
        ((MvPolynomial.C (c j) : MvPolynomial (Unknown k t) F) *
          MvPolynomial.X (Sum.inr j)).coeff (Finsupp.single (Sum.inr j₀) 1)) = c j₀ := by
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hjj₀
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.X, MvPolynomial.coeff_monomial,
          ite_eq_right (fun h ↦ hjj₀ (Sum.inr.inj (Finsupp.single_left_inj one_ne_zero |>.mp h))),
          mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ j₀) hnot
    rw [hsum_j]
    exact neg_ne_zero.mpr hj₀
  have hdeg_ge : 1 ≤ (∑ l : Fin n,
      (MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) *
        bilinearSystemEq a b k t l).totalDegree := by
    have hm_sum : (Finsupp.single (Sum.inr j₀ : Unknown k t) 1).sum (fun _ e ↦ e) = 1 :=
      Finsupp.sum_single_index rfl
    exact hm_sum ▸ MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  have hsup : 1 < (Finset.univ : Finset (Fin n)).sup fun l ↦
      ((MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) *
        bilinearSystemEq a b k t l).totalDegree := by
    have hn_pos : 0 < n := by omega
    let l₀ : Fin n := ⟨0, hn_pos⟩
    have hl₀_deg : ((MvPolynomial.C (u l₀) : MvPolynomial (Unknown k t) F) *
        bilinearSystemEq a b k t l₀).totalDegree = 2 := by
      apply le_antisymm
      · exact (MvPolynomial.totalDegree_mul _ _).trans
          (by rw [MvPolynomial.totalDegree_C, zero_add,
            totalDegree_bilinearSystemEq_eq_two a b hk ht l₀])
      · have hback : bilinearSystemEq a b k t l₀ =
            MvPolynomial.C (u l₀)⁻¹ *
              ((MvPolynomial.C (u l₀) : MvPolynomial (Unknown k t) F) *
                bilinearSystemEq a b k t l₀) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (TauCeti.grsNodalUnit ha l₀).ne_zero,
            map_one, one_mul]
        calc
          2 = (bilinearSystemEq a b k t l₀).totalDegree :=
              (totalDegree_bilinearSystemEq_eq_two a b hk ht l₀).symm
          _ ≤ (MvPolynomial.C (u l₀)⁻¹ : MvPolynomial (Unknown k t) F).totalDegree +
                ((MvPolynomial.C (u l₀) : MvPolynomial (Unknown k t) F) *
                  bilinearSystemEq a b k t l₀).totalDegree := by
              conv_lhs => rw [hback]
              exact MvPolynomial.totalDegree_mul _ _
          _ = ((MvPolynomial.C (u l₀) : MvPolynomial (Unknown k t) F) *
                bilinearSystemEq a b k t l₀).totalDegree := by
              rw [MvPolynomial.totalDegree_C, zero_add]
    exact lt_of_lt_of_le Nat.one_lt_two
      (hl₀_deg ▸ Finset.le_sup (f := fun l : Fin n ↦
        ((MvPolynomial.C (u l) : MvPolynomial (Unknown k t) F) *
          bilinearSystemEq a b k t l).totalDegree) (Finset.mem_univ l₀))
  exact ⟨Nat.zero_lt_one, le_antisymm hdeg_le hdeg_ge, hsup⟩

/-- Linear order on `Unknown k t = Fin k ⊕ Fin t` pulled back along `finSumFinEquiv`. -/
@[instance_reducible]
def linearOrderUnknown (k t : ℕ) : LinearOrder (Unknown k t) :=
  LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective

/-- `WellFoundedGT` for `linearOrderUnknown k t`, pulled back from `Fin (k + t)`. -/
theorem wellFoundedGTUnknown (k t : ℕ) :
    @WellFoundedGT (Unknown k t) (linearOrderUnknown k t).toLT :=
  let _ := linearOrderUnknown k t
  InvImage.wf (fun x : Unknown k t ↦ finSumFinEquiv x)
    (wellFounded_gt : WellFounded (· > ·))

/-- Graded reverse lexicographic monomial order on `Unknown k t = Fin k ⊕ Fin t`. -/
def unknownDegRevLex (k t : ℕ) : MonomialOrder (Unknown k t) :=
  @TauCeti.MonomialOrder.degRevLex (Unknown k t)
    (linearOrderUnknown k t) (wellFoundedGTUnknown k t)

/-- `unknownDegRevLex k t` is a graded monomial order. -/
theorem isGradedMonomialOrder_unknownDegRevLex (k t : ℕ) :
    IsGradedMonomialOrder (unknownDegRevLex k t) :=
  @isGradedMonomialOrder_degRevLex (Unknown k t)
    (linearOrderUnknown k t) (wellFoundedGTUnknown k t)

/-- Joint intended-domain verification on the `[4, 2]_7` Reed–Solomon code with `t = 1` error
(`2 t + k = 4 ≤ n`), simultaneously inhabiting codeword membership, exact error weight `1`, unique
decoding recovery, radicality and unique ground-field zero locus of the bilinear system ideal
together with its reduced Gröbner basis `{X_i}`, ground error evaluator divisibility and repaired
interpolation, and Nielsen's identities. -/
theorem rs42_unique_and_radical_groebner_regime :
    let a : Fin 4 → ZMod 7 := fun l ↦ (l : ZMod 7)
    let P_ground : (ZMod 7)[X] := 0
    let E : Finset (Fin 4) := {0}
    let b : Fin 4 → ZMod 7 := ![1, 0, 0, 0]
    let I : Ideal (MvPolynomial (Unknown 2 1) (ZMod 7)) :=
      Ideal.span {f | f ∈ bilinearSystemList a b 2 1}
    (fun l ↦ P_ground.eval (a l)) ∈ TauCeti.reedSolomonCode a 2 ∧
      (Finset.univ.filter fun l : Fin 4 ↦ b l ≠ P_ground.eval (a l)).card = 1 ∧
      (∀ (pVal : Fin 2 → ZMod 7) (lamVal : Fin 1 → ZMod 7),
        (∀ l : Fin 4,
          MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b 2 1 l) = 0) →
        pVal = 0 ∧ lamVal = 0) ∧
      I = Ideal.span
        (Set.range fun i : Unknown 2 1 ↦ MvPolynomial.X i - MvPolynomial.C (0 : ZMod 7)) ∧
      I.IsRadical ∧
      MvPolynomial.zeroLocus (ZMod 7) I = {0} ∧
      (unknownDegRevLex 2 1).IsReducedGroebnerBasis
        (Set.range fun i : Unknown 2 1 ↦ MvPolynomial.X i - MvPolynomial.C (0 : ZMod 7)) I ∧
      groundErrorLocator a E * (P_ground - lagrangeInterpPoly a b) =
        groundErrorEvaluator a b E * supportVanishingPoly a ∧
      (groundErrorEvaluator a b E).eval (a 0) =
        -(b 0 - P_ground.eval (a 0)) / (∏ j ∈ Finset.univ \ E, (a 0 - a j)) ∧
      groundErrorLocator a E ^ 2 * P_ground ^ 1 =
        ∑ i ∈ Finset.range 2,
          (groundErrorLocator a E ^ (2 - i) * groundErrorEvaluator a b E ^ i) *
            (Nat.choose 1 i : (ZMod 7)[X]) * lagrangeInterpPoly a b ^ (1 - i) *
            supportVanishingPoly a ^ i ∧
      (groundErrorLocator a E ^ 2 * P_ground ^ 2) %ₘ (supportVanishingPoly a ^ 2) =
        (∑ i ∈ Finset.range 2,
          (groundErrorLocator a E ^ (2 - i) * groundErrorEvaluator a b E ^ i) *
            (Nat.choose 2 i : (ZMod 7)[X]) * lagrangeInterpPoly a b ^ (2 - i) *
            supportVanishingPoly a ^ i) %ₘ (supportVanishingPoly a ^ 2) := by
  intro a P_ground E b I
  have ha : Function.Injective a := by decide
  have hP_deg : P_ground ∈ Polynomial.degreeLT (ZMod 7) 2 := by
    simp [P_ground]
  have hEcard : E.card = 1 := by decide
  have hb_out : ∀ l ∉ E, b l = P_ground.eval (a l) := by
    intro l hl
    fin_cases l <;> simp [E, b, P_ground] at hl ⊢
  have hb_in : ∀ l ∈ E, b l ≠ P_ground.eval (a l) := by
    intro l hl
    fin_cases l <;> simp [E, b, P_ground] at hl ⊢
  have hcode : (fun l ↦ P_ground.eval (a l)) ∈ TauCeti.reedSolomonCode a 2 :=
    TauCeti.mem_reedSolomonCode.mpr ⟨P_ground, hP_deg, fun _ ↦ rfl⟩
  have herr_card : (Finset.univ.filter fun l : Fin 4 ↦ b l ≠ P_ground.eval (a l)).card = 1 := by
    have hfilt : (Finset.univ.filter fun l : Fin 4 ↦ b l ≠ P_ground.eval (a l)) = E := by
      ext l
      fin_cases l <;> simp [E, b, P_ground]
    rw [hfilt, hEcard]
  have hP_coeff : (fun i : Fin 2 ↦ P_ground.coeff i) = 0 := by
    ext i
    simp [P_ground]
  have hLam_coeff : (fun j : Fin 1 ↦ (groundErrorLocator a E).coeff j) = 0 := by
    ext j
    fin_cases j
    simp [groundErrorLocator_def, E, a]
  have huniq_rec : ∀ (pVal : Fin 2 → ZMod 7) (lamVal : Fin 1 → ZMod 7),
      (∀ l : Fin 4,
        MvPolynomial.eval (Sum.elim pVal lamVal) (bilinearSystemEq a b 2 1 l) = 0) →
      pVal = 0 ∧ lamVal = 0 := by
    intro pVal lamVal hsol
    obtain ⟨hp, hlam⟩ := unique_recovery_of_two_mul_add_le ha b (by decide : 2 * 1 + 2 ≤ 4)
      hP_deg hEcard hb_out hb_in hsol
    exact ⟨hp.trans hP_coeff, hlam.trans hLam_coeff⟩
  have hmem_I : ∀ l : Fin 4, bilinearSystemEq a b 2 1 l ∈ I := fun l ↦
    Ideal.subset_span ((mem_bilinearSystemList a b 2 1 _).mpr ⟨l, rfl⟩)
  let p0 : MvPolynomial (Unknown 2 1) (ZMod 7) := MvPolynomial.X (Sum.inl 0)
  let p1 : MvPolynomial (Unknown 2 1) (ZMod 7) := MvPolynomial.X (Sum.inl 1)
  let lam0 : MvPolynomial (Unknown 2 1) (ZMod 7) := MvPolynomial.X (Sum.inr 0)
  have hf0 : bilinearSystemEq a b 2 1 0 = p0 * lam0 - lam0 := by
    simp [bilinearSystemEq_def, Fin.sum_univ_two, a, b, p0, lam0]
  have hf1 : bilinearSystemEq a b 2 1 1 = p0 * lam0 + p0 + p1 * lam0 + p1 := by
    simp [bilinearSystemEq_def, Fin.sum_univ_two, a, b, p0, p1, lam0]
    ring
  have hf2 : bilinearSystemEq a b 2 1 2 =
      p0 * lam0 + MvPolynomial.C 2 * p0 + MvPolynomial.C 2 * p1 * lam0 + MvPolynomial.C 4 * p1 := by
    simp [bilinearSystemEq_def, Fin.sum_univ_two, a, b, p0, p1, lam0]
    simp only [← map_pow]
    ring
  have hf3 : bilinearSystemEq a b 2 1 3 =
      p0 * lam0 + MvPolynomial.C 3 * p0 + MvPolynomial.C 3 * p1 * lam0 + MvPolynomial.C 2 * p1 := by
    simp only [Fin.isValue, bilinearSystemEq_def, Nat.reduceAdd, Fin.coe_ofNat_eq_mod,
      Nat.mod_succ, Nat.cast_ofNat, Order.lt_one_iff, Fin.val_eq_zero_iff, mul_dite, mul_one,
      Fin.sum_univ_two, ↓reduceDIte, Nat.zero_mod, add_zero, Fin.zero_eta, one_ne_zero, pow_zero,
      MvPolynomial.C_1, zero_add, pow_one, Matrix.cons_val, zero_mul, MvPolynomial.C_0, dite_eq_ite,
      ite_self, Finset.sum_const_zero, sub_zero, a, b, p0, lam0, p1]
    have h32 : (MvPolynomial.C ((3 : ZMod 7) ^ 2) :
        MvPolynomial (Unknown 2 1) (ZMod 7)) = MvPolynomial.C 2 :=
      congrArg MvPolynomial.C (by decide)
    rw [h32]
    ring
  have hp1_mem : p1 ∈ I := by
    have heq : MvPolynomial.C (4 : ZMod 7) *
        (bilinearSystemEq a b 2 1 3 - MvPolynomial.C 2 * bilinearSystemEq a b 2 1 2 +
          bilinearSystemEq a b 2 1 1) = p1 := by
      rw [hf3, hf2, hf1]
      simp only [map_ofNat]
      have h7 : (7 : MvPolynomial (Unknown 2 1) (ZMod 7)) = 0 := by
        rw [← map_ofNat (MvPolynomial.C : ZMod 7 →+* MvPolynomial (Unknown 2 1) (ZMod 7)) 7,
          show (7 : ZMod 7) = 0 by decide, map_zero]
      linear_combination -3 * p1 * h7
    rw [← heq]
    exact I.mul_mem_left _ (I.add_mem (I.sub_mem (hmem_I 3) (I.mul_mem_left _ (hmem_I 2)))
      (hmem_I 1))
  have hp0_mem : p0 ∈ I := by
    have heq : (bilinearSystemEq a b 2 1 2 - bilinearSystemEq a b 2 1 1) -
        MvPolynomial.C 3 * p1 - lam0 * p1 = p0 := by
      rw [hf2, hf1]
      simp only [map_ofNat]
      ring
    rw [← heq]
    exact I.sub_mem (I.sub_mem (I.sub_mem (hmem_I 2) (hmem_I 1)) (I.mul_mem_left _ hp1_mem))
      (I.mul_mem_left _ hp1_mem)
  have hlam0_mem : lam0 ∈ I := by
    have heq : lam0 * p0 - bilinearSystemEq a b 2 1 0 = lam0 := by
      rw [hf0]
      ring
    rw [← heq]
    exact I.sub_mem (I.mul_mem_left _ hp0_mem) (hmem_I 0)
  have hI_eq : I = Ideal.span
      (Set.range fun i : Unknown 2 1 ↦ MvPolynomial.X i - MvPolynomial.C (0 : ZMod 7)) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr fun f hf ↦ ?_
      obtain ⟨l, rfl⟩ := (mem_bilinearSystemList a b 2 1 f).mp hf
      rw [SetLike.mem_coe, mem_ideal_span_X_sub_C_iff_eval_eq_zero]
      have h0_eq : (0 : Unknown 2 1 → ZMod 7) =
          Sum.elim (fun i : Fin 2 ↦ P_ground.coeff i)
            (fun j : Fin 1 ↦ (groundErrorLocator a E).coeff j) := by
        rw [hP_coeff, hLam_coeff]
        ext u
        cases u <;> rfl
      change MvPolynomial.eval (0 : Unknown 2 1 → ZMod 7) _ = 0
      rw [h0_eq]
      exact eval_bilinearSystemEq_eq_zero_of_poly hP_deg hEcard hb_out l
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      dsimp only
      rw [SetLike.mem_coe, map_zero, sub_zero]
      rcases i with i | j
      · fin_cases i
        · exact hp0_mem
        · exact hp1_mem
      · fin_cases j
        exact hlam0_mem
  have hI_rad : I.IsRadical := by
    intro x ⟨m, hxm⟩
    rw [hI_eq, mem_ideal_span_X_sub_C_iff_eval_eq_zero] at hxm ⊢
    rw [map_pow] at hxm
    induction m with
    | zero => simp at hxm
    | succ m ih =>
      rw [pow_succ] at hxm
      rcases mul_eq_zero.mp hxm with h | h
      · exact ih h
      · exact h
  have hI_zero : MvPolynomial.zeroLocus (ZMod 7) I = {0} := by
    ext x
    simp only [Set.mem_singleton_iff, MvPolynomial.mem_zeroLocus_iff]
    constructor
    · intro hx
      ext i
      have hmem : MvPolynomial.X i - MvPolynomial.C (0 : ZMod 7) ∈ I :=
        hI_eq ▸ Ideal.subset_span ⟨i, rfl⟩
      have h0 := hx _ hmem
      simpa using h0
    · rintro rfl p hp
      rw [hI_eq, mem_ideal_span_X_sub_C_iff_eval_eq_zero] at hp
      rw [aeval_eq_eval_dr]
      exact hp
  have hI_gb := (isReducedGroebnerBasis_bilinearSystem_of_isRadical_unique ha b
    (by decide : 1 + 2 ≤ 4) (unknownDegRevLex 2 1) hI_rad hI_zero).2
  have hkey := groundErrorEvaluator_mul_supportVanishingPoly ha b hP_deg
    (hEcard ▸ (by decide : 1 + 2 ≤ 4)) hb_out
  have heval0 := eval_groundErrorEvaluator_mem ha b hkey (Finset.mem_singleton_self (0 : Fin 4))
  have hnielsen1 := nielsen_identity_lt (groundErrorLocator a E) P_ground
    (lagrangeInterpPoly a b) (groundErrorEvaluator a b E) (supportVanishingPoly a)
    hkey (by decide : 1 ≤ 2)
  have hnielsen2 := nielsen_identity_mod_ge (groundErrorLocator a E) P_ground
    (lagrangeInterpPoly a b) (groundErrorEvaluator a b E) (supportVanishingPoly a)
    (monic_supportVanishingPoly a) hkey (by decide : 1 ≤ 2) (by decide : 2 ≤ 2)
  exact ⟨hcode, herr_card, huniq_rec, hI_eq, hI_rad, hI_zero, hI_gb, hkey, heval0,
    hnielsen1, hnielsen2⟩

/-- Evaluation support `a_l = l (mod 11)` on `Fin 8`. -/
def rs83Support : Fin 8 → ZMod 11 := fun l ↦ (l : ZMod 11)

/-- Injectivity of `rs83Support`. -/
theorem rs83Support_injective : Function.Injective rs83Support := by
  decide

/-- Message polynomial `2 + 5 X + 3 X^2` of degree `< 3` over `ZMod 11`. -/
def rs83MessagePoly : (ZMod 11)[X] :=
  Polynomial.C 2 + Polynomial.C 5 * Polynomial.X + Polynomial.C 3 * Polynomial.X ^ 2

/-- `rs83MessagePoly` belongs to `Polynomial.degreeLT (ZMod 11) 3`. -/
theorem mem_degreeLT_rs83MessagePoly :
    rs83MessagePoly ∈ Polynomial.degreeLT (ZMod 11) 3 := by
  rw [Polynomial.mem_degreeLT, rs83MessagePoly]
  compute_degree!

/-- Transmitted codeword in `TauCeti.reedSolomonCode rs83Support 3`. -/
def rs83Codeword : Fin 8 → ZMod 11 :=
  fun l ↦ rs83MessagePoly.eval (rs83Support l)

/-- Error positions `{1, 3, 6}` of cardinality `t = 3` (strictly above the unique decoding
radius `⌊(8 - 3) / 2⌋ = 2`). -/
def rs83ErrorPos : Finset (Fin 8) := {1, 3, 6}

/-- Received word differing from `rs83Codeword` by `4` at each position in `rs83ErrorPos`. -/
def rs83Received : Fin 8 → ZMod 11 :=
  fun l ↦ if l ∈ rs83ErrorPos then rs83Codeword l + 4 else rs83Codeword l

/-- Joint intended-domain verification on the `[8, 3]_{11}` Reed–Solomon code with `t = 3` errors
(strictly above the unique decoding radius `2`), simultaneously inhabiting codeword membership,
bilinear solution annihilation, degree-`1` linearized degree fall, `D = 2` Sudan elimination,
`D = 3` high-degree and `D = 4` mixed identities, and `M_{2, 2}` quotient ideal membership. -/
theorem rs83_beyond_unique_regime :
    rs83Codeword ∈ TauCeti.reedSolomonCode rs83Support 3 ∧
      (Finset.univ.filter fun l : Fin 8 ↦ rs83Received l ≠ rs83Codeword l).card = 3 ∧
      (∀ l : Fin 8,
        MvPolynomial.eval
          (Sum.elim (fun i : Fin 3 ↦ rs83MessagePoly.coeff i)
            (fun j : Fin 3 ↦ (groundErrorLocator rs83Support rs83ErrorPos).coeff j))
          (bilinearSystemEq rs83Support rs83Received 3 3 l) = 0) ∧
      IsDegreeFall Finset.univ
        (bilinearSystemEq rs83Support rs83Received 3 3)
        (fun l : Fin 8 ↦ MvPolynomial.C (TauCeti.grsNodalUnit rs83Support_injective l : ZMod 11))
        1 ∧
      (∀ u : ℕ, 3 + (3 - 1) * 1 + 1 ≤ u → u ≤ 7 →
        (sudanPoly (ZMod 11) rs83Support rs83Received 3 3 1).coeff u ∈
          dGroebnerSpan (unknownDegRevLex 3 3) 2
            (bilinearSystemList rs83Support rs83Received 3 3)) ∧
      coeffInIdeal (chiPolyHigh (ZMod 11) rs83Support rs83Received 3 3 2 4)
        (dGroebnerSpan (unknownDegRevLex 3 3) 3
          (bilinearSystemList rs83Support rs83Received 3 3)) ∧
      coeffInIdeal
        (chiPoly (ZMod 11) rs83Support rs83Received 3 3 2 4 *
            chiPoly (ZMod 11) rs83Support rs83Received 3 3 1 2 -
          chiPoly (ZMod 11) rs83Support rs83Received 3 3 3 6)
        (dGroebnerSpan (unknownDegRevLex 3 3) 4
          (bilinearSystemList rs83Support rs83Received 3 3)) ∧
      coeffInIdeal (mPoly (ZMod 11) rs83Support rs83Received 3 3 2 2)
        (dGroebnerSpan (unknownDegRevLex 3 3) 3
          (bilinearSystemList rs83Support rs83Received 3 3)) := by
  have hcode : rs83Codeword ∈ TauCeti.reedSolomonCode rs83Support 3 :=
    TauCeti.mem_reedSolomonCode.mpr
      ⟨rs83MessagePoly, mem_degreeLT_rs83MessagePoly, fun _ ↦ rfl⟩
  have hEcard : rs83ErrorPos.card = 3 := by decide
  have h4ne : (4 : ZMod 11) ≠ 0 := by decide
  have herr_card :
      (Finset.univ.filter fun l : Fin 8 ↦ rs83Received l ≠ rs83Codeword l).card = 3 := by
    have hfilt : (Finset.univ.filter fun l : Fin 8 ↦ rs83Received l ≠ rs83Codeword l) =
        rs83ErrorPos := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [rs83Received]
      by_cases hl : l ∈ rs83ErrorPos
      · simp [hl, h4ne]
      · simp [hl]
    rw [hfilt, hEcard]
  have hb_out : ∀ l ∉ rs83ErrorPos,
      rs83Received l = rs83MessagePoly.eval (rs83Support l) := by
    intro l hl
    simp [rs83Received, hl, rs83Codeword]
  have hb_in : ∀ l ∈ rs83ErrorPos,
      rs83Received l ≠ rs83MessagePoly.eval (rs83Support l) := by
    intro l hl
    simp [rs83Received, hl, rs83Codeword, h4ne]
  have hbilin := eval_bilinearSystemEq_eq_zero_of_poly mem_degreeLT_rs83MessagePoly hEcard hb_out
  have hdegfall := isDegreeFall_linearized_elim rs83Support_injective rs83Received
    (by decide : 1 ≤ 3) (by decide : 1 ≤ 3) (by decide : 3 + 3 ≤ 8 - 1)
    mem_degreeLT_rs83MessagePoly hEcard hb_out hb_in
  have hm := isGradedMonomialOrder_unknownDegRevLex 3 3
  have hq1 : 1 ≤ sudanMaxPower 8 3 3 := by decide
  have hq2 : 4 ≤ powerMaxIndex 8 3 3 2 := by decide
  have hq1' : 2 ≤ powerMaxIndex 8 3 3 1 := by decide
  have hq2_sub : 2 ≤ powerMaxIndex 8 3 3 (2 - 1) := by decide
  exact ⟨hcode, herr_card, hbilin, hdegfall,
    fun u hu1 hu2 ↦ mem_dGroebnerSpan_two_coeff_sudanPoly rs83Support_injective rs83Received
      (by decide : 2 ≤ 3) hm le_rfl hq1 hu1 hu2,
    coeffInIdeal_chiPolyHigh rs83Support_injective rs83Received
      (by decide : 2 ≤ 3) (by decide : 3 + 3 ≤ 8) hm (by decide : 1 ≤ 2) hq2,
    coeffInIdeal_chiPoly_mixed rs83Support_injective rs83Received
      (by decide : 2 ≤ 3) (by decide : 3 + 3 ≤ 8) hm
      (by decide : 1 ≤ 2) (by decide : 1 ≤ 1) hq2 hq1',
    coeffInIdeal_mPoly rs83Support_injective rs83Received
      (by decide : 2 ≤ 3) (by decide : 3 + 3 ≤ 8) hm le_rfl hq2_sub⟩

/-- Decoding regime on `[6, 3]_7` with `t = 3` errors strictly beyond Sudan's `D = 2` bound:
the `D = 2` index interval `⟦t + (k - 1) j + 1, n - 1⟧ = ⟦6, 5⟧` is empty for every
`1 ≤ j ≤ sudanMaxPower 6 3 3`, whereas at `s = 2` (`D = 3`) `powerMaxIndex 6 3 3 2 = 2` and both
`chiPolyHigh` (`u = 2`) and `mPoly` (`M_{2, 1}`) lie in
`dGroebnerSpan (unknownDegRevLex 3 3) 3`. -/
theorem rs63_beyond_sudan_regime :
    (¬ ∃ j u : ℕ, 1 ≤ j ∧ j ≤ sudanMaxPower 6 3 3 ∧ 3 + (3 - 1) * j + 1 ≤ u ∧ u ≤ 6 - 1) ∧
      (∀ (a b : Fin 6 → ZMod 7), Function.Injective a →
        coeffInIdeal (chiPolyHigh (ZMod 7) a b 3 3 2 2)
          (dGroebnerSpan (unknownDegRevLex 3 3) 3 (bilinearSystemList a b 3 3)) ∧
        coeffInIdeal (mPoly (ZMod 7) a b 3 3 2 1)
          (dGroebnerSpan (unknownDegRevLex 3 3) 3 (bilinearSystemList a b 3 3))) := by
  refine ⟨?_, fun a b ha ↦ ?_⟩
  · rintro ⟨j, u, hj1, hjq, hu1, hu2⟩
    have hq : sudanMaxPower 6 3 3 = 1 := by decide
    have hj : j = 1 := by omega
    subst hj
    omega
  have hm := isGradedMonomialOrder_unknownDegRevLex 3 3
  exact ⟨coeffInIdeal_chiPolyHigh ha b (by decide : 2 ≤ 3) (by decide : 3 + 3 ≤ 6) hm
      (by decide : 1 ≤ 2) (by decide : 2 ≤ powerMaxIndex 6 3 3 2),
    coeffInIdeal_mPoly ha b (by decide : 2 ≤ 3) (by decide : 3 + 3 ≤ 6) hm
      le_rfl (by decide : 1 ≤ powerMaxIndex 6 3 3 (2 - 1))⟩

end DecodingRegimes

end Papers.arxiv_2102_02544
