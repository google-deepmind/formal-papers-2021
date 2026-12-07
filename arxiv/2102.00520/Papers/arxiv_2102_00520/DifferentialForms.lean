module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edileno de Almeida Santos, Sergio
   Rodrigues, "Positive characteristic Darboux-Jouanolou integrability of differential forms",
   arXiv:2102.00520v1, https://arxiv.org/abs/2102.00520v1, DOI:
   https://doi.org/10.1016/j.jpaa.2022.107195. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_00520.Defs

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import TauCeti.RingTheory.MvPolynomial.Cartier

/-!
# Differential Constant Spans and $p$-Bases

This module formalizes the differential-constant spans and Brion–Kumar $p$-basis decompositions
from Section 2 of `main.tex` inside `namespace Papers.arxiv_2102_00520`:

1. **Differential constants as $K$-spans (Definition 2.1, `main.tex:199-210`)**: in
   characteristic $p > 0$, `polyDiffConstants` ($K[z^p]$) and `ratDiffConstants` ($K(z^p)$) equal
   the $K$-linear spans of $\{G^p\}$ and $\{g^p\}$, respectively.
2. **Coordinate bases and Brion–Kumar finiteness (Proposition 2.2, `main.tex:234-244`)**: the
   $p$-monomials $z^I$ ($0 \le I_j < p$) form a $K[z^p]$-basis of $K[z]$ and a $K(z^p)$-basis of
   $K(z)$, yielding `K(z) ≃ₗ[K(z^p)] (PMonomialIndex p n → K(z^p))` and
   `Module.finrank (ratDiffConstants K n p) K(z) = p ^ n`.

## Main declarations

* `Papers.arxiv_2102_00520.polyDiffConstants_eq_span_pow`,
  `Papers.arxiv_2102_00520.ratDiffConstants_eq_span_pow`
* `Papers.arxiv_2102_00520.existsUnique_poly_pMonomial_decomp`,
  `Papers.arxiv_2102_00520.linearIndependent_ratPMonomials`,
  `Papers.arxiv_2102_00520.ratPBasis`,
  `Papers.arxiv_2102_00520.finrank_ratDiffConstants`
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field

section PolyAndRatSpans

variable (K : Type*) [Field K] (n p : ℕ)

/-- Every rational function in `K(z)` can be written as `algebraMap P / algebraMap Q` with
`Q ≠ 0`. -/
theorem frac_surj (f : FractionRing (MvPolynomial (Fin n) K)) :
    ∃ P Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧
      f = algebraMap (MvPolynomial (Fin n) K) _ P /
        algebraMap (MvPolynomial (Fin n) K) _ Q := by
  obtain ⟨⟨P, ⟨Q, hQ⟩⟩, hf⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (Fin n) K)) f
  have hQ0 : Q ≠ 0 := nonZeroDivisors.ne_zero hQ
  have hQ' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q ≠ 0 :=
    fun h ↦ hQ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
  exact ⟨P, Q, hQ0, (eq_div_iff hQ').mpr hf⟩

private lemma pow_mem_polyDiffConstants [Fact p.Prime] [CharP K p]
    (G : MvPolynomial (Fin n) K) :
    G ^ p ∈ polyDiffConstants K n p := by
  rw [mem_polyDiffConstants_iff]
  induction G using MvPolynomial.induction_on' with
  | monomial d a =>
    refine ⟨MvPolynomial.monomial d (a ^ p), ?_⟩
    rw [MvPolynomial.expand_monomial, MvPolynomial.monomial_pow]
  | add f g ihf ihg =>
    obtain ⟨Qf, hQf⟩ := ihf
    obtain ⟨Qg, hQg⟩ := ihg
    refine ⟨Qf + Qg, ?_⟩
    rw [map_add, hQf, hQg, add_pow_char]

private lemma expand_eq_sum_C_mul_pow (M : MvPolynomial (Fin n) K) :
    MvPolynomial.expand p M =
      ∑ d ∈ M.support, MvPolynomial.C (M.coeff d) * (MvPolynomial.monomial d (1 : K)) ^ p := by
  conv_lhs => rw [MvPolynomial.as_sum M]
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.expand_C, Finsupp.prod, map_prod]
  have hprod : (∏ i ∈ d.support, MvPolynomial.expand p ((X i : MvPolynomial (Fin n) K) ^ d i)) =
      (MvPolynomial.monomial d (1 : K)) ^ p := by
    rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_eq, map_one, one_mul,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun i _ ↦ by simp)]
    rw [← Finset.prod_subset (Finset.subset_univ d.support)
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_pow, MvPolynomial.expand_X, ← pow_mul, Finsupp.smul_apply, smul_eq_mul]
  rw [hprod]

/-- Over a field `K` of prime characteristic `p`, `polyDiffConstants K n p` coincides as a
`K`-submodule with the `K`-linear span of `{G^p : G ∈ K[z]}` (`main.tex:208`). -/
theorem polyDiffConstants_eq_span_pow [Fact p.Prime] [CharP K p] :
    (polyDiffConstants K n p).toSubmodule =
      Submodule.span K { F : MvPolynomial (Fin n) K | ∃ G, F = G ^ p } := by
  apply le_antisymm
  · rintro F hF
    rw [Subalgebra.mem_toSubmodule, mem_polyDiffConstants_iff] at hF
    obtain ⟨Q, rfl⟩ := hF
    rw [expand_eq_sum_C_mul_pow]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    rw [MvPolynomial.C_eq_algebraMap, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨MvPolynomial.monomial d 1, rfl⟩)
  · rw [Submodule.span_le]
    rintro F ⟨G, rfl⟩
    exact pow_mem_polyDiffConstants K n p G

private lemma pow_mem_ratDiffConstants [Fact p.Prime] [CharP K p]
    (g : FractionRing (MvPolynomial (Fin n) K)) :
    g ^ p ∈ ratDiffConstants K n p := by
  obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n g
  obtain ⟨P', hP'⟩ := (mem_polyDiffConstants_iff K n p).mp (pow_mem_polyDiffConstants K n p P)
  obtain ⟨Q', hQ'⟩ := (mem_polyDiffConstants_iff K n p).mp (pow_mem_polyDiffConstants K n p Q)
  rw [mem_ratDiffConstants_iff]
  refine ⟨algebraMap (MvPolynomial (Fin n) K) _ P' /
      algebraMap (MvPolynomial (Fin n) K) _ Q', ?_⟩
  rw [map_div₀, ratExpandHom_algebraMap, ratExpandHom_algebraMap, hP', hQ', div_pow, ← map_pow,
    ← map_pow]

/-- Over a field `K` of prime characteristic `p`, `ratDiffConstants K n p` coincides as a
`K`-subspace of `K(z)` with the `K`-linear span of `{g^p : g ∈ K(z)}` (`main.tex:208`). -/
theorem ratDiffConstants_eq_span_pow [Fact p.Prime] [CharP K p] :
    Subalgebra.toSubmodule
        { (ratDiffConstants K n p).toSubring with
          algebraMap_mem' := algebraMap_mem_ratDiffConstants K n p } =
      Submodule.span K
        { f : FractionRing (MvPolynomial (Fin n) K) | ∃ g, f = g ^ p } := by
  apply le_antisymm
  · rintro f hf
    change f ∈ ratDiffConstants K n p at hf
    rw [mem_ratDiffConstants_iff] at hf
    obtain ⟨g, rfl⟩ := hf
    obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n g
    rw [map_div₀, ratExpandHom_algebraMap, ratExpandHom_algebraMap]
    set EQ := MvPolynomial.expand p Q
    have hEQ0 : EQ ≠ 0 := fun h ↦ hQ0 (MvPolynomial.expand_injective (NeZero.pos p)
      (by simpa [EQ] using h))
    have hEQ' : algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) EQ ≠ 0 :=
      fun h ↦ hEQ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
    have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel (Nat.Prime.pos Fact.out)
    have hpow : (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) EQ) ^ p =
        (algebraMap (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) EQ) ^ (p - 1) *
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) EQ := by
      rw [← pow_succ, hp1]
    have heq : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (MvPolynomial.expand p P) /
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) EQ =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (MvPolynomial.expand p (P * Q ^ (p - 1))) /
          (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) EQ) ^ p := by
      rw [map_mul, map_pow, map_mul, map_pow, hpow]
      change _ = (_ * (algebraMap _ _ EQ) ^ (p - 1)) / _
      field_simp [hEQ']
    rw [heq, expand_eq_sum_C_mul_pow K n p (P * Q ^ (p - 1)), map_sum, div_eq_mul_inv,
      Finset.sum_mul]
    refine Submodule.sum_mem _ fun d _ ↦ ?_
    rw [map_mul, MvPolynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)),
      ← Algebra.smul_def, smul_mul_assoc, ← div_eq_mul_inv, map_pow, ← div_pow]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rw [Submodule.span_le]
    rintro f ⟨g, rfl⟩
    exact pow_mem_ratDiffConstants K n p g

end PolyAndRatSpans

section PBasisAndBrionKumar

variable (K : Type*) [Field K] (n p : ℕ)

/-- Expression of `pMonomialPoly m` as `MvPolynomial.monomial` of the `Fin n →₀ Fin p` index. -/
theorem pMonomialPoly_eq_monomial [NeZero p] (m : PMonomialIndex p n) :
    pMonomialPoly (R := K) m =
      MvPolynomial.monomial ((Finsupp.equivFunOnFinite.symm m).mapRange Fin.val (Fin.val_zero p))
        (1 : K) := by
  rw [pMonomialPoly_def, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ by simp)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Finsupp.mapRange_apply]

/-- Every polynomial `F ∈ K[z]` decomposes uniquely over `K[z^p]` in the `p`-monomial basis. -/
theorem existsUnique_poly_pMonomial_decomp [NeZero p] (F : MvPolynomial (Fin n) K) :
    ∃! c : PMonomialIndex p n → MvPolynomial (Fin n) K,
      F = ∑ m : PMonomialIndex p n, MvPolynomial.expand p (c m) * pMonomialPoly (R := K) m := by
  let r : PMonomialIndex p n → Fin n →₀ ℕ :=
    fun m ↦ (Finsupp.equivFunOnFinite.symm m).mapRange Fin.val (Fin.val_zero p)
  have hr_lt : ∀ m i, r m i < p := fun m i ↦ by simp [r]
  have hr_inj : Function.Injective r := by
    intro m₁ m₂ hm
    ext i
    have hi := DFunLike.congr_fun hm i
    dsimp [r] at hi
    exact hi
  refine ⟨fun m ↦ MvPolynomial.cartier K p (r m) F, ?_, ?_⟩
  · dsimp only
    symm
    rw [← Finsupp.equivFunOnFinite.sum_comp]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).trans
      (MvPolynomial.sum_monomial_mul_expand_cartier (n := p) F)
    rw [mul_comm, pMonomialPoly_eq_monomial, Equiv.symm_apply_apply]
    simp only [r, Equiv.symm_apply_apply]
  · intro c hc
    ext m d
    have hcart := congrArg (MvPolynomial.cartier K p (r m)) hc
    rw [map_sum] at hcart
    have hterm : ∀ m' : PMonomialIndex p n,
        MvPolynomial.cartier K p (r m)
            (MvPolynomial.expand p (c m') * pMonomialPoly (R := K) m') =
          if m' = m then c m else 0 := by
      intro m'
      rw [MvPolynomial.cartier_expand_mul (hr := hr_lt m), pMonomialPoly_eq_monomial]
      change c m' * MvPolynomial.cartier K p (r m) (MvPolynomial.monomial (r m') 1) = _
      have hzero : r m' = p • (0 : Fin n →₀ ℕ) + r m' := by simp
      rw [hzero, TauCeti.MvPolynomial.cartier_monomial_nsmul_add (hr := hr_lt m)
        (hs := hr_lt m')]
      by_cases hm' : m' = m
      · subst hm'
        simp [MvPolynomial.monomial_zero']
      · have hne : r m' ≠ r m := fun h ↦ hm' (hr_inj h)
        simp [hne, hm']
    simp_rw [hterm] at hcart
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ m) h)] at hcart
    exact congrArg (fun g ↦ g.coeff d) hcart.symm

/-- Linear independence of the `p`-monomials in `K(z)` over `K(z^p)` (`ratDiffConstants`). -/
theorem linearIndependent_ratPMonomials [NeZero p] :
    LinearIndependent (ratDiffConstants K n p)
      (fun m : PMonomialIndex p n ↦
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (pMonomialPoly (R := K) m)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc m hm
  have hc' : ∀ i : PMonomialIndex p n, ∃ P Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧
      (c i : FractionRing (MvPolynomial (Fin n) K)) =
        algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.expand p P) /
          algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.expand p Q) := by
    intro i
    obtain ⟨g, hg⟩ := (mem_ratDiffConstants_iff K n p).mp (c i).2
    obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n g
    rw [map_div₀, ratExpandHom_algebraMap, ratExpandHom_algebraMap] at hg
    exact ⟨P, Q, hQ0, hg.symm⟩
  choose P Q hQ0 hPQ using hc'
  set D : MvPolynomial (Fin n) K := ∏ i ∈ s, Q i
  have hmul := congrArg (fun x ↦
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.expand p D) * x) hc
  rw [mul_zero, Finset.mul_sum] at hmul
  have hpoly_zero :
      (∑ i ∈ s, MvPolynomial.expand p (P i * ∏ j ∈ s.erase i, Q j) * pMonomialPoly (R := K) i) =
        0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K))
    rw [map_zero, map_sum, ← hmul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change _ = algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.expand p D) *
      ((c i : FractionRing (MvPolynomial (Fin n) K)) *
        algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) i))
    have hQi0 : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.expand p (Q i)) ≠ 0 :=
      fun h ↦ hQ0 i (MvPolynomial.expand_injective (NeZero.pos p)
        (IsFractionRing.injective (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h)))
    have hDsplit : D = Q i * ∏ j ∈ s.erase i, Q j := (Finset.mul_prod_erase s Q hi).symm
    rw [hDsplit, hPQ i]
    simp only [map_mul]
    field_simp [hQi0]
  let d : PMonomialIndex p n → MvPolynomial (Fin n) K :=
    fun i ↦ if i ∈ s then P i * ∏ j ∈ s.erase i, Q j else 0
  have hsum_all :
      (∑ i : PMonomialIndex p n, MvPolynomial.expand p (d i) * pMonomialPoly (R := K) i) = 0 := by
    have hsub := Finset.sum_subset (Finset.subset_univ s)
      (f := fun i ↦ MvPolynomial.expand p (d i) * pMonomialPoly (R := K) i)
      (fun i _ hi ↦ by
        dsimp [d]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), map_zero, zero_mul])
    rw [← hsub, ← hpoly_zero]
    refine Finset.sum_congr rfl fun i hi ↦ by
      dsimp [d]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]
  have hzero_sum : (0 : MvPolynomial (Fin n) K) =
      ∑ i : PMonomialIndex p n, MvPolynomial.expand p ((fun _ ↦ 0) i) *
        pMonomialPoly (R := K) i := by
    simp
  have hu := (existsUnique_poly_pMonomial_decomp K n p 0).unique hzero_sum hsum_all.symm
  have hu_all : ∀ i, d i = 0 := fun i ↦ (congrFun hu i).symm
  have hm0 : P m * ∏ j ∈ s.erase m, Q j = 0 := by simpa [d, hm] using hu_all m
  have hprod0 : (∏ j ∈ s.erase m, Q j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ hQ0 j
  have hPm0 : P m = 0 := (mul_eq_zero.mp hm0).resolve_right hprod0
  apply Subtype.ext
  change (c m : FractionRing (MvPolynomial (Fin n) K)) = 0
  rw [hPQ m, hPm0, map_zero, map_zero, zero_div]

/-- Spanning property of the `p`-monomials in `K(z)` over `K(z^p)` (`ratDiffConstants`) in
characteristic `p > 0` (Proposition 2.2, `main.tex:234-244`). -/
theorem span_ratPMonomials_eq_top [Fact p.Prime] [CharP K p] :
    Submodule.span (ratDiffConstants K n p)
        (Set.range fun m : PMonomialIndex p n ↦
          algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
            (pMonomialPoly (R := K) m)) = ⊤ := by
  rw [eq_top_iff]
  rintro f -
  obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n f
  obtain ⟨c, hc, -⟩ := existsUnique_poly_pMonomial_decomp K n p (Q ^ (p - 1) * P)
  have hQ' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q ≠ 0 :=
    fun h ↦ hQ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
  have hp1 : (p - 1) + 1 = p := Nat.sub_add_cancel (Nat.Prime.pos Fact.out)
  have hQp : (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q) ^ p =
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q) ^ (p - 1) *
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q := by
    rw [← pow_succ, hp1]
  have hf_eq : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P /
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q =
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q)⁻¹ ^ p *
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
          (Q ^ (p - 1) * P) := by
    rw [inv_pow, map_mul, map_pow, hQp]
    field_simp [hQ']
  rw [hf_eq, hc, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [map_mul, ← mul_assoc]
  have hmem : (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q)⁻¹ ^
      p * algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (MvPolynomial.expand p (c m)) ∈ ratDiffConstants K n p := by
    refine (ratDiffConstants K n p).mul_mem (pow_mem_ratDiffConstants K n p _) ?_
    rw [mem_ratDiffConstants_iff]
    exact ⟨algebraMap (MvPolynomial (Fin n) K) _ (c m), ratExpandHom_algebraMap K n p (c m)⟩
  exact Submodule.smul_mem _ (⟨_, hmem⟩ : ratDiffConstants K n p) (Submodule.subset_span ⟨m, rfl⟩)

/-- Canonical `K(z^p)`-basis of `K(z)` given by the `p`-monomials `z₁^{i₁} ⋯ zₙ^{iₙ}` with
`0 ≤ iⱼ < p` (Proposition 2.2, `main.tex:234-244`, Brion–Kumar Lemma 1.1.1). -/
noncomputable def ratPBasis [Fact p.Prime] [CharP K p] :
    Module.Basis (PMonomialIndex p n) (ratDiffConstants K n p)
      (FractionRing (MvPolynomial (Fin n) K)) :=
  Module.Basis.mk (linearIndependent_ratPMonomials K n p)
    (le_of_eq (span_ratPMonomials_eq_top K n p).symm)

@[simp]
theorem ratPBasis_apply [Fact p.Prime] [CharP K p] (m : PMonomialIndex p n) :
    ratPBasis K n p m =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
        (pMonomialPoly (R := K) m) :=
  Module.Basis.mk_apply _ _ m

/-- `K(z)` is finite-dimensional over `K(z^p)` of dimension `p ^ n`
(Proposition 2.2, `main.tex:234-236`). -/
theorem finite_ratDiffConstants [Fact p.Prime] [CharP K p] :
    FiniteDimensional (ratDiffConstants K n p) (FractionRing (MvPolynomial (Fin n) K)) :=
  Module.Finite.of_basis (ratPBasis K n p)

/-- Dimension formula `dim_{K(z^p)} K(z) = p ^ n` (Proposition 2.2, `main.tex:235`). -/
theorem finrank_ratDiffConstants [Fact p.Prime] [CharP K p] :
    Module.finrank (ratDiffConstants K n p) (FractionRing (MvPolynomial (Fin n) K)) = p ^ n := by
  rw [Module.finrank_eq_card_basis (ratPBasis K n p), card_pMonomialIndex]

/-- Linear isomorphism `K(z) ≃ₗ[K(z^p)] (PMonomialIndex p n → K(z^p))`
(Proposition 2.2, `main.tex:235`). -/
noncomputable def ratEquivPMonomialFun [Fact p.Prime] [CharP K p] :
    FractionRing (MvPolynomial (Fin n) K) ≃ₗ[ratDiffConstants K n p]
      (PMonomialIndex p n → ratDiffConstants K n p) :=
  (ratPBasis K n p).equivFun

end PBasisAndBrionKumar

end Papers.arxiv_2102_00520
