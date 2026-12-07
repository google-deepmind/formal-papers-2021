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

public import Papers.arxiv_2102_00520.FormSpacesAndCofactors
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.LaurentSeries

import PaperLib.FieldTheory.RatFunc.Derivative
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import TauCeti.LinearAlgebra.Basis.SumExtend
import TauCeti.LinearAlgebra.ExteriorPower.Decomposable

/-!
# Logarithmic $1$-Forms, Residues, Jouanolou Independence, and Tangent Forms

Formalizes Section 3 (`main.tex:368-470`, `arXiv:2102.00520v1`) in
`namespace Papers.arxiv_2102_00520`: closedness of logarithmic $1$-forms (`deRhamDiff_polyDlog`,
`deRhamDiff_eq_zero_of_isLogarithmicOneForm`, `deRhamDiff_eq_zero_of_isConstLogarithmicOneForm`,
Definition 3.1), Nullstellensatz (`lang_nullstellensatz`, Theorem 3.2), ratio criterion
(`distinctIrreds_iff_div_notMem_range`, Remark 3.4), Jouanolou independence
(`jouanolou_linearIndependent_charZero`, `jouanolou_linearIndependent_of_D_ne_zero`, Lemma 3.3,
`main.tex:387-396`) and imperfect-field sharpness (`jouanolou_disproof_imperfect`, Remark 3.7),
perfect/imperfect criterion (`irreducible_D_ne_zero_of_perfect`,
`imperfect_irreducible_D_eq_zero`, Remark 3.7), residue refutation and repair
(`lemma_residuo_disproof`, `residuo_eq_zero_of_mem_powerSeries`, Lemma 3.5, `main.tex:404-409`),
logarithmic dependence (`not_linearIndependent_ratDiffConstants_of_lt`,
`lemma_logaritmicas_disproof`, Lemma 3.6, `main.tex:413-422`), and tangent wedge factorization
(`tangentOneForms_wedge_eq`, Lemma 3.9, `main.tex:456-470`).
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial
open scoped Polynomial

section ClosedLogForms

variable (K : Type*) [Field K] (n : ℕ)

/-- Every logarithmic differential `dF / F` (`polyDlog K n F`) is de Rham closed
(`main.tex:375`). -/
theorem deRhamDiff_polyDlog (F : MvPolynomial (Fin n) K) :
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (polyDlog K n F)) = 0 := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let x : S := algebraMap (MvPolynomial (Fin n) K) S F
  rw [polyDlog_def]
  change KaehlerDifferential.deRhamDiff K S
    (ExteriorAlgebra.ι S (x⁻¹ • KaehlerDifferential.D K S x)) = 0
  by_cases hx : x = 0
  · rw [hx, inv_zero, zero_smul, map_zero, map_zero]
  · have hinv : KaehlerDifferential.D K S x⁻¹ = -(x⁻¹ ^ 2) • KaehlerDifferential.D K S x := by
      have hleib := congrArg (KaehlerDifferential.D K S) (mul_inv_cancel₀ hx)
      rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hleib
      have hsmul := congrArg (x⁻¹ • ·) hleib
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hx, one_smul, smul_zero,
        ← pow_two] at hsmul
      exact (eq_neg_of_add_eq_zero_left hsmul).trans (neg_smul _ _).symm
    rw [map_smul, KaehlerDifferential.deRhamDiff_smul, KaehlerDifferential.deRhamDiff_ι_D,
      smul_zero, add_zero, hinv, map_smul, smul_mul_assoc, ExteriorAlgebra.ι_sq_zero, smul_zero]

/-- In prime characteristic `p`, every `∂`-logarithmic `1`-form `η` is closed (`main.tex:375`). -/
theorem deRhamDiff_eq_zero_of_isLogarithmicOneForm (p : ℕ) [Fact p.Prime] [CharP K p]
    {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]} (hη : IsLogarithmicOneForm K n p η) :
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ η) = 0 := by
  rw [isLogarithmicOneForm_iff] at hη
  obtain ⟨m, F, lam, -, hlam, rfl⟩ := hη
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [map_smul, KaehlerDifferential.deRhamDiff_smul,
    D_rat_eq_zero_of_mem_ratDiffConstants K n p (hlam i), map_zero, zero_mul, zero_add,
    deRhamDiff_polyDlog, smul_zero]

/-- Every constant-coefficient logarithmic `1`-form `η` over any field `K` is closed. -/
theorem deRhamDiff_eq_zero_of_isConstLogarithmicOneForm
    {η : Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]} (hη : IsConstLogarithmicOneForm K n η) :
    KaehlerDifferential.deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ η) = 0 := by
  rw [isConstLogarithmicOneForm_iff] at hη
  obtain ⟨m, F, lam, -, rfl⟩ := hη
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  let S := FractionRing (MvPolynomial (Fin n) K)
  have hsmul : ExteriorAlgebra.ι S (lam i • polyDlog K n (F i)) =
      lam i • ExteriorAlgebra.ι S (polyDlog K n (F i)) :=
    LinearMap.map_smul_of_tower (ExteriorAlgebra.ι S) (lam i) (polyDlog K n (F i))
  rw [hsmul, map_smul, deRhamDiff_polyDlog, smul_zero]

end ClosedLogForms

private lemma uniqueAlgEquiv_X_zero {K : Type*} [CommSemiring K] :
    MvPolynomial.uniqueAlgEquiv K (Fin 1) (X (0 : Fin 1)) = Polynomial.X := by
  rw [← Polynomial.monomial_one_one_eq_X]
  change MvPolynomial.uniqueAlgEquiv K (Fin 1)
    (MvPolynomial.monomial (Finsupp.single (0 : Fin 1) 1) 1) = _
  rw [MvPolynomial.uniqueAlgEquiv_monomial]; simp

private lemma irreducible_X_pow_sub_C_of_not_pow {K : Type*} [Field K] {p : ℕ}
    (hp : p.Prime) {lam : K} (hlam : ¬ ∃ a : K, a ^ p = lam) :
    Irreducible (X (0 : Fin 1) ^ p - MvPolynomial.C lam : MvPolynomial (Fin 1) K) := by
  let e : MvPolynomial (Fin 1) K ≃ₐ[K] K[X] := MvPolynomial.uniqueAlgEquiv K (Fin 1)
  have he : e (X (0 : Fin 1) ^ p - MvPolynomial.C lam) = Polynomial.X ^ p - Polynomial.C lam := by
    rw [map_sub, map_pow, uniqueAlgEquiv_X_zero, MvPolynomial.C_eq_algebraMap, e.commutes,
      Polynomial.algebraMap_eq]
  rw [← MulEquiv.irreducible_iff e, he]
  exact irreducible_X_pow_sub_C_of_prime hp fun b hb ↦ hlam ⟨b, hb⟩

section NullstellensatzAndJouanolou

variable (K : Type*) [Field K] (n : ℕ)

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma totalDegree_eq_zero_iff_C (F : MvPolynomial (Fin n) K) :
    F.totalDegree = 0 ↔ ∃ c : K, F = MvPolynomial.C c := by
  constructor
  · intro h; refine ⟨F.coeff 0, ?_⟩
    ext d; by_cases hd : d = 0
    · simp [hd]
    · have hnotin : d ∉ F.support := fun hm ↦ by
        have hle := MvPolynomial.le_totalDegree hm
        rw [h, Nat.le_zero, Finsupp.sum, Finset.sum_eq_zero_iff] at hle
        exact hd (Finsupp.ext fun i ↦
          if hi : i ∈ d.support then hle i hi else Finsupp.notMem_support_iff.mp hi)
      rw [MvPolynomial.notMem_support_iff.mp hnotin, MvPolynomial.coeff_C,
        ite_eq_right fun h0 ↦ absurd h0.symm hd]
  · rintro ⟨c, rfl⟩; exact MvPolynomial.totalDegree_C c

private lemma isUnit_mvPolynomial_iff_C (u : MvPolynomial (Fin n) K) :
    IsUnit u ↔ ∃ c : K, c ≠ 0 ∧ u = MvPolynomial.C c := by
  constructor
  · intro hu; obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hdeg : u.totalDegree + v.totalDegree = 0 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain hu.ne_zero (fun h0 ↦ by simp [h0] at hv),
        hv, MvPolynomial.totalDegree_one]
    obtain ⟨c, rfl⟩ :=
      (totalDegree_eq_zero_iff_C K n u).mp (Nat.eq_zero_of_add_eq_zero_right hdeg)
    exact ⟨c, fun hc ↦ hu.ne_zero (by simp [hc]), rfl⟩
  · rintro ⟨c, hc0, rfl⟩
    exact isUnit_iff_exists_inv.mpr
      ⟨MvPolynomial.C c⁻¹, by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩

/-- Hilbert's Nullstellensatz (Theorem 3.2, `main.tex:381-383`): if `P` vanishes on the zero
locus of `I` in `(AlgebraicClosure K)^n`, then `P ^ m ∈ I` for some `m > 0`. -/
theorem lang_nullstellensatz (I : Ideal (MvPolynomial (Fin n) K))
    (P : MvPolynomial (Fin n) K)
    (hP : ∀ x ∈ MvPolynomial.zeroLocus (AlgebraicClosure K) I, MvPolynomial.aeval x P = 0) :
    ∃ m : ℕ, 0 < m ∧ P ^ m ∈ I := by
  have hmem : P ∈ I.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure K),
      MvPolynomial.mem_vanishingIdeal_iff]
    exact hP
  obtain ⟨m, hm⟩ := Ideal.mem_radical_iff.mp hmem
  rcases m with _ | m
  · exact ⟨1, Nat.one_pos, by simpa using I.mul_mem_left P hm⟩
  · exact ⟨m + 1, Nat.succ_pos m, hm⟩

/-- Two irreducible polynomials in `K[z]` are distinct (non-associate) iff their ratio `P / Q` is
not a constant in `K` (Remark 3.4, `main.tex:398-400`). -/
theorem distinctIrreds_iff_div_notMem_range {P Q : MvPolynomial (Fin n) K}
    (hP : Irreducible P) (hQ : Irreducible Q) :
    DistinctIrreds K n P Q ↔
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P /
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) Q) ∉
        Set.range (algebraMap K (FractionRing (MvPolynomial (Fin n) K))) := by
  rw [distinctIrreds_iff, not_iff_not]
  let S := FractionRing (MvPolynomial (Fin n) K)
  let ι : MvPolynomial (Fin n) K →+* S := algebraMap (MvPolynomial (Fin n) K) S
  have hQ0 : ι Q ≠ 0 := fun h ↦ hQ.ne_zero (IsFractionRing.injective _ S (by simpa [ι] using h))
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨c, hc0, huc⟩ :=
      (isUnit_mvPolynomial_iff_C K n (u : MvPolynomial (Fin n) K)).mp u.isUnit
    have hPQ : P * MvPolynomial.C c = Q := by simpa [huc] using hu
    refine ⟨c⁻¹, ?_⟩
    rw [eq_div_iff hQ0, ← hPQ, map_mul, MvPolynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) S, mul_left_comm, ← map_mul,
      inv_mul_cancel₀ hc0, map_one, mul_one]
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero, eq_comm, div_eq_zero_iff] at hc
      exact hc.elim (fun h ↦ hP.ne_zero (IsFractionRing.injective _ S (by simpa [ι] using h))) hQ0
    have hPQ : Q * MvPolynomial.C c = P := by
      apply IsFractionRing.injective (MvPolynomial (Fin n) K) S
      rw [map_mul, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) S, mul_comm]
      exact (eq_div_iff hQ0).mp hc
    obtain ⟨u, hu⟩ :=
      (isUnit_mvPolynomial_iff_C K n (MvPolynomial.C c⁻¹)).mpr ⟨c⁻¹, inv_ne_zero hc0, rfl⟩
    refine ⟨u, ?_⟩
    change P * (u : MvPolynomial (Fin n) K) = Q
    rw [hu, ← hPQ, mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, mul_one]

/-- Arbitrary-characteristic generalization of Jouanolou's lemma (Lemma 3.3, `main.tex:387-396`):
over any field `K`, the logarithmic `1`-forms `dFᵢ / Fᵢ` of pairwise distinct irreducible
polynomials with `dFᵢ ≠ 0` are `K`-linearly independent in `Ω^1_{K(z)/K}`. -/
theorem jouanolou_linearIndependent_of_D_ne_zero {m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K)
    (hIrr : ∀ i, Irreducible (F i))
    (hDist : ∀ i j, i ≠ j → DistinctIrreds K n (F i) (F j))
    (hD : ∀ i, KaehlerDifferential.D K (MvPolynomial (Fin n) K) (F i) ≠ 0) :
    LinearIndependent K (fun i ↦ polyDlog K n (F i)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro c hc i; by_contra hci
  obtain ⟨j, hj⟩ : ∃ j : Fin n, MvPolynomial.pderiv j (F i) ≠ 0 := by
    by_contra hnone; push Not at hnone
    exact hD i ((D_poly_eq_zero_iff_forall_pderiv K n (F i)).mpr hnone)
  let S := FractionRing (MvPolynomial (Fin n) K)
  let ι : MvPolynomial (Fin n) K →+* S := algebraMap (MvPolynomial (Fin n) K) S
  have hF0 : ∀ k, ι (F k) ≠ 0 :=
    fun k hk ↦ (hIrr k).ne_zero (IsFractionRing.injective _ S (by simpa [ι] using hk))
  have hrepr := congrArg (fun ω ↦ (ratKaehlerBasis K n).repr ω j) hc
  rw [map_zero, Finsupp.zero_apply, map_sum, finsupp_sum_apply] at hrepr
  have hterm : ∀ k : Fin m, (ratKaehlerBasis K n).repr (c k • polyDlog K n (F k)) j =
      ι (MvPolynomial.C (c k) * MvPolynomial.pderiv j (F k)) / ι (F k) := fun k ↦ by
    have hsmul : (c k • polyDlog K n (F k) : Ω[S⁄K]) =
        (algebraMap K S (c k) * (ι (F k))⁻¹) • KaehlerDifferential.D K S (ι (F k)) := by
      rw [polyDlog_def, ← algebraMap_smul S (c k), smul_smul]
    rw [hsmul, map_smul, Finsupp.smul_apply, smul_eq_mul, ratKaehlerBasis_repr_D_algebraMap,
      map_mul, MvPolynomial.C_eq_algebraMap,
      ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) S, div_eq_mul_inv]; ring
  simp_rw [hterm] at hrepr
  have hclear := congrArg (ι (∏ l : Fin m, F l) * ·) hrepr
  rw [mul_zero, Finset.mul_sum] at hclear
  have hpoly_zero : (∑ k : Fin m, MvPolynomial.C (c k) *
      (∏ l ∈ Finset.univ.erase k, F l) * MvPolynomial.pderiv j (F k)) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) K) S
    rw [map_zero, map_sum, ← hclear]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ι _ = ι (∏ l : Fin m, F l) * _
    rw [← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k), map_mul, map_mul, map_mul,
      map_mul]
    field_simp [hF0 k]
  have hdvd_rhs : F i ∣ MvPolynomial.C (c i) * (∏ l ∈ Finset.univ.erase i, F l) *
      MvPolynomial.pderiv j (F i) := by
    have hsplit := hpoly_zero
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ MvPolynomial.C (c k) *
      (∏ l ∈ Finset.univ.erase k, F l) * MvPolynomial.pderiv j (F k))
      (Finset.mem_univ i)] at hsplit
    rw [eq_neg_of_add_eq_zero_left hsplit]
    refine dvd_neg.mpr (Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem F (Finset.mem_erase.mpr
        ⟨(Finset.ne_of_mem_erase hk).symm, Finset.mem_univ i⟩)) _) _)
  have hdvd_prod : F i ∣ (∏ l ∈ Finset.univ.erase i, F l) * MvPolynomial.pderiv j (F i) :=
    ((isUnit_mvPolynomial_iff_C K n _).mpr ⟨c i, hci, rfl⟩).dvd_mul_left.mp
      (by rwa [mul_assoc] at hdvd_rhs)
  have hprime : Prime (F i) := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hIrr i)
  have hnot_prod : ¬ F i ∣ ∏ l ∈ Finset.univ.erase i, F l := by
    have aux : ∀ s : Finset (Fin m), i ∉ s → ¬ F i ∣ ∏ l ∈ s, F l := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using hprime.not_dvd_one
      | @insert x s hxs ih =>
        rw [Finset.prod_insert hxs]; intro hdiv
        rcases hprime.dvd_or_dvd hdiv with hix | his
        · exact (distinctIrreds_iff K n).mp
            (hDist i x (fun h ↦ hs (h ▸ Finset.mem_insert_self x s)))
            ((hIrr i).associated_of_dvd (hIrr x) hix)
        · exact ih (fun hi ↦ hs (Finset.mem_insert_of_mem hi)) his
    exact aux _ (Finset.notMem_erase i Finset.univ)
  obtain ⟨Q, hQ⟩ := (hprime.dvd_or_dvd hdvd_prod).resolve_left hnot_prod
  have hQ0 : Q ≠ 0 := fun h0 ↦ hj (by simp [hQ, h0])
  have hdeg_pos : 1 ≤ (F i).totalDegree := by
    by_contra hlt
    obtain ⟨a, ha⟩ := (totalDegree_eq_zero_iff_C K n (F i)).mp (Nat.lt_one_iff.mp (not_le.mp hlt))
    exact hj (by simp [ha])
  have hdeg_mul : (MvPolynomial.pderiv j (F i)).totalDegree = (F i).totalDegree + Q.totalDegree :=
    by rw [hQ, MvPolynomial.totalDegree_mul_of_isDomain (hIrr i).ne_zero hQ0]
  have hdeg_le := pderiv_totalDegree_le K n j (F i)
  omega

/-- Jouanolou's lemma (Lemma 3.3, `main.tex:387-396`) over any characteristic-`0` field `K`. -/
theorem jouanolou_linearIndependent_charZero [CharZero K] {m : ℕ}
    (F : Fin m → MvPolynomial (Fin n) K)
    (hIrr : ∀ i, Irreducible (F i))
    (hDist : ∀ i j, i ≠ j → DistinctIrreds K n (F i) (F j)) :
    LinearIndependent K (fun i ↦ polyDlog K n (F i)) := by
  refine jouanolou_linearIndependent_of_D_ne_zero K n F hIrr hDist fun i hDi ↦ ?_
  obtain ⟨c, hc⟩ := (D_poly_eq_zero_iff_charZero K n (F i)).mp hDi
  exact (hIrr i).not_isUnit ((isUnit_mvPolynomial_iff_C K n (F i)).mpr
    ⟨c, fun h0 ↦ (hIrr i).ne_zero (by simp [← hc, h0]), hc.symm⟩)


private lemma expand_eq_map_frobenius_symm_pow {p : ℕ} [Fact p.Prime] [CharP K p]
    [PerfectRing K p] (Q : MvPolynomial (Fin n) K) :
    MvPolynomial.expand p Q =
      (MvPolynomial.map ((frobeniusEquiv K p).symm : K →+* K) Q) ^ p := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.map_monomial, MvPolynomial.monomial_pow,
      RingHom.coe_coe, frobeniusEquiv_symm_pow_p]
  | add f g ihf ihg => rw [map_add, map_add, add_pow_char, ihf, ihg]

/-- If `K` is a perfect field, then every irreducible polynomial `F ∈ K[z]` satisfies `dF ≠ 0`
(Remark 3.7, `main.tex:424-425`). -/
theorem irreducible_D_ne_zero_of_perfect [PerfectField K]
    {F : MvPolynomial (Fin n) K} (hF : Irreducible F) :
    KaehlerDifferential.D K (MvPolynomial (Fin n) K) F ≠ 0 := by
  intro hD
  rcases CharP.char_is_prime_or_zero K (ringChar K) with hp | hz
  · have : Fact (ringChar K).Prime := ⟨hp⟩
    have : CharP K (ringChar K) := ringChar.charP K
    obtain ⟨Q, rfl⟩ := (mem_polyDiffConstants_iff K n (ringChar K)).mp
      ((D_poly_eq_zero_iff K n (ringChar K) F).mp hD)
    rw [expand_eq_map_frobenius_symm_pow K n Q] at hF
    set G := MvPolynomial.map ((frobeniusEquiv K (ringChar K)).symm : K →+* K) Q
    have htwo : 2 ≤ ringChar K := hp.two_le
    have hsplit : G ^ ringChar K = G * G ^ (ringChar K - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ringChar K), pow_succ']
    rw [hsplit] at hF
    rcases hF.isUnit_or_isUnit rfl with hu | hu
    · exact hF.not_isUnit (by rw [← hsplit]; exact hu.pow _)
    · exact hF.not_isUnit (by
        rw [← hsplit]; exact (isUnit_of_dvd_unit (dvd_pow_self G (by omega)) hu).pow _)
  · have : CharP K 0 := ringChar.eq_iff.mp hz
    have : CharZero K := CharP.charP_to_charZero K
    obtain ⟨c, hc⟩ := (D_poly_eq_zero_iff_charZero K n F).mp hD
    exact hF.not_isUnit ((isUnit_mvPolynomial_iff_C K n F).mpr
      ⟨c, fun h0 ↦ hF.ne_zero (by simp [← hc, h0]), hc.symm⟩)

/-- Over an imperfect field `K` of prime characteristic `p`, there exists `λ ∈ K` that is not a
`p`-th power, and `P = x₀^p - λ ∈ K[x₀]` is irreducible with `dP = 0`
(Remark 3.7, `main.tex:425-426`). -/
theorem imperfect_irreducible_D_eq_zero (p : ℕ) [Fact p.Prime] [CharP K p]
    (hK : ¬ PerfectField K) :
    ∃ lam : K, (¬ ∃ a : K, a ^ p = lam) ∧
      Irreducible (X (0 : Fin 1) ^ p - MvPolynomial.C lam) ∧
      KaehlerDifferential.D K (MvPolynomial (Fin 1) K)
        (X (0 : Fin 1) ^ p - MvPolynomial.C lam) = 0 := by
  have hex : ∃ lam : K, ¬ ∃ a : K, a ^ p = lam := by
    by_contra hnone; push Not at hnone
    have : PerfectRing K p := PerfectRing.ofSurjective K p hnone
    exact hK (PerfectRing.toPerfectField K p)
  obtain ⟨lam, hlam⟩ := hex
  refine ⟨lam, hlam, irreducible_X_pow_sub_C_of_not_pow Fact.out hlam, ?_⟩
  rw [D_poly_eq_zero_iff_forall_pderiv, Fin.forall_fin_one, map_sub, MvPolynomial.pderiv_C,
    sub_zero, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self, mul_one,
    CharP.cast_eq_zero, zero_mul]

end NullstellensatzAndJouanolou

section CounterexamplesAndResiduo

open MvPolynomial
open scoped Polynomial

private lemma two_eq_zero_of_char2 (R : Type*) [AddMonoidWithOne R] [CharP R 2] :
    (2 : R) = 0 := by
  rw [← Nat.cast_two, CharP.cast_eq_zero]

/-- Concrete imperfect-field sharpness example over `K = RatFunc (ZMod 2)` illustrating
Remark 3.7 (`main.tex:424-426`) and showing why the characteristic-`0` scope at `main.tex:385`
for Lemma 3.3 (`main.tex:387-396`), or the `dFᵢ ≠ 0` hypothesis of
`jouanolou_linearIndependent_of_D_ne_zero`, cannot be dropped: `P = X 0 ^ 2 - C RatFunc.X` is
irreducible yet `dP = 0`, so `polyDlog` vanishes and the singleton family fails to be
`K`-linearly independent. -/
theorem jouanolou_disproof_imperfect :
    let P : MvPolynomial (Fin 1) (RatFunc (ZMod 2)) := X 0 ^ 2 - C RatFunc.X
    Irreducible P ∧
      KaehlerDifferential.D (RatFunc (ZMod 2)) (MvPolynomial (Fin 1) (RatFunc (ZMod 2))) P = 0 ∧
      polyDlog (RatFunc (ZMod 2)) 1 P = 0 ∧
      ¬ LinearIndependent (RatFunc (ZMod 2))
          (fun _ : Fin 1 ↦ polyDlog (RatFunc (ZMod 2)) 1 P) := by
  intro P
  have hnot_sq : ¬ ∃ g : RatFunc (ZMod 2), g ^ 2 = RatFunc.X := by
    rintro ⟨g, hg⟩; have hderiv := congrArg RatFunc.deriv hg
    rw [RatFunc.deriv_pow, RatFunc.deriv_X, CharP.cast_eq_zero, zero_mul, zero_mul] at hderiv
    exact zero_ne_one hderiv
  have hIrr : Irreducible P := irreducible_X_pow_sub_C_of_not_pow Nat.prime_two hnot_sq
  have hD : KaehlerDifferential.D (RatFunc (ZMod 2))
      (MvPolynomial (Fin 1) (RatFunc (ZMod 2))) P = 0 := by
    rw [D_poly_eq_zero_iff_forall_pderiv, Fin.forall_fin_one]
    have hp : MvPolynomial.pderiv (0 : Fin 1) P =
        (2 : MvPolynomial (Fin 1) (RatFunc (ZMod 2))) * X 0 := by simp [P]
    rw [hp, two_eq_zero_of_char2 (MvPolynomial (Fin 1) (RatFunc (ZMod 2))), zero_mul]
  have hdlog : polyDlog (RatFunc (ZMod 2)) 1 P = 0 := by
    let f := IsScalarTower.toAlgHom (RatFunc (ZMod 2))
      (MvPolynomial (Fin 1) (RatFunc (ZMod 2)))
      (FractionRing (MvPolynomial (Fin 1) (RatFunc (ZMod 2))))
    rw [polyDlog_def]
    change (algebraMap _ _ P)⁻¹ • KaehlerDifferential.D (RatFunc (ZMod 2)) _ (f P) = 0
    rw [← KaehlerDifferential.mapSemilinear_D f P, hD, map_zero, smul_zero]
  refine ⟨hIrr, hD, hdlog, fun hlin ↦ hlin.ne_zero (0 : Fin 1) hdlog⟩

section Residuo

open scoped RatFunc

/-- Refutation of Lemma 3.5 (`main.tex:404-409`): over `K = ZMod 2`,
`G = X + 1` satisfies `G(0) ≠ 0`, `α = X ^ (-2)` is a square in `RatFunc (ZMod 2)`, yet the
Laurent coefficient at `-1` (the residue at `0`) of `α * G' / G` equals `1 ≠ 0`. -/
theorem lemma_residuo_disproof :
    let G : (ZMod 2)[X] := Polynomial.X + 1
    let α : RatFunc (ZMod 2) := (RatFunc.X : RatFunc (ZMod 2)) ^ (-2 : ℤ)
    G.eval 0 ≠ 0 ∧
      (∃ g : RatFunc (ZMod 2), α = g ^ 2) ∧
      HahnSeries.coeff
        ((α * (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G.derivative /
          algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G) : RatFunc (ZMod 2)) :
          LaurentSeries (ZMod 2)) (-1) = 1 ∧
      HahnSeries.coeff
        ((α * (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G.derivative /
          algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G) : RatFunc (ZMod 2)) :
          LaurentSeries (ZMod 2)) (-1) ≠ 0 := by
  intro G α
  obtain ⟨u, hu_val⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp :
    IsUnit (PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries (ZMod 2))))
  have hcoeff0 : PowerSeries.coeff 0 (u⁻¹ : (PowerSeries (ZMod 2))ˣ).val = 1 := by
    have hmul := congrArg (PowerSeries.coeff 0) u.mul_inv
    rw [hu_val, one_add_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_one] at hmul
    simpa using hmul
  have hcoeff1 : PowerSeries.coeff 1 (u⁻¹ : (PowerSeries (ZMod 2))ˣ).val = 1 := by
    have hmul := congrArg (PowerSeries.coeff 1) u.mul_inv
    rw [hu_val, one_add_mul, map_add, PowerSeries.coeff_succ_X_mul 0, hcoeff0,
      PowerSeries.coeff_one] at hmul
    simp only [one_ne_zero, ↓reduceIte] at hmul
    rw [eq_neg_of_add_eq_zero_left hmul]; decide
  have hG_inv : ((algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G : RatFunc (ZMod 2)) :
      LaurentSeries (ZMod 2))⁻¹ =
      (((u⁻¹ : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
      (by simp [G, hu_val, add_comm] : (G : PowerSeries (ZMod 2)) = u),
      ← PowerSeries.coe_mul, Units.mul_inv, PowerSeries.coe_one]
  have hα_ls : (α : LaurentSeries (ZMod 2)) = HahnSeries.single (-2 : ℤ) (1 : ZMod 2) := by
    change algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2))
      ((RatFunc.X : RatFunc (ZMod 2)) ^ (-2 : ℤ)) = _
    rw [map_zpow₀]
    change (algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) RatFunc.X) ^ (-2 : ℤ) = _
    rw [RatFunc.coe_X, ← RatFunc.single_zpow]
  let q : LaurentSeries (ZMod 2) :=
    ((α * (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G.derivative /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G) : RatFunc (ZMod 2)) : LaurentSeries (ZMod 2))
  have hprod : q = HahnSeries.single (-2 : ℤ) (1 : ZMod 2) *
      (((u⁻¹ : (PowerSeries (ZMod 2))ˣ) : PowerSeries (ZMod 2)) : LaurentSeries (ZMod 2)) := by
    change algebraMap (RatFunc (ZMod 2)) (LaurentSeries (ZMod 2)) _ = _
    rw [map_mul, map_div₀, show G.derivative = 1 by simp [G], map_one, map_one, one_div]
    change (α : LaurentSeries (ZMod 2)) * ((algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) G :
      RatFunc (ZMod 2)) : LaurentSeries (ZMod 2))⁻¹ = _
    rw [hα_ls, hG_inv]
  have hres : HahnSeries.coeff q (-1) = 1 := by
    rw [hprod, HahnSeries.coeff_single_mul, one_mul,
      show (-1 : ℤ) - (-2 : ℤ) = 1 by decide, PowerSeries.coeff_coe]
    simp [hcoeff1]
  exact ⟨by simp [G], ⟨(RatFunc.X : RatFunc (ZMod 2))⁻¹, by simp [α, zpow_neg, inv_pow]⟩,
    hres, by rw [hres]; exact one_ne_zero⟩

/-- Sharp repair of Lemma 3.5 (`main.tex:404-409`): for any field `K`,
`G ∈ K[X]` with `G(0) ≠ 0`, and `α ∈ K(X)` regular at `0` (in the image of `PowerSeries K`), the
Laurent coefficient at `-1` of `α * G' / G` is `0`. -/
theorem residuo_eq_zero_of_mem_powerSeries {K : Type*} [Field K] {G : K[X]}
    (hG : G.eval 0 ≠ 0) {α : RatFunc K}
    (hα : ∃ α₀ : PowerSeries K, (α : LaurentSeries K) = (α₀ : LaurentSeries K)) :
    HahnSeries.coeff
      ((α * (algebraMap K[X] (RatFunc K) G.derivative / algebraMap K[X] (RatFunc K) G) :
        RatFunc K) : LaurentSeries K) (-1) = 0 := by
  obtain ⟨α₀, hα₀⟩ := hα
  have hconst : PowerSeries.constantCoeff (G : PowerSeries K) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]; exact hG
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (Ne.isUnit hconst)
  have hG_inv : ((algebraMap K[X] (RatFunc K) G : RatFunc K) : LaurentSeries K)⁻¹ =
      (((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) : LaurentSeries K) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe, ← hu, ← PowerSeries.coe_mul,
      Units.mul_inv, PowerSeries.coe_one]
  let q : LaurentSeries K := ((α * (algebraMap K[X] (RatFunc K) G.derivative /
    algebraMap K[X] (RatFunc K) G) : RatFunc K) : LaurentSeries K)
  have hprod : q = ((α₀ * (G.derivative : PowerSeries K) *
      ((u⁻¹ : (PowerSeries K)ˣ) : PowerSeries K) : PowerSeries K) : LaurentSeries K) := by
    change algebraMap (RatFunc K) (LaurentSeries K) _ = _
    rw [map_mul, map_div₀, div_eq_mul_inv]
    change (α : LaurentSeries K) * (((algebraMap K[X] (RatFunc K) G.derivative : RatFunc K) :
      LaurentSeries K) * ((algebraMap K[X] (RatFunc K) G : RatFunc K) : LaurentSeries K)⁻¹) = _
    rw [hα₀, hG_inv, ← RatFunc.coePolynomial_eq_algebraMap, ← RatFunc.coe_coe,
      PowerSeries.coe_mul, PowerSeries.coe_mul, mul_assoc]
  change HahnSeries.coeff q (-1) = 0
  rw [hprod, PowerSeries.coeff_coe, ite_eq_left (by decide : (-1 : ℤ) < 0)]

end Residuo

section Logaritmicas

variable (K : Type*) [Field K] (n p : ℕ)

/-- Dimension obstruction refuting Lemma 3.6 (`main.tex:413-422`): since
`Ω^1_{K(z)/K}` has `K(z^p)`-dimension `n * p ^ n`, any family of `m > n * p ^ n` rational
`1`-forms is `K(z^p)`-linearly dependent. -/
theorem not_linearIndependent_ratDiffConstants_of_lt {m : ℕ} [Fact p.Prime] [CharP K p]
    (hm : n * p ^ n < m)
    (v : Fin m → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) :
    ¬ LinearIndependent (ratDiffConstants K n p) v := by
  intro hv
  let S := FractionRing (MvPolynomial (Fin n) K)
  let _ : Module.Finite (ratDiffConstants K n p) S := finite_ratDiffConstants K n p
  let e : Ω[S⁄K] ≃ₗ[ratDiffConstants K n p] (Fin n → S) :=
    ((ratKaehlerBasis K n).equivFun).restrictScalars (ratDiffConstants K n p)
  have hfin : Module.finrank (ratDiffConstants K n p) Ω[S⁄K] = n * p ^ n := by
    rw [LinearEquiv.finrank_eq e,
      Module.finrank_pi_fintype (R := ratDiffConstants K n p) (M := fun _ : Fin n ↦ S),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_ratDiffConstants]
  have _ : Module.Finite (ratDiffConstants K n p) Ω[S⁄K] := Module.Finite.equiv e.symm
  have hle := hv.fintype_card_le_finrank
  rw [Fintype.card_fin, hfin] at hle; omega

end Logaritmicas

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v, hv⟩
  rcases v with _ | _ | v
  · exact Or.inl rfl
  · exact Or.inr rfl
  · simp at hv

private lemma zmod2_X_sq_add_X_add_one_irr :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ fun x hx ↦ ?_
  · have hdeg : (Polynomial.X ^ 2 + Polynomial.X + (1 : (ZMod 2)[X])).natDegree = 2 := by
      rw [← Polynomial.C_1, Polynomial.natDegree_add_C,
        Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
    rw [hdeg]; decide
  · rw [Polynomial.IsRoot] at hx
    rcases zmod2_eq_zero_or_one x with rfl | rfl
    · simp at hx
    · have : (1 + 1 + 1 : ZMod 2) = 1 := by decide
      simp [this] at hx

private lemma zmod2_logaritmicas_ids :
    ((X (0 : Fin 1) ^ 4 + 1 : MvPolynomial (Fin 1) (ZMod 2)) =
      (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) * (X 0 + 1)) ∧
    ((X (0 : Fin 1) ^ 4 + X 0 ^ 2 + 1 : MvPolynomial (Fin 1) (ZMod 2)) =
      (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 + 1)) ∧
    ((X (0 : Fin 1) ^ 3 + (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) + (X 0 ^ 2 + X 0 + 1) :
      MvPolynomial (Fin 1) (ZMod 2)) = 0) := by
  have htwo := two_eq_zero_of_char2 (MvPolynomial (Fin 1) (ZMod 2))
  refine ⟨?_, ?_, ?_⟩
  · calc (X (0 : Fin 1) ^ 4 + 1 : MvPolynomial (Fin 1) (ZMod 2))
        = X 0 ^ 4 + 1 + 2 * (X 0 ^ 3 + X 0 ^ 2 + X 0) := by rw [htwo, zero_mul, add_zero]
      _ = (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) * (X 0 + 1) := by ring
  · calc (X (0 : Fin 1) ^ 4 + X 0 ^ 2 + 1 : MvPolynomial (Fin 1) (ZMod 2))
        = X 0 ^ 4 + X 0 ^ 2 + 1 + 2 * (X 0 ^ 3 + X 0 ^ 2 + X 0) := by
          rw [htwo, zero_mul, add_zero]
      _ = (X 0 ^ 2 + X 0 + 1) * (X 0 ^ 2 + X 0 + 1) := by ring
  · calc (X (0 : Fin 1) ^ 3 + (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) +
        (X 0 ^ 2 + X 0 + 1) : MvPolynomial (Fin 1) (ZMod 2))
        = 2 * (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) := by ring
      _ = 0 := by rw [htwo, zero_mul]

/-- Concrete refutation of Lemma 3.6 (`main.tex:413-422`) over `ZMod 2`,
`n = 1`, `p = 2`: `F = ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1]` are pairwise distinct non-`∂`-constant
irreducibles whose logarithmic differentials admit a nontrivial `K(z^2)`-linear relation. -/
theorem lemma_logaritmicas_disproof :
    let F : Fin 3 → MvPolynomial (Fin 1) (ZMod 2) :=
      ![X 0, X 0 + 1, X 0 ^ 2 + X 0 + 1]
    let lam : Fin 3 → FractionRing (MvPolynomial (Fin 1) (ZMod 2)) :=
      ![algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 4),
        algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 4 + 1),
        algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 4 + X 0 ^ 2 + 1)]
    (∀ i, Irreducible (F i)) ∧
      (∀ i j, i ≠ j → DistinctIrreds (ZMod 2) 1 (F i) (F j)) ∧
      (∀ i, KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) (F i) ≠ 0) ∧
      (∀ i, F i ∉ polyDiffConstants (ZMod 2) 1 2) ∧
      (∀ i, lam i ∈ ratDiffConstants (ZMod 2) 1 2) ∧
      lam ≠ 0 ∧
      (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 1 (F i)) = 0 ∧
      ¬ LinearIndependent (ratDiffConstants (ZMod 2) 1 2)
          (fun i ↦ polyDlog (ZMod 2) 1 (F i)) := by
  intro F lam
  let e : MvPolynomial (Fin 1) (ZMod 2) ≃ₐ[ZMod 2] (ZMod 2)[X] :=
    MvPolynomial.uniqueAlgEquiv (ZMod 2) (Fin 1)
  have htwo := two_eq_zero_of_char2 (MvPolynomial (Fin 1) (ZMod 2))
  have hIrr : ∀ i, Irreducible (F i) := fun i ↦ by
    rw [← MulEquiv.irreducible_iff e]; fin_cases i
    · simpa [F, e, uniqueAlgEquiv_X_zero] using
        (Polynomial.irreducible_X : Irreducible (Polynomial.X : (ZMod 2)[X]))
    · have hn : (-1 : ZMod 2) = 1 := by decide
      have he1 : e (F 1) = Polynomial.X - Polynomial.C (1 : ZMod 2) := by
        rw [show F 1 = X 0 + 1 from rfl, map_add, map_one, uniqueAlgEquiv_X_zero,
          sub_eq_add_neg, ← Polynomial.C_neg, hn, Polynomial.C_1]
      dsimp; rw [he1]; exact Polynomial.irreducible_X_sub_C 1
    · have he2 : e (F 2) = Polynomial.X ^ 2 + Polynomial.X + 1 := by
        rw [show F 2 = X 0 ^ 2 + X 0 + 1 from rfl, map_add, map_add, map_pow, map_one,
          uniqueAlgEquiv_X_zero]
      dsimp; rw [he2]; exact zmod2_X_sq_add_X_add_one_irr
  have hDist : ∀ i j, i ≠ j → DistinctIrreds (ZMod 2) 1 (F i) (F j) := by
    intro i j hij; rw [distinctIrreds_iff]; rintro ⟨u, hu⟩
    obtain ⟨c, hc0, huc⟩ :=
      (isUnit_mvPolynomial_iff_C (ZMod 2) 1 (u : MvPolynomial (Fin 1) (ZMod 2))).mp u.isUnit
    have heq : F i = F j := by
      simpa [huc, (zmod2_eq_zero_or_one c).resolve_left hc0] using hu
    have h0 := congrArg (MvPolynomial.eval fun _ ↦ (0 : ZMod 2)) heq
    have h1 := congrArg (MvPolynomial.eval fun _ ↦ (1 : ZMod 2)) heq
    fin_cases i <;> fin_cases j <;> simp [F] at hij h0 h1
  have hpderiv : ∀ i, MvPolynomial.pderiv (0 : Fin 1) (F i) = 1 := fun i ↦ by
    fin_cases i <;> simp [F, htwo]
  have hD : ∀ i, KaehlerDifferential.D (ZMod 2) (MvPolynomial (Fin 1) (ZMod 2)) (F i) ≠ 0 := by
    intro i h0; have hp0 := (D_poly_eq_zero_iff_forall_pderiv (ZMod 2) 1 (F i)).mp h0 0
    rw [hpderiv i] at hp0; exact one_ne_zero hp0
  have hnot_const : ∀ i, F i ∉ polyDiffConstants (ZMod 2) 1 2 :=
    fun i hmem ↦ hD i ((D_poly_eq_zero_iff (ZMod 2) 1 2 (F i)).mpr hmem)
  let S := FractionRing (MvPolynomial (Fin 1) (ZMod 2))
  let ι : MvPolynomial (Fin 1) (ZMod 2) →+* S := algebraMap _ S
  have hlam_mem : ∀ i, lam i ∈ ratDiffConstants (ZMod 2) 1 2 := fun i ↦ by
    rw [mem_ratDiffConstants_iff]; fin_cases i
    · refine ⟨algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 2), ?_⟩
      rw [ratExpandHom_algebraMap, map_pow, MvPolynomial.expand_X, ← pow_mul]; rfl
    · refine ⟨algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 2 + 1), ?_⟩
      rw [ratExpandHom_algebraMap, map_add, map_pow, MvPolynomial.expand_X, map_one, ← pow_mul]
      rfl
    · refine ⟨algebraMap (MvPolynomial (Fin 1) (ZMod 2)) _ (X 0 ^ 2 + X 0 + 1), ?_⟩
      dsimp [lam]; rw [ratExpandHom_algebraMap]; congr 1
      simp only [map_add, map_pow, MvPolynomial.expand_X, map_one, ← pow_mul]
  have hlam_ne : lam ≠ 0 := fun h0 ↦ by
    have hx4 : (X (0 : Fin 1) ^ 4 : MvPolynomial (Fin 1) (ZMod 2)) = 0 :=
      IsFractionRing.injective _ S (by simpa [lam, ι] using congrFun h0 0)
    simpa using congrArg (MvPolynomial.eval fun _ ↦ (1 : ZMod 2)) hx4
  have hsum : (∑ i : Fin 3, lam i • polyDlog (ZMod 2) 1 (F i)) = 0 := by
    apply (ratKaehlerBasis (ZMod 2) 1).repr.injective
    refine Finsupp.ext fun j ↦ ?_; fin_cases j; dsimp
    rw [LinearEquiv.map_zero, Finsupp.zero_apply, map_sum, finsupp_sum_apply]
    have hF0 : ∀ i, ι (F i) ≠ 0 :=
      fun i hi ↦ (hIrr i).ne_zero (IsFractionRing.injective _ S (by simpa [ι] using hi))
    have hcoord : ∀ i, (ratKaehlerBasis (ZMod 2) 1).repr (lam i • polyDlog (ZMod 2) 1 (F i)) 0 =
        lam i * (ι (F i))⁻¹ := fun i ↦ by
      rw [polyDlog_def, smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
        ratKaehlerBasis_repr_D_algebraMap, hpderiv i, map_one, mul_one]
    simp_rw [hcoord, Fin.sum_univ_three]
    obtain ⟨hid1, hid2, hsum0⟩ := zmod2_logaritmicas_ids
    have h0 : lam 0 * (ι (F 0))⁻¹ = ι (X 0 ^ 3) := by
      rw [mul_inv_eq_iff_eq_mul₀ (hF0 0), show lam 0 = ι (X 0 ^ 4) from rfl,
        show F 0 = X 0 from rfl, ← map_mul]; congr 1
    have h1 : lam 1 * (ι (F 1))⁻¹ = ι (X 0 ^ 3 + X 0 ^ 2 + X 0 + 1) := by
      rw [mul_inv_eq_iff_eq_mul₀ (hF0 1), show lam 1 = ι (X 0 ^ 4 + 1) from rfl,
        show F 1 = X 0 + 1 from rfl, ← map_mul, hid1]
    have h2 : lam 2 * (ι (F 2))⁻¹ = ι (X 0 ^ 2 + X 0 + 1) := by
      rw [mul_inv_eq_iff_eq_mul₀ (hF0 2), show lam 2 = ι (X 0 ^ 4 + X 0 ^ 2 + 1) from rfl,
        show F 2 = X 0 ^ 2 + X 0 + 1 from rfl, ← map_mul, hid2]
    rw [h0, h1, h2, ← map_add, ← map_add, hsum0, map_zero]
  exact ⟨hIrr, hDist, hD, hnot_const, hlam_mem, hlam_ne, hsum,
    not_linearIndependent_ratDiffConstants_of_lt (ZMod 2) 1 2 (by decide : 1 * 2 ^ 1 < 3) _⟩

end CounterexamplesAndResiduo

section TangentOneForms

variable (K : Type*) [Field K] (n : ℕ)

/-- Factorization lemma (Lemma 3.9, `main.tex:456-470`): if
`η₀, …, η_{r-1} ∈ E*(ω)` are `K(z)`-linearly independent tangent `1`-forms of a rational `r`-form
`ω`, then `ω = h • (η₀ ∧ … ∧ η_{r-1})` for some `h ∈ K(z)`. -/
theorem tangentOneForms_wedge_eq {r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin r → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω)
    (hη_ind : LinearIndependent (FractionRing (MvPolynomial (Fin n) K)) η) :
    ∃ h : FractionRing (MvPolynomial (Fin n) K),
      (ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) =
        h • (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r η :
          ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
            Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let V := Ω[S⁄K]
  let _ : Module.Finite S V := Module.Finite.of_basis (ratKaehlerBasis K n)
  let b' := Module.Basis.sumExtend hη_ind
  let idx := Module.Basis.sumExtendIndex hη_ind
  let _ : Finite idx := @Finite.of_injective idx (Fin r ⊕ idx)
    (Module.Finite.finite_basis b') Sum.inr Sum.inr_injective
  let k := Nat.card idx
  let e₁ : idx ≃ Fin k := Finite.equivFin idx
  let e : Fin r ⊕ idx ≃ Fin (r + k) :=
    (Equiv.sumCongr (Equiv.refl (Fin r)) e₁).trans finSumFinEquiv
  let b : Module.Basis (Fin (r + k)) S V := b'.reindex e
  let f : Fin r ↪o Fin (r + k) := Fin.castAddOrderEmb k
  let s₀ : Set.powersetCard (Fin (r + k)) r := Set.powersetCard.ofFinEmbEquiv f
  have hb_eq : ∀ j : Fin r, b (f j) = η j := fun j ↦ by
    have he : e (Sum.inl j) = Fin.castAdd k j := by
      change ((Equiv.sumCongr (Equiv.refl (Fin r)) e₁).trans finSumFinEquiv) (Sum.inl j) = _
      rw [Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Equiv.refl_apply,
        finSumFinEquiv_apply_left]
    rw [Module.Basis.reindex_apply, show f j = Fin.castAdd k j from rfl, ← he, e.symm_apply_apply]
    exact Module.Basis.sumExtend_apply_inl hη_ind j
  have hs₀_basis : b.exteriorPower r s₀ = exteriorPower.ιMulti S r η := by
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    exact congrArg (exteriorPower.ιMulti S r)
      (funext fun j ↦ by simp only [s₀, Equiv.symm_apply_apply]; exact hb_eq j)
  have hrepr_zero : ∀ t : Set.powersetCard (Fin (r + k)) r, t ≠ s₀ →
      (b.exteriorPower r).repr ω t = 0 := fun t ht ↦ by
    obtain ⟨x, hx_s₀, hx_t⟩ := Finset.not_subset.mp fun hsub ↦
      ht (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [s₀.prop, t.prop])).symm)
    obtain ⟨j, rfl⟩ := (Set.powersetCard.mem_ofFinEmbEquiv_iff_mem_range f x).mp hx_s₀
    have hωx : (ω : ExteriorAlgebra S V) * ExteriorAlgebra.ι S (b (f j)) = 0 := by
      rw [hb_eq j]; exact (mem_tangentOneForms_iff K n).mp (hη_mem j)
    exact exteriorPower.basis_repr_eq_zero_of_mul_ι_eq_zero b ω hωx hx_t
  have hω_eq : ω = ((b.exteriorPower r).repr ω s₀) • (b.exteriorPower r s₀) := by
    conv_lhs => rw [← (b.exteriorPower r).sum_repr ω]
    rw [Finset.sum_eq_single s₀ (fun t _ ht ↦ by rw [hrepr_zero t ht, zero_smul])
      (fun hnot ↦ absurd (Finset.mem_univ s₀) hnot)]
  refine ⟨(b.exteriorPower r).repr ω s₀, ?_⟩
  have hcoe := congrArg Subtype.val hω_eq
  rw [hs₀_basis, Submodule.coe_smul] at hcoe; exact hcoe

end TangentOneForms

end Papers.arxiv_2102_00520
