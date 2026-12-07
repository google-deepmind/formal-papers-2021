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

public import Papers.arxiv_2102_00520.LogarithmicForms
public import Mathlib.Algebra.Field.ZMod

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Darboux Method Examples, `p`-Degree Remark, and Darboux–Jouanolou Criteria

Formalizes Section 4 (`main.tex:530-569`, Example 4.4, Remark 4.6, Proposition 4.7) and
Section 5's criterion lemmas (Lemma 5.1, Lemma 5.2, `main.tex:576-637`) in
`namespace Papers.arxiv_2102_00520`.

## Main declarations

* `example_two_form_darboux_poly`, `example_two_form_darboux_rat` (Example 4.4, `main.tex:530-536`).
* `remark_formPDegree_lt` (Remark 4.6, `main.tex:538-545`).
* `proposition_porco_charZero`, `proposition_porco_charP` (Proposition 4.7, `main.tex:550-569`).
* `lemma_dependence`, `lemma_dependence_charZero` (Lemma 5.1, `main.tex:576-603`).
* `lemma_independence`, `lemma_independence_charZero` (Lemma 5.2, `main.tex:606-637`).

## Formalization notes

* `main.tex:550-569` (Proposition 4.7): requires pairwise distinct irreducibles `F i`
  (`DistinctIrreds`) and `d(F i) ≠ 0` in positive characteristic (part of `IsInvariantPoly`).
* `main.tex:616` (Lemma 5.2 proof): writes `τᵢ = hᵢ · ω` where Lemma 3.9 (`main.tex:456-470`)
  gives `ω = hᵢ · τᵢ` (with `hᵢ = 0` possible when `ω = 0`); the statement holds as written via
  `1 ≤ r < n`.
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field
open KaehlerDifferential (D deRhamDiff)

section AlgebraicHelpers

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma rat_algebraMap_ne_zero {K : Type*} [Field K] {n : ℕ}
    {F : MvPolynomial (Fin n) K} (hF : F ≠ 0) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ≠ 0 :=
  fun h ↦ hF (IsFractionRing.injective (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))

private lemma algebraMap_mem_ratDiffConstants_of_mem_poly {K : Type*} [Field K] {n p : ℕ}
    [NeZero p] {F : MvPolynomial (Fin n) K} (hF : F ∈ polyDiffConstants K n p) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) F ∈
      ratDiffConstants K n p := by
  obtain ⟨Q, rfl⟩ := (mem_polyDiffConstants_iff K n p).mp hF
  exact (mem_ratDiffConstants_iff K n p).mpr ⟨algebraMap _ _ Q, ratExpandHom_algebraMap K n p Q⟩

private lemma X_mem_ratPDegSubspace_one {K : Type*} [Field K] {n p : ℕ} [Fact p.Prime]
    (i : Fin n) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i) ∈
      ratPDegSubspace K n p 1 := by
  let m : PMonomialIndex p n := fun k ↦ if k = i then ⟨1, Nat.Prime.one_lt Fact.out⟩ else 0
  have hm_sum : (∑ k : Fin n, (m k : ℕ)) ≤ 1 := by
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [m, hki])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [m]
  have hm_poly : pMonomialPoly (R := K) m = X i := by
    rw [pMonomialPoly_def, Finset.prod_eq_single i (fun b _ hbi ↦ by simp [m, hbi])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]; simp [m]
  rw [ratPDegSubspace_def]; exact Submodule.subset_span ⟨m, hm_sum, by rw [hm_poly]⟩

private lemma irreducible_X {K : Type*} [Field K] {n : ℕ} (i : Fin n) :
    Irreducible (X i : MvPolynomial (Fin n) K) := by
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    simpa using congrArg (MvPolynomial.eval fun _ : Fin n ↦ (0 : K)) hv
  · have hX0 : (X i : MvPolynomial (Fin n) K) ≠ 0 := MvPolynomial.X_ne_zero i
    have ha0 : a ≠ 0 := fun h ↦ hX0 (by simp [hab, h])
    have hb0 : b ≠ 0 := fun h ↦ hX0 (by simp [hab, h])
    have hdeg : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha0 hb0, ← hab, MvPolynomial.totalDegree_X]
    have unit_deg0 : ∀ P : MvPolynomial (Fin n) K, P ≠ 0 → P.totalDegree = 0 → IsUnit P := by
      intro P hP0 hP
      obtain ⟨c, rfl⟩ : ∃ c : K, P = MvPolynomial.C c :=
        ⟨P.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP⟩
      have hc0 : c ≠ 0 := fun hc ↦ hP0 (by simp [hc])
      exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C c⁻¹,
        by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    rcases show a.totalDegree = 0 ∨ b.totalDegree = 0 by omega with ha | hb
    · exact Or.inl (unit_deg0 a ha0 ha)
    · exact Or.inr (unit_deg0 b hb0 hb)

private lemma exterior_ιMulti_two {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (u v : M) :
    (exteriorPower.ιMulti A 2 ![u, v] : ExteriorAlgebra A M) =
      ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl

private lemma exterior_ιMulti_three {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e : Fin 3 → M) :
    (exteriorPower.ιMulti A 3 e : ExteriorAlgebra A M) =
      ExteriorAlgebra.ι A (e 0) * (ExteriorAlgebra.ι A (e 1) * ExteriorAlgebra.ι A (e 2)) := by
  rw [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_zero_apply, mul_one]; rfl

private lemma mapExterior_ιMulti_poly {K : Type*} [Field K] {n r : ℕ} (v : Fin r → Fin n) :
    (toRatForm K n r (exteriorPower.ιMulti (MvPolynomial (Fin n) K) r
        (fun j ↦ polyKaehlerBasis K n (v j))) :
      ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) =
      (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
        (fun j ↦ ratKaehlerBasis K n (v j)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) := by
  rw [coe_toRatForm_apply, exteriorPower.ιMulti_apply_coe, exteriorPower.ιMulti_apply_coe]
  induction r with
  | zero => simp [ExteriorAlgebra.ιMulti_zero_apply]
  | succ r ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply, map_mul,
      KaehlerDifferential.mapExterior_ι, mapSemilinear_polyKaehlerBasis]
    congr 1; exact ih (v ∘ Fin.succ)

private lemma toRatForm_smul_ιMulti_poly {K : Type*} [Field K] {n r : ℕ}
    (a : MvPolynomial (Fin n) K) (v : Fin r → Fin n) :
    (toRatForm K n r (a • exteriorPower.ιMulti (MvPolynomial (Fin n) K) r
        (fun j ↦ polyKaehlerBasis K n (v j))) :
      ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
        Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) =
      algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) a •
        (exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
          (fun j ↦ ratKaehlerBasis K n (v j)) :
          ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
            Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]) := by
  rw [coe_toRatForm_apply, Submodule.coe_smul, KaehlerDifferential.mapExterior_smul,
    IsScalarTower.toAlgHom_apply, ← coe_toRatForm_apply, mapExterior_ιMulti_poly]

private lemma toRatForm_smul_ιMulti_two {K : Type*} [Field K] (a : MvPolynomial (Fin 3) K)
    (i j : Fin 3) :
    toRatForm K 3 2 (a • exteriorPower.ιMulti (MvPolynomial (Fin 3) K) 2
        ![polyKaehlerBasis K 3 i, polyKaehlerBasis K 3 j]) =
      algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) a •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
          ![ratKaehlerBasis K 3 i, ratKaehlerBasis K 3 j] := by
  apply Subtype.ext
  have h1 : ![polyKaehlerBasis K 3 i, polyKaehlerBasis K 3 j] =
      fun k ↦ polyKaehlerBasis K 3 (![i, j] k) := by ext k; fin_cases k <;> rfl
  have h2 : ![ratKaehlerBasis K 3 i, ratKaehlerBasis K 3 j] =
      fun k ↦ ratKaehlerBasis K 3 (![i, j] k) := by ext k; fin_cases k <;> rfl
  rw [h1, h2, toRatForm_smul_ιMulti_poly, Submodule.coe_smul]

private lemma cyclic_twoForm_mul_ι {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    (e : Fin 3 → M) (a : Fin 3 → A) (i : Fin 3) :
    (a 0 • (ExteriorAlgebra.ι A (e 1) * ExteriorAlgebra.ι A (e 2)) +
      a 1 • (ExteriorAlgebra.ι A (e 2) * ExteriorAlgebra.ι A (e 0)) +
      a 2 • (ExteriorAlgebra.ι A (e 0) * ExteriorAlgebra.ι A (e 1))) *
      ExteriorAlgebra.ι A (e i) =
      a i • (exteriorPower.ιMulti A 3 e : ExteriorAlgebra A M) := by
  have hswap : ∀ x y : M, ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y =
      -(ExteriorAlgebra.ι A y * ExteriorAlgebra.ι A x) :=
    fun x y ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := A) y x)
  have hk1 : ∀ x y : M, (ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y) *
      ExteriorAlgebra.ι A x = 0 := fun x y ↦ by
    rw [mul_assoc, hswap y x, mul_neg, ← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul, neg_zero]
  have hk2 : ∀ x y : M, (ExteriorAlgebra.ι A x * ExteriorAlgebra.ι A y) *
      ExteriorAlgebra.ι A y = 0 := fun x y ↦ by
    rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
  rw [exterior_ιMulti_three, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc]
  fin_cases i <;> dsimp
  · rw [hk1, hk2, smul_zero, smul_zero, add_zero, add_zero, mul_assoc, hswap (e 2) (e 0),
      mul_neg, ← mul_assoc, hswap (e 1) (e 0), neg_mul, neg_neg, mul_assoc]
  · rw [hk1, hk2, smul_zero, smul_zero, zero_add, add_zero, hswap (e 2) (e 0), neg_mul,
      mul_assoc, hswap (e 2) (e 1), mul_neg, neg_neg]
  · rw [hk1, hk2, smul_zero, smul_zero, add_zero, zero_add, mul_assoc]

private lemma rat_twoForm_mem_ratFormsOfPDegree_one {K : Type*} [Field K] {p : ℕ}
    [Fact p.Prime] {c : Fin 3 → FractionRing (MvPolynomial (Fin 3) K)}
    (hc : ∀ i, c i ∈ ratDiffConstants K 3 p) :
    (c 0 * algebraMap (MvPolynomial (Fin 3) K) _ (X 0)) •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
          ![ratKaehlerBasis K 3 1, ratKaehlerBasis K 3 2] +
      (c 1 * algebraMap (MvPolynomial (Fin 3) K) _ (X 1)) •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
          ![ratKaehlerBasis K 3 2, ratKaehlerBasis K 3 0] +
      (c 2 * algebraMap (MvPolynomial (Fin 3) K) _ (X 2)) •
        exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
          ![ratKaehlerBasis K 3 0, ratKaehlerBasis K 3 1] ∈
      ratFormsOfPDegree K 3 2 p 1 := by
  let S := FractionRing (MvPolynomial (Fin 3) K)
  let dx := ratKaehlerBasis K 3
  have hbase : ∀ v : Fin 2 → Fin 3,
      exteriorPower.ιMulti S 2 (fun i ↦ dx (v i)) ∈ ratFormsOfPDegree K 3 2 p 0 := fun v ↦ by
    rw [mem_ratFormsOfPDegree_iff]; intro s
    rw [exteriorPower.basis_repr_apply, exteriorPower.ιMultiDual_apply_ιMulti,
      mem_ratPDegSubspace_zero_iff]
    let idx : Fin 2 → Fin 3 := fun k ↦ Set.powersetCard.ofFinEmbEquiv.symm s k
    let e : Fin 2 → Fin 2 → S := fun i k ↦ if idx k = v i then 1 else 0
    have hmat : Matrix.of (fun i k ↦ dx.coord (idx k) (dx (v i))) = Matrix.of e := by
      refine Matrix.ext fun i k ↦ ?_
      simp only [Matrix.of_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, e]
      by_cases h : idx k = v i
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hmat, Matrix.det_fin_two]
    have he : ∀ i k, e i k ∈ ratDiffConstants K 3 p := fun i k ↦ by
      dsimp [e]; split_ifs
      · exact (ratDiffConstants K 3 p).one_mem
      · exact (ratDiffConstants K 3 p).zero_mem
    exact (ratDiffConstants K 3 p).sub_mem ((ratDiffConstants K 3 p).mul_mem (he 0 0) (he 1 1))
      ((ratDiffConstants K 3 p).mul_mem (he 0 1) (he 1 0))
  have hterm : ∀ (i : Fin 3) (v : Fin 2 → Fin 3),
      (c i * algebraMap (MvPolynomial (Fin 3) K) S (X i)) •
        exteriorPower.ιMulti S 2 (fun j ↦ dx (v j)) ∈ ratFormsOfPDegree K 3 2 p 1 := fun i v ↦ by
    rw [mem_ratFormsOfPDegree_iff]; intro s
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc]
    have hb := (mem_ratPDegSubspace_zero_iff K 3 p).mp
      ((mem_ratFormsOfPDegree_iff K 3).mp (hbase v) s)
    let sc : ratDiffConstants K 3 p := ⟨c i, hc i⟩ * ⟨_, hb⟩
    have heq : c i * (algebraMap (MvPolynomial (Fin 3) K) S (X i) *
        ((ratKaehlerBasis K 3).exteriorPower 2).repr
          (exteriorPower.ιMulti S 2 (fun j ↦ dx (v j))) s) =
        sc • algebraMap (MvPolynomial (Fin 3) K) S (X i) := by
      change _ = (c i * _) * algebraMap (MvPolynomial (Fin 3) K) S (X i); ring
    rw [heq]; exact Submodule.smul_mem _ _ (X_mem_ratPDegSubspace_one i)
  have hv : ∀ a b : Fin 3, (fun j : Fin 2 ↦ dx (![a, b] j)) = ![dx a, dx b] :=
    fun a b ↦ by ext j; fin_cases j <;> rfl
  rw [← hv 1 2, ← hv 2 0, ← hv 0 1]
  exact Submodule.add_mem _ (Submodule.add_mem _ (hterm 0 ![1, 2]) (hterm 1 ![2, 0]))
    (hterm 2 ![0, 1])

private lemma sum_lam_polyDlog_X_ne_zero {K : Type*} [Field K]
    (lam : Fin 3 → FractionRing (MvPolynomial (Fin 3) K)) (hlam : lam ≠ 0) :
    (∑ i : Fin 3, lam i • polyDlog K 3 (X i)) ≠ 0 := by
  intro hη0; apply hlam; ext j
  have h := congrArg (fun ξ ↦ (ratKaehlerBasis K 3).repr ξ j) hη0
  rw [map_zero, Finsupp.zero_apply, map_sum, finsupp_sum_apply, Finset.sum_eq_single j] at h
  · rw [polyDlog_def, smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ratKaehlerBasis_repr_D_algebraMap, MvPolynomial.pderiv_X_self, map_one, mul_one] at h
    exact (mul_eq_zero.mp h).resolve_right
      (inv_ne_zero (rat_algebraMap_ne_zero (MvPolynomial.X_ne_zero j)))
  · intro i _ hij
    rw [polyDlog_def, smul_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      ratKaehlerBasis_repr_D_algebraMap, MvPolynomial.pderiv_X_of_ne hij, map_zero, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma D_rat_zpow {K : Type*} [Field K] {n : ℕ}
    {u : FractionRing (MvPolynomial (Fin n) K)} (hu : u ≠ 0) (k : ℤ) :
    D K (FractionRing (MvPolynomial (Fin n) K)) (u ^ k) =
      ((k : FractionRing (MvPolynomial (Fin n) K)) * u ^ k * u⁻¹) •
        D K (FractionRing (MvPolynomial (Fin n) K)) u := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  have hinv : ∀ v : S, v ≠ 0 → D K S v⁻¹ = (-v⁻¹ * v⁻¹) • D K S v := fun v hv ↦ by
    have hD := congrArg (D K S) (inv_mul_cancel₀ hv)
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at hD
    have hsub := congrArg (v⁻¹ • ·) (eq_neg_of_add_eq_zero_right hD)
    rw [smul_smul, inv_mul_cancel₀ hv, one_smul, smul_neg, smul_smul] at hsub
    simpa [neg_mul] using hsub
  cases k with
  | ofNat m => cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, Nat.add_sub_cancel,
        ← Nat.cast_smul_eq_nsmul S (m + 1), smul_smul]
      congr 1; push_cast; field_simp [hu]; ring
  | negSucc m =>
    have hpow := pow_ne_zero (m + 1) hu
    rw [zpow_negSucc, hinv (u ^ (m + 1)) hpow, Derivation.leibniz_pow, Nat.add_sub_cancel,
      ← Nat.cast_smul_eq_nsmul S (m + 1), smul_smul, smul_smul]
    congr 1; push_cast [Int.negSucc_eq]; field_simp [hu, hpow]; ring

private lemma D_rat_prod_zpow {K : Type*} [Field K] {n : ℕ} {ι : Type*} (s : Finset ι)
    (u : ι → FractionRing (MvPolynomial (Fin n) K)) (hu : ∀ i ∈ s, u i ≠ 0) (k : ι → ℤ) :
    D K (FractionRing (MvPolynomial (Fin n) K)) (∏ i ∈ s, u i ^ k i) =
      (∏ i ∈ s, u i ^ k i) • ∑ i ∈ s, (k i : FractionRing (MvPolynomial (Fin n) K)) •
        ((u i)⁻¹ • D K (FractionRing (MvPolynomial (Fin n) K)) (u i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Derivation.leibniz,
      ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)),
      D_rat_zpow (hu a (Finset.mem_insert_self a s)) (k a)]
    simp only [smul_add, Finset.smul_sum, smul_smul]
    rw [add_comm]; congr 1
    · congr 1; ring
    · exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

end AlgebraicHelpers

section ExamplesAndRemark

private lemma toRatForm_darboux_twoForm {K : Type*} [Field K]
    (a : Fin 3 → MvPolynomial (Fin 3) K) :
    toRatForm K 3 2
      (a 0 • exteriorPower.ιMulti (MvPolynomial (Fin 3) K) 2
          ![polyKaehlerBasis K 3 1, polyKaehlerBasis K 3 2] +
        a 1 • exteriorPower.ιMulti (MvPolynomial (Fin 3) K) 2
          ![polyKaehlerBasis K 3 2, polyKaehlerBasis K 3 0] +
        a 2 • exteriorPower.ιMulti (MvPolynomial (Fin 3) K) 2
          ![polyKaehlerBasis K 3 0, polyKaehlerBasis K 3 1]) =
      algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (a 0) •
          exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
            ![ratKaehlerBasis K 3 1, ratKaehlerBasis K 3 2] +
        algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (a 1) •
          exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
            ![ratKaehlerBasis K 3 2, ratKaehlerBasis K 3 0] +
        algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (a 2) •
          exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin 3) K)) 2
            ![ratKaehlerBasis K 3 0, ratKaehlerBasis K 3 1] := by
  rw [map_add, map_add]
  congr 1
  · congr 1
    · exact toRatForm_smul_ιMulti_two (a 0) 1 2
    · exact toRatForm_smul_ιMulti_two (a 1) 2 0
  · exact toRatForm_smul_ιMulti_two (a 2) 0 1

/-- Three-variable Darboux `2`-form example (Example 4.4, `main.tex:530-536`, rational-constant
version): for `ω = (c₀ x₀) dx₁ ∧ dx₂ + (c₁ x₁) dx₂ ∧ dx₀ + (c₂ x₂) dx₀ ∧ dx₁` with
`cᵢ ∈ K(z^p) \ {0}`, `ω ∈ Ω^2_{L₁/K(z^p)}`, `ω ∧ (dxᵢ / xᵢ) = cᵢ dx₀ ∧ dx₁ ∧ dx₂ ≠ 0`, and
every `K(z^p)`-linear relation `∑ cᵢ λᵢ = 0` yields a `∂`-logarithmic tangent `1`-form `η`. -/
theorem example_two_form_darboux_rat (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    (c : Fin 3 → FractionRing (MvPolynomial (Fin 3) K))
    (hc_mem : ∀ i, c i ∈ ratDiffConstants K 3 p) (hc_ne : ∀ i, c i ≠ 0)
    (lam : Fin 3 → FractionRing (MvPolynomial (Fin 3) K))
    (hlam_mem : ∀ i, lam i ∈ ratDiffConstants K 3 p) (hlam_rel : ∑ i : Fin 3, c i * lam i = 0) :
    let S := FractionRing (MvPolynomial (Fin 3) K)
    let x : Fin 3 → S := fun i ↦ algebraMap (MvPolynomial (Fin 3) K) S (X i)
    let dx : Fin 3 → Ω[S⁄K] := ratKaehlerBasis K 3
    let ω : ↥(⋀[S]^2 Ω[S⁄K]) :=
      (c 0 * x 0) • exteriorPower.ιMulti S 2 ![dx 1, dx 2] +
      (c 1 * x 1) • exteriorPower.ιMulti S 2 ![dx 2, dx 0] +
      (c 2 * x 2) • exteriorPower.ιMulti S 2 ![dx 0, dx 1]
    let η : Ω[S⁄K] := ∑ i : Fin 3, lam i • polyDlog K 3 (X i)
    ω ∈ ratFormsOfPDegree K 3 2 p 1 ∧
      (∀ i : Fin 3,
        (ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S (polyDlog K 3 (X i)) =
          c i • (exteriorPower.ιMulti S 3 dx : ExteriorAlgebra S Ω[S⁄K])) ∧
      (∀ i : Fin 3,
        (ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S (polyDlog K 3 (X i)) ≠ 0) ∧
      IsLogarithmicOneForm K 3 p η ∧ η ∈ tangentOneForms K 3 ω ∧ (lam ≠ 0 → η ≠ 0) := by
  intro S x dx ω η
  have hω_coe : (ω : ExteriorAlgebra S Ω[S⁄K]) =
      (c 0 * x 0) • (ExteriorAlgebra.ι S (dx 1) * ExteriorAlgebra.ι S (dx 2)) +
      (c 1 * x 1) • (ExteriorAlgebra.ι S (dx 2) * ExteriorAlgebra.ι S (dx 0)) +
      (c 2 * x 2) • (ExteriorAlgebra.ι S (dx 0) * ExteriorAlgebra.ι S (dx 1)) := by
    simp only [ω, Submodule.coe_add, Submodule.coe_smul, exterior_ιMulti_two]
  have hmul : ∀ i : Fin 3,
      (ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S (polyDlog K 3 (X i)) =
        c i • (exteriorPower.ιMulti S 3 dx : ExteriorAlgebra S Ω[S⁄K]) := fun i ↦ by
    have hxi0 : x i ≠ 0 := rat_algebraMap_ne_zero (MvPolynomial.X_ne_zero i)
    have hdlog : polyDlog K 3 (X i) = (x i)⁻¹ • dx i := by
      dsimp only [x, dx]; rw [polyDlog_def, ratKaehlerBasis_apply]
    rw [hdlog, map_smul, mul_smul_comm, hω_coe,
      cyclic_twoForm_mul_ι dx (fun j ↦ c j * x j) i, smul_smul,
      mul_left_comm, inv_mul_cancel₀ hxi0, mul_one]
  have hmul_ne : ∀ i : Fin 3,
      (ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S (polyDlog K 3 (X i)) ≠ 0 := fun i ↦ by
    rw [hmul i]; intro h0
    rcases smul_eq_zero.mp (Subtype.ext (by simpa using h0) :
        c i • exteriorPower.ιMulti S 3 dx = 0) with hc0 | hvol0
    · exact hc_ne i hc0
    · exact (exteriorPower.ιMulti_ne_zero_iff (K := S) dx).mpr
        (ratKaehlerBasis K 3).linearIndependent hvol0
  have hTan : η ∈ tangentOneForms K 3 ω := by
    rw [mem_tangentOneForms_iff]
    simp only [η, map_sum, LinearMap.map_smul, Finset.mul_sum, mul_smul_comm, hmul, smul_smul]
    have hsum : (∑ i : Fin 3, (lam i * c i) •
        (exteriorPower.ιMulti S 3 dx : ExteriorAlgebra S Ω[S⁄K])) =
        (∑ i : Fin 3, c i * lam i) •
          (exteriorPower.ιMulti S 3 dx : ExteriorAlgebra S Ω[S⁄K]) := by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
    rw [hsum, hlam_rel, zero_smul]
  exact ⟨rat_twoForm_mem_ratFormsOfPDegree_one hc_mem, hmul, hmul_ne,
    (isLogarithmicOneForm_iff K 3).mpr ⟨3, X, lam, irreducible_X, hlam_mem, rfl⟩,
    hTan, sum_lam_polyDlog_X_ne_zero lam⟩

/-- Three-variable Darboux `2`-form example (Example 4.4, `main.tex:530-536`, polynomial-constant
version): for `ω = (c₀ x₀) dx₁ ∧ dx₂ + (c₁ x₁) dx₂ ∧ dx₀ + (c₂ x₂) dx₀ ∧ dx₁` with
`cᵢ ∈ K[z^p] \ {0}`, each coordinate `X i` is invariant with cofactor `cᵢ dx₀ ∧ dx₁ ∧ dx₂`,
`ω ∈ Ω^2_{L₁/K(z^p)}`, and every `K(z^p)`-linear relation `∑ cᵢ λᵢ = 0` produces a
`∂`-logarithmic tangent `1`-form `η`. -/
theorem example_two_form_darboux_poly (K : Type*) [Field K] (p : ℕ) [Fact p.Prime]
    (c : Fin 3 → MvPolynomial (Fin 3) K)
    (hc_mem : ∀ i, c i ∈ polyDiffConstants K 3 p) (hc_ne : ∀ i, c i ≠ 0)
    (lam : Fin 3 → FractionRing (MvPolynomial (Fin 3) K))
    (hlam_mem : ∀ i, lam i ∈ ratDiffConstants K 3 p)
    (hlam_rel : ∑ i : Fin 3,
      algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) (c i) *
        lam i = 0) :
    let dx : Fin 3 → Ω[MvPolynomial (Fin 3) K⁄K] := polyKaehlerBasis K 3
    let ω : ↥(⋀[MvPolynomial (Fin 3) K]^2 Ω[MvPolynomial (Fin 3) K⁄K]) :=
      (c 0 * X 0) • exteriorPower.ιMulti _ 2 ![dx 1, dx 2] +
      (c 1 * X 1) • exteriorPower.ιMulti _ 2 ![dx 2, dx 0] +
      (c 2 * X 2) • exteriorPower.ιMulti _ 2 ![dx 0, dx 1]
    let η : Ω[FractionRing (MvPolynomial (Fin 3) K)⁄K] :=
      ∑ i : Fin 3, lam i • polyDlog K 3 (X i)
    (∀ i : Fin 3, IsInvariantPoly K 3 ω (X i)) ∧
      (∀ i : Fin 3, cofactor K 3 ω (X i) =
        c i • exteriorPower.ιMulti (MvPolynomial (Fin 3) K) 3 dx) ∧
      (∀ i : Fin 3, cofactor K 3 ω (X i) ≠ 0) ∧
      toRatForm K 3 2 ω ∈ ratFormsOfPDegree K 3 2 p 1 ∧ IsLogarithmicOneForm K 3 p η ∧
      (toRatForm K 3 2 ω : ExteriorAlgebra (FractionRing (MvPolynomial (Fin 3) K))
        Ω[FractionRing (MvPolynomial (Fin 3) K)⁄K]) * ExteriorAlgebra.ι _ η = 0 ∧
      (lam ≠ 0 → η ≠ 0) := by
  intro dx ω η
  let R := MvPolynomial (Fin 3) K
  let S := FractionRing R
  let cS : Fin 3 → S := fun i ↦ algebraMap R S (c i)
  have hω_coe : (ω : ExteriorAlgebra R Ω[R⁄K]) =
      (c 0 * X 0) • (ExteriorAlgebra.ι R (dx 1) * ExteriorAlgebra.ι R (dx 2)) +
      (c 1 * X 1) • (ExteriorAlgebra.ι R (dx 2) * ExteriorAlgebra.ι R (dx 0)) +
      (c 2 * X 2) • (ExteriorAlgebra.ι R (dx 0) * ExteriorAlgebra.ι R (dx 1)) := by
    simp only [ω, Submodule.coe_add, Submodule.coe_smul, exterior_ιMulti_two]
  have hwedge : ∀ i : Fin 3, (ω : ExteriorAlgebra R Ω[R⁄K]) *
        ExteriorAlgebra.ι R (D K R (X i)) =
      X i • ((c i • exteriorPower.ιMulti R 3 dx : ↥(⋀[R]^3 Ω[R⁄K])) :
        ExteriorAlgebra R Ω[R⁄K]) := fun i ↦ by
    rw [← polyKaehlerBasis_apply K 3 i, hω_coe,
      cyclic_twoForm_mul_ι dx (fun j ↦ c j * X j) i, Submodule.coe_smul,
      exteriorPower.ιMulti_apply_coe, smul_smul, mul_comm (X i) (c i)]
  have hD_ne : ∀ i : Fin 3, D K R (X i) ≠ 0 := fun i h0 ↦ by
    have h := congrArg (fun ξ ↦ (polyKaehlerBasis K 3).repr ξ i) h0
    rw [← polyKaehlerBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
      Finsupp.zero_apply] at h; exact one_ne_zero h
  have hInv : ∀ i : Fin 3, IsInvariantPoly K 3 ω (X i) :=
    fun i ↦ (isInvariantPoly_iff K 3).mpr ⟨hD_ne i, c i • exteriorPower.ιMulti R 3 dx, hwedge i⟩
  have hCof : ∀ i : Fin 3, cofactor K 3 ω (X i) = c i • exteriorPower.ιMulti R 3 dx :=
    fun i ↦ (eq_cofactor K 3 (hInv i) (hwedge i)).symm
  have hPDeg : toRatForm K 3 2 ω ∈ ratFormsOfPDegree K 3 2 p 1 := by
    have hmap := toRatForm_darboux_twoForm (fun i ↦ c i * X i)
    simp only [map_mul] at hmap
    change toRatForm K 3 2 ω = _ at hmap
    rw [hmap]
    exact rat_twoForm_mem_ratFormsOfPDegree_one
      (c := fun i ↦ algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K))
        (c i))
      (fun i ↦ algebraMap_mem_ratDiffConstants_of_mem_poly (hc_mem i))
  have hCof_ne : ∀ i : Fin 3, cofactor K 3 ω (X i) ≠ 0 := fun i h0 ↦ by
    have h := congrArg (fun ξ ↦ (toRatForm K 3 3 ξ : ExteriorAlgebra S Ω[S⁄K]))
      ((hCof i).symm.trans h0)
    rw [show dx = fun j ↦ polyKaehlerBasis K 3 j from rfl, toRatForm_smul_ιMulti_poly] at h
    have hcS : cS i ≠ 0 := rat_algebraMap_ne_zero (hc_ne i)
    have hvol0 : exteriorPower.ιMulti S 3 (ratKaehlerBasis K 3) = 0 := by
      apply Subtype.ext
      rw [ZeroMemClass.coe_zero]
      have h1 : cS i • (exteriorPower.ιMulti S 3 (ratKaehlerBasis K 3) : ExteriorAlgebra S Ω[S⁄K]) =
          0 := by simpa only [cS, map_zero, ZeroMemClass.coe_zero] using h
      have h2 := congrArg ((cS i)⁻¹ • ·) h1
      rwa [smul_smul, inv_mul_cancel₀ hcS, one_smul, smul_zero] at h2
    exact (exteriorPower.ιMulti_ne_zero_iff (K := S) (ratKaehlerBasis K 3)).mpr
      (ratKaehlerBasis K 3).linearIndependent hvol0
  have hTan : (toRatForm K 3 2 ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S η = 0 := by
    simp only [η, map_sum, LinearMap.map_smul, Finset.mul_sum, mul_smul_comm]
    have hterm : ∀ i : Fin 3, lam i • ((toRatForm K 3 2 ω : ExteriorAlgebra S Ω[S⁄K]) *
          ExteriorAlgebra.ι S (polyDlog K 3 (X i))) =
        (cS i * lam i) • (exteriorPower.ιMulti S 3 (ratKaehlerBasis K 3) :
          ExteriorAlgebra S Ω[S⁄K]) := fun i ↦ by
      rw [toRatForm_cofactor_eq K 3 (hInv i), hCof i,
        show dx = fun j ↦ polyKaehlerBasis K 3 j from rfl, toRatForm_smul_ιMulti_poly,
        smul_smul, mul_comm (lam i)]
    simp_rw [hterm, ← Finset.sum_smul, show ∑ i : Fin 3, cS i * lam i = 0 from hlam_rel,
      zero_smul]
  exact ⟨hInv, hCof, hCof_ne, hPDeg,
    (isLogarithmicOneForm_iff K 3).mpr ⟨3, X, lam, irreducible_X, hlam_mem, rfl⟩,
    hTan, sum_lam_polyDlog_X_ne_zero lam⟩

/-- Over `ZMod 2` with `n = 2`, `r = 1`, `p = 2`, `d = 2`, the polynomial `1`-form
`ω_poly = x₀^2 dx₁` lies in `polyFormsOfDegree (ZMod 2) 2 1 2` yet its `p`-degree satisfies
`formPDegree (ZMod 2) 2 1 2 (toRatForm (ZMod 2) 2 1 ω_poly) < min 2 (2 * (2 - 1))`
(Remark 4.6, `main.tex:538-545`). -/
theorem remark_formPDegree_lt :
    let R := MvPolynomial (Fin 2) (ZMod 2)
    let ω_poly : ↥(⋀[R]^1 Ω[R⁄ZMod 2]) :=
      ⟨(X 0 ^ 2 : R) • ExteriorAlgebra.ι R (D (ZMod 2) R (X 1)),
        Submodule.smul_mem _ _ (TauCeti.ExteriorAlgebra.ι_mem_exteriorPower_one _)⟩
    ω_poly ∈ polyFormsOfDegree (ZMod 2) 2 1 2 ∧
      formPDegree (ZMod 2) 2 1 2 (toRatForm (ZMod 2) 2 1 ω_poly) < min 2 (2 * (2 - 1)) := by
  intro R ω_poly
  let s₁ : Set.powersetCard (Fin 2) 1 := ⟨{1}, Finset.card_singleton 1⟩
  have hω_eq : ω_poly = (X 0 ^ 2 : R) • ((polyKaehlerBasis (ZMod 2) 2).exteriorPower 1 s₁) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, exteriorPower.basis_apply, exteriorPower.ιMulti_family,
      exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one, Function.comp_apply]
    change _ = (X 0 ^ 2 : R) • ExteriorAlgebra.ι R
      ((polyKaehlerBasis (ZMod 2) 2) (Finset.orderEmbOfFin {1} s₁.2 0))
    rw [Finset.orderEmbOfFin_singleton, polyKaehlerBasis_apply]
  have hrepr : ∀ s : Set.powersetCard (Fin 2) 1,
      ((polyKaehlerBasis (ZMod 2) 2).exteriorPower 1).repr ω_poly s =
        if s = s₁ then (X 0 ^ 2 : R) else 0 := fun s ↦ by
    rw [hω_eq, map_smul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    by_cases hs : s = s₁
    · simp [hs]
    · simp [hs, Ne.symm hs]
  have hdeg : ω_poly ∈ polyFormsOfDegree (ZMod 2) 2 1 2 := by
    rw [mem_polyFormsOfDegree_iff]; intro s; rw [hrepr s, MvPolynomial.mem_restrictTotalDegree]
    split_ifs <;> [exact le_trans (MvPolynomial.totalDegree_pow _ _) (by simp); simp]
  have hpdeg0 : toRatForm (ZMod 2) 2 1 ω_poly ∈ ratFormsOfPDegree (ZMod 2) 2 1 2 0 := by
    rw [mem_ratFormsOfPDegree_iff]; intro s
    rw [ratKaehlerBasis_exteriorPower_repr_toRatForm, hrepr s]
    split_ifs
    · rw [mem_ratPDegSubspace_zero_iff]; refine algebraMap_mem_ratDiffConstants_of_mem_poly ?_
      rw [mem_polyDiffConstants_iff]; exact ⟨X 0, by simp [MvPolynomial.expand_X]⟩
    · simp
  have hle : formPDegree (ZMod 2) 2 1 2 (toRatForm (ZMod 2) 2 1 ω_poly) ≤ 0 := by
    rw [formPDegree_def]; exact Nat.sInf_le hpdeg0
  exact ⟨hdeg, lt_of_le_of_lt hle (by decide : 0 < min 2 (2 * (2 - 1)))⟩

end ExamplesAndRemark

section Porco

private lemma porco_core {K : Type*} [Field K] {n r m : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : Fin m → MvPolynomial (Fin n) K) (hIrr : ∀ i, Irreducible (F i))
    (hInv : ∀ i, IsInvariantPoly K n ω (F i))
    (hli : LinearIndependent K (fun i ↦ polyDlog K n (F i)))
    (k : Fin m → ℤ) (a : Fin m → K) (ha : ∃ i, a i ≠ 0)
    (hka : ∀ i, (k i : FractionRing (MvPolynomial (Fin n) K)) =
      algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (a i))
    (hrel : (∑ i : Fin m, (k i : FractionRing (MvPolynomial (Fin n) K)) •
      (toRatForm K n (r + 1) (cofactor K n ω (F i)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) = 0) :
    IsRationalFirstIntegral K n (toRatForm K n r ω)
      (∏ i : Fin m, (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (F i)) ^ k i) := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  let u : Fin m → S := fun i ↦ algebraMap (MvPolynomial (Fin n) K) S (F i)
  have hu : ∀ i ∈ Finset.univ, u i ≠ 0 :=
    fun i _ ↦ rat_algebraMap_ne_zero (hIrr i).ne_zero
  let f : S := ∏ i : Fin m, u i ^ k i
  have hf0 : f ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ zpow_ne_zero (k i) (hu i (Finset.mem_univ i))
  have hDf_S : D K S f = f • ∑ i : Fin m, (k i : S) • polyDlog K n (F i) := by
    simpa [f, polyDlog_def, u] using D_rat_prod_zpow Finset.univ u hu k
  have hDf0 : D K S f ≠ 0 := fun h0 ↦ by
    rw [hDf_S, smul_eq_zero] at h0
    rcases h0 with hf0' | hsum
    · exact hf0 hf0'
    · have hsumK : (∑ i : Fin m, a i • polyDlog K n (F i)) = 0 := by
        rw [← hsum]; refine Finset.sum_congr rfl fun i _ ↦ by rw [hka i, algebraMap_smul]
      obtain ⟨i, hi⟩ := ha; exact hi (Fintype.linearIndependent_iff.mp hli a hsumK i)
  have hwedge : (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
      ExteriorAlgebra.ι S (D K S f) = 0 := by
    rw [hDf_S, map_smul, mul_smul_comm]
    have hsum : (toRatForm K n r ω : ExteriorAlgebra S Ω[S⁄K]) *
        ExteriorAlgebra.ι S (∑ i : Fin m, (k i : S) • polyDlog K n (F i)) = 0 := by
      simp only [map_sum, LinearMap.map_smul, Finset.mul_sum, mul_smul_comm]
      refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hrel
      rw [toRatForm_cofactor_eq K n (hInv i)]
    rw [hsum, smul_zero]
  exact (isRationalFirstIntegral_iff K n).mpr ⟨hDf0, hwedge⟩

/-- Proposition 4.7 (`main.tex:550-569`) in characteristic `0`: a nontrivial
`ℤ`-linear relation among cofactors of pairwise distinct invariant irreducible polynomials yields a
rational first integral `∏ i, Fᵢ ^ δᵢ`. -/
theorem proposition_porco_charZero {K : Type*} [Field K] [CharZero K] {n r m : ℕ}
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : Fin m → MvPolynomial (Fin n) K)
    (hDist : Pairwise fun i j ↦ DistinctIrreds K n (F i) (F j))
    (hIrr : ∀ i, Irreducible (F i)) (hInv : ∀ i, IsInvariantPoly K n ω (F i))
    (δ : Fin m → ℤ) (hδ : ∃ i, δ i ≠ 0)
    (hrel : (∑ i : Fin m, ((δ i : ℤ) : FractionRing (MvPolynomial (Fin n) K)) •
      (toRatForm K n (r + 1) (cofactor K n ω (F i)) :
        ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
          Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) = 0) :
    IsRationalFirstIntegral K n (toRatForm K n r ω)
      (∏ i : Fin m, (algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (F i)) ^ δ i) := by
  obtain ⟨i, hi⟩ := hδ
  exact porco_core ω F hIrr hInv
    (jouanolou_linearIndependent_charZero K n F hIrr fun a b hab ↦ hDist hab)
    δ (fun j ↦ (δ j : K)) ⟨i, Int.cast_ne_zero.mpr hi⟩ (fun j ↦ (map_intCast _ _).symm) hrel

/-- Proposition 4.7 (`main.tex:550-569`) in prime characteristic `p`: a
nontrivial `ZMod p`-linear relation among cofactors of pairwise distinct invariant irreducible
polynomials yields a polynomial first integral `∏ i, Fᵢ ^ (δᵢ.val)`. -/
theorem proposition_porco_charP {K : Type*} [Field K] {n p r m : ℕ}
    [Fact p.Prime] [CharP K p]
    (ω : ↥(⋀[MvPolynomial (Fin n) K]^r Ω[MvPolynomial (Fin n) K⁄K]))
    (F : Fin m → MvPolynomial (Fin n) K)
    (hDist : Pairwise fun i j ↦ DistinctIrreds K n (F i) (F j))
    (hIrr : ∀ i, Irreducible (F i)) (hInv : ∀ i, IsInvariantPoly K n ω (F i))
    (δ : Fin m → ZMod p) (hδ : ∃ i, δ i ≠ 0)
    (hrel : (∑ i : Fin m,
        algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (ZMod.cast (δ i)) •
          (toRatForm K n (r + 1) (cofactor K n ω (F i)) :
            ExteriorAlgebra (FractionRing (MvPolynomial (Fin n) K))
              Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])) = 0) :
    let G : MvPolynomial (Fin n) K := ∏ i : Fin m, F i ^ (δ i).val
    IsRationalFirstIntegral K n (toRatForm K n r ω)
      (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) G) := by
  intro G
  let S := FractionRing (MvPolynomial (Fin n) K)
  let k : Fin m → ℤ := fun i ↦ ((δ i).val : ℤ)
  have hG_eq : algebraMap (MvPolynomial (Fin n) K) S G =
      ∏ i : Fin m, (algebraMap (MvPolynomial (Fin n) K) S (F i)) ^ k i := by
    simp only [G, map_prod, map_pow, k, zpow_natCast]
  have hcast : ∀ i : Fin m, (k i : S) = algebraMap K S (ZMod.cast (δ i)) := fun i ↦ by
    have hK : ((δ i).val : K) = ZMod.cast (δ i) := by
      calc ((δ i).val : K) = ZMod.castHom (dvd_refl p) K (((δ i).val : ℕ) : ZMod p) := by simp
        _ = ZMod.castHom (dvd_refl p) K (δ i) := by rw [ZMod.natCast_zmod_val]
        _ = ZMod.cast (δ i) := ZMod.castHom_apply (δ i)
    dsimp [k]; rw [Int.cast_natCast, ← hK, map_natCast]
  obtain ⟨i, hi⟩ := hδ
  have ha : (ZMod.cast (δ i) : K) ≠ 0 := fun h0 ↦ hi <| by
    have hinj := RingHom.injective (ZMod.castHom (dvd_refl p) K)
    rw [← ZMod.castHom_apply (h := dvd_refl p) (δ i),
      ← (ZMod.castHom (dvd_refl p) K).map_zero] at h0
    exact hinj h0
  rw [hG_eq]
  exact porco_core ω F hIrr hInv
    (jouanolou_linearIndependent_of_D_ne_zero K n F hIrr (fun a b hab ↦ hDist hab)
      fun j ↦ ((isInvariantPoly_iff K n).mp (hInv j)).1)
    k (fun j ↦ ZMod.cast (δ j)) ⟨i, ha⟩ hcast (by simp_rw [hcast]; exact hrel)

end Porco

section DarbouxJouanolouCriterion

private lemma deRhamDiff_ιMulti_eq_zero {K : Type*} [Field K] {n k : ℕ}
    (v : Fin k → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hv : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (v i)) = 0) :
    deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ιMulti (FractionRing (MvPolynomial (Fin n) K)) k v) = 0 := by
  induction k with
  | zero => rw [ExteriorAlgebra.ιMulti_zero_apply, KaehlerDifferential.deRhamDiff_one]
  | succ k ih =>
    rw [ExteriorAlgebra.ιMulti_succ_apply, KaehlerDifferential.deRhamDiff_mul, hv 0,
      ih (Matrix.vecTail v) (fun i ↦ hv i.succ), zero_mul, mul_zero, add_zero]

private lemma ι_mul_ιMulti_eq_neg_one_pow_snoc {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] {m : ℕ} (v : Fin m → M) (w : M) :
    ExteriorAlgebra.ι S w * ExteriorAlgebra.ιMulti S m v =
      (-1 : S) ^ m • ExteriorAlgebra.ιMulti S (m + 1) (Fin.snoc v w) := by
  have hswap : ∀ x y : M, ExteriorAlgebra.ι S x * ExteriorAlgebra.ι S y =
      -(ExteriorAlgebra.ι S y * ExteriorAlgebra.ι S x) :=
    fun x y ↦ eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := S) y x)
  induction m with
  | zero =>
    rw [ExteriorAlgebra.ιMulti_zero_apply, mul_one, pow_zero, one_smul,
      ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      Fin.snoc_zero]
  | succ m ih =>
    have htail : Matrix.vecTail (Fin.snoc v w) = Fin.snoc (Matrix.vecTail v) w := by
      ext i; induction i using Fin.lastCases with
      | last => simp [Matrix.vecTail, Fin.snoc_last]
      | cast k =>
        simp only [Matrix.vecTail, Function.comp_apply, Fin.succ_castSucc, Fin.snoc_castSucc]
    have h0 : (Fin.snoc v w : Fin (m + 2) → M) 0 = v 0 := by
      rw [← Fin.castSucc_zero (n := m + 1), Fin.snoc_castSucc]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, hswap w (v 0), neg_mul, mul_assoc,
      ih (Matrix.vecTail v), mul_smul_comm, ← neg_smul, ← mul_neg_one ((-1 : S) ^ m), ← pow_succ]
    have hrhs : ExteriorAlgebra.ιMulti S (m + 1 + 1) (Fin.snoc v w) =
        ExteriorAlgebra.ι S (v 0) * ExteriorAlgebra.ιMulti S (m + 1)
          (Fin.snoc (Matrix.vecTail v) w) := by
      rw [ExteriorAlgebra.ιMulti_succ_apply, h0, htail]
    congr 2; exact hrhs.symm

private lemma linearIndependent_cons_snoc_helper {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {m : ℕ} {η : Fin (m + 2) → M} (hη : LinearIndependent R η) (α : R) :
    LinearIndependent R
      (Fin.cons (η 0 + α • η (Fin.last (m + 1))) (fun j : Fin m ↦ η j.succ.castSucc)) := by
  rw [Fintype.linearIndependent_iff]; intro a ha j
  let c : Fin (m + 2) → R := Fin.snoc (Fin.cons (a 0) (fun k : Fin m ↦ a k.succ)) (a 0 * α)
  have h0 : c 0 = a 0 := by
    dsimp only [c]; rw [← Fin.castSucc_zero (n := m + 1), Fin.snoc_castSucc, Fin.cons_zero]
  have hs : ∀ k : Fin m, c k.succ.castSucc = a k.succ := fun k ↦ by
    dsimp only [c]; rw [Fin.snoc_castSucc, Fin.cons_succ]
  have hl : c (Fin.last (m + 1)) = a 0 * α := by dsimp only [c]; rw [Fin.snoc_last]
  have hsum : (∑ t : Fin (m + 2), c t • η t) = 0 := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.castSucc_zero, h0, hl]
    simp_rw [hs]; rw [Fin.sum_univ_succ] at ha
    simp only [Fin.cons_zero, Fin.cons_succ, smul_add, smul_smul] at ha; rw [← ha]; abel
  have hc := Fintype.linearIndependent_iff.mp hη c hsum
  induction j using Fin.cases with
  | zero => have h := hc 0; rwa [h0] at h
  | succ k => have h := hc k.succ.castSucc; rwa [hs k] at h

private lemma sum_split_lt_cancel {R S M : Type*} [CommRing R] [Field S] [AddCommGroup M]
    [Module R M] [Module S M] [Algebra R S] [IsScalarTower R S M]
    {r m : ℕ} (hm : m < r) (η : Fin r → M) (f : Fin m → S) (a : Fin m → R)
    (ha : ∀ i, algebraMap R S (a i) = f i)
    (hf : η ⟨m, hm⟩ = ∑ i : Fin m, f i • η ⟨i.1, Nat.lt_trans i.2 hm⟩) :
    let c : Fin r → R := fun k ↦ if hk : k.1 < m then a ⟨k.1, hk⟩ else if k.1 = m then -1 else 0
    (∑ k : Fin r, c k • η k) = 0 := by
  classical
  intro c
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin r ↦ k.1 < m)]
  have h1 : (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ k.1 < m), c k • η k) =
      ∑ i : Fin m, f i • η ⟨i.1, Nat.lt_trans i.2 hm⟩ := by
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun x y _ _ hxy ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) hxy))
      (fun i _ ↦ ⟨⟨i.1, Nat.lt_trans i.2 hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      fun k hk ↦ ?_
    have hk' := (Finset.mem_filter.mp hk).2
    simp [c, hk', ← algebraMap_smul S (a ⟨k.1, hk'⟩), ha ⟨k.1, hk'⟩]
  have h2 : (∑ k ∈ Finset.univ.filter (fun k : Fin r ↦ ¬ k.1 < m), c k • η k) = -η ⟨m, hm⟩ := by
    rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp [c]
    · intro k hk hne
      have hk' := (Finset.mem_filter.mp hk).2
      simp [c, hk', show k.1 ≠ m from fun h ↦ hne (Fin.ext h)]
    · intro hmem'
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨m, hm⟩ : Fin r),
        Nat.lt_irrefl m⟩) hmem'
  rw [h1, h2, ← hf, add_neg_cancel]

private lemma dependence_core {K : Type*} [Field K] {n r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin r → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω) (hη_ne : ∀ i, η i ≠ 0)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hη_wedge : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r η = 0)
    (h_nonconst : ∀ (m : ℕ) (hm : m < r)
      (f : Fin m → FractionRing (MvPolynomial (Fin n) K)),
      η ⟨m, hm⟩ = (∑ i : Fin m, f i • η ⟨i.1, Nat.lt_trans i.2 hm⟩) →
      ∃ j : Fin m, D K (FractionRing (MvPolynomial (Fin n) K)) (f j) ≠ 0) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  classical
  let S := FractionRing (MvPolynomial (Fin n) K)
  have hnot_li : ¬ LinearIndependent S η :=
    fun hli ↦ (exteriorPower.ιMulti_ne_zero_iff (K := S) η).mpr hli hη_wedge
  have hr_pos : 0 < r := by
    by_contra hr0; obtain rfl := Nat.eq_zero_of_not_pos hr0
    exact hnot_li linearIndependent_empty_type
  let Dep : ℕ → Prop := fun k ↦ ∃ hk : k < r,
    ¬ LinearIndependent S (fun i : Fin (k + 1) ↦ η ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
  have hex : ∃ k, Dep k := by
    refine ⟨r - 1, Nat.sub_lt hr_pos Nat.one_pos, fun hli ↦ hnot_li ?_⟩
    let e : Fin r ≃ Fin (r - 1 + 1) := (Fin.castOrderIso (Nat.sub_add_cancel hr_pos).symm).toEquiv
    have hcomp : η = (fun i : Fin (r - 1 + 1) ↦ η ⟨i.1, Nat.lt_of_lt_of_le i.2
        (Nat.sub_lt hr_pos Nat.one_pos)⟩) ∘ e := by ext i; simp [e]
    rw [hcomp]; exact hli.comp e e.injective
  obtain ⟨m, ⟨hm_lt, hm_dep⟩, hm_min⟩ : ∃ m, Dep m ∧ ∀ k < m, ¬ Dep k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun _ hk ↦ Nat.find_min hex hk⟩
  rcases m with _ | m'
  · exfalso; apply hm_dep; rw [Fintype.linearIndependent_iff]; intro c hc i
    rw [Fin.sum_univ_one] at hc
    simpa [Fin.eq_zero i] using (smul_eq_zero.mp hc).resolve_right (hη_ne ⟨0, hm_lt⟩)
  have hu_li : LinearIndependent S (fun i : Fin (m' + 1) ↦ η ⟨i.1, Nat.lt_trans i.2 hm_lt⟩) := by
    by_contra hdep; exact hm_min m' (Nat.lt_succ_self m') ⟨Nat.lt_of_succ_lt hm_lt, hdep⟩
  let u : Fin (m' + 1) → Ω[S⁄K] := fun i ↦ η ⟨i.1, Nat.lt_trans i.2 hm_lt⟩
  let w : Ω[S⁄K] := η ⟨m' + 1, hm_lt⟩
  have hw_span : ∃ f : Fin (m' + 1) → S, w = ∑ i : Fin (m' + 1), f i • u i := by
    let u' : Fin (m' + 1 + 1) → Ω[S⁄K] := Fin.snoc u w
    have hu'_dep : ¬ LinearIndependent S u' := by
      intro hli; apply hm_dep
      have hcomp : (fun i : Fin (m' + 1 + 1) ↦ η ⟨i.1, Nat.lt_of_lt_of_le i.2 hm_lt⟩) = u' := by
        ext i; induction i using Fin.lastCases with
        | last => simp [u', w, Fin.snoc_last]
        | cast k => simp [u', u, Fin.snoc_castSucc]
      rw [hcomp]; exact hli
    rw [Fintype.linearIndependent_iff] at hu'_dep; push Not at hu'_dep
    obtain ⟨c, hc_sum, i₀, hi₀⟩ := hu'_dep
    have hclast : c (Fin.last (m' + 1)) ≠ 0 := fun hlast ↦ by
      rw [Fin.sum_univ_castSucc, hlast, zero_smul, add_zero] at hc_sum
      simp only [u', Fin.snoc_castSucc] at hc_sum
      have hc0 := Fintype.linearIndependent_iff.mp hu_li (fun j ↦ c j.castSucc) hc_sum
      induction i₀ using Fin.lastCases with
      | last => exact hi₀ hlast
      | cast j => exact hi₀ (hc0 j)
    refine ⟨fun i ↦ -(c (Fin.last (m' + 1)))⁻¹ * c i.castSucc, ?_⟩
    rw [Fin.sum_univ_castSucc] at hc_sum
    have hinv := congrArg ((c (Fin.last (m' + 1)))⁻¹ • ·) (eq_neg_of_add_eq_zero_right hc_sum)
    dsimp only [u'] at hinv
    rw [smul_smul, inv_mul_cancel₀ hclast, one_smul, smul_neg, Finset.smul_sum,
      ← Finset.sum_neg_distrib, Fin.snoc_last] at hinv
    refine hinv.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Fin.snoc_castSucc, ← neg_smul, smul_smul]
  obtain ⟨f, hf⟩ := hw_span
  obtain ⟨j₀, hj₀⟩ := h_nonconst (m' + 1) hm_lt f hf
  have hdeRham_sum : (∑ i : Fin (m' + 1),
      ExteriorAlgebra.ι S (D K S (f i)) * ExteriorAlgebra.ι S (u i)) = 0 := by
    have hι : ExteriorAlgebra.ι S w = ∑ i : Fin (m' + 1), f i • ExteriorAlgebra.ι S (u i) := by
      rw [hf, map_sum]; exact Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    have hd := congrArg (deRhamDiff K S) hι
    rw [hη_closed ⟨m' + 1, hm_lt⟩, map_sum] at hd
    rw [hd]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [KaehlerDifferential.deRhamDiff_smul, hη_closed ⟨i.1, Nat.lt_trans i.2 hm_lt⟩,
      smul_zero, add_zero]
  let u_hat : Fin m' → Ω[S⁄K] := u ∘ j₀.succAbove
  have hu_hat_li : LinearIndependent S u_hat :=
    hu_li.comp j₀.succAbove j₀.succAbove_right_injective
  have hmul_hat := congrArg (· * (exteriorPower.ιMulti S m' u_hat : ExteriorAlgebra S Ω[S⁄K]))
    hdeRham_sum
  rw [zero_mul, Finset.sum_mul] at hmul_hat
  have hterm_hat : ∀ i : Fin (m' + 1),
      (ExteriorAlgebra.ι S (D K S (f i)) * ExteriorAlgebra.ι S (u i)) *
        (exteriorPower.ιMulti S m' u_hat : ExteriorAlgebra S Ω[S⁄K]) =
      if i = j₀ then ExteriorAlgebra.ι S (D K S (f j₀)) *
        (exteriorPower.ιMulti S (m' + 1) (Fin.cons (u j₀) u_hat) : ExteriorAlgebra S Ω[S⁄K])
      else 0 := fun i ↦ by
    by_cases hij : i = j₀
    · subst hij
      simp only [ite_true, mul_assoc, exteriorPower.ιMulti_apply_coe,
        ExteriorAlgebra.ιMulti_succ_apply]; rfl
    · simp only [hij, ite_false, mul_assoc]
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij
      have h0 := (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hu_hat_li
        (u i)).mp (Submodule.subset_span ⟨k, by simp [u_hat, hk]⟩)
      rw [h0, mul_zero]
  simp only [hterm_hat, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hmul_hat
  let u' : Fin (m' + 1) → Ω[S⁄K] := Fin.cons (u j₀) u_hat
  have hidx_inj : Function.Injective (Fin.cons j₀ j₀.succAbove) := fun a b hab ↦ by
    induction a using Fin.cases with
    | zero => induction b using Fin.cases with
      | zero => rfl
      | succ b' => exact absurd hab (j₀.succAbove_ne b').symm
    | succ a' => induction b using Fin.cases with
      | zero => exact absurd hab.symm (j₀.succAbove_ne a').symm
      | succ b' => exact congrArg Fin.succ (j₀.succAbove_right_injective hab)
  have hu'_li : LinearIndependent S u' := by
    have hcomp : u' = u ∘ Fin.cons j₀ j₀.succAbove := by
      ext a; induction a using Fin.cases <;> simp [u', u_hat]
    rw [hcomp]; exact hu_li.comp _ hidx_inj
  have hD_span := (TauCeti.exteriorPower.mem_span_range_iff_ι_mul_ιMulti_eq_zero hu'_li _).mpr
    hmul_hat
  have hspan_le : Submodule.span S (Set.range u') ≤ tangentOneForms K n ω := by
    rw [Submodule.span_le]; rintro _ ⟨a, rfl⟩
    induction a using Fin.cases
    · exact hη_mem ⟨j₀.1, Nat.lt_trans j₀.2 hm_lt⟩
    · exact hη_mem ⟨(j₀.succAbove _).1, Nat.lt_trans (j₀.succAbove _).2 hm_lt⟩
  exact ⟨f j₀, (isRationalFirstIntegral_iff K n).mpr
    ⟨hj₀, (mem_tangentOneForms_iff K n).mp (hspan_le hD_span)⟩⟩

/-- Darboux–Jouanolou dependence criterion (Lemma 5.1, `main.tex:576-603`):
if `r` closed `K(z^p)`-linearly independent tangent `1`-forms `η₀, …, η_{r-1} ∈ E*(ω)` have
`η₀ ∧ … ∧ η_{r-1} = 0`, then `ω` admits a rational first integral. -/
theorem lemma_dependence (K : Type*) [Field K] (n : ℕ) {p r : ℕ} [Fact p.Prime] [CharP K p]
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin r → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω)
    (hη_ind : LinearIndependent (ratDiffConstants K n p) η)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hη_wedge : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r η = 0) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  classical
  refine dependence_core ω η hη_mem hη_ind.ne_zero hη_closed hη_wedge fun m hm f hf ↦ ?_
  by_contra hnone; push Not at hnone
  let a : Fin m → ratDiffConstants K n p :=
    fun i ↦ ⟨f i, (D_rat_eq_zero_iff K n p (f i)).mp (hnone i)⟩
  have hsum := sum_split_lt_cancel hm η f a (fun _ ↦ rfl) hf
  have hcm := Fintype.linearIndependent_iff.mp hη_ind _ hsum ⟨m, hm⟩
  simp at hcm

/-- Darboux–Jouanolou dependence criterion (Lemma 5.1, `main.tex:576-603`)
in characteristic `0`: if `r` closed `K`-linearly independent tangent `1`-forms
`η₀, …, η_{r-1} ∈ E*(ω)` satisfy `η₀ ∧ … ∧ η_{r-1} = 0`, then `ω` admits a rational first
integral. -/
theorem lemma_dependence_charZero (K : Type*) [Field K] [CharZero K] (n : ℕ) {r : ℕ}
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin r → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω) (hη_ind : LinearIndependent K η)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hη_wedge : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r η = 0) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  classical
  refine dependence_core ω η hη_mem hη_ind.ne_zero hη_closed hη_wedge fun m hm f hf ↦ ?_
  by_contra hnone; push Not at hnone
  have hmem : ∀ i : Fin m, ∃ a : K,
      algebraMap K (FractionRing (MvPolynomial (Fin n) K)) a = f i :=
    fun i ↦ (D_rat_eq_zero_iff_charZero K n (f i)).mp (hnone i)
  choose a ha using hmem
  have hsum := sum_split_lt_cancel hm η f a ha hf
  have hcm := Fintype.linearIndependent_iff.mp hη_ind _ hsum ⟨m, hm⟩
  simp at hcm

private lemma independence_core {K : Type*} [Field K] {n m : ℕ}
    (hmn : m + 1 < n)
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^(m + 1)
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin (m + 2) → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hτ₁ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) (m + 1)
      (fun i ↦ η i.castSucc) ≠ 0)
    (hτ₂ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) (m + 1)
      (fun i ↦ η i.succ) ≠ 0)
    (hconst : ∀ (f : FractionRing (MvPolynomial (Fin n) K))
      (μ : Fin (m + 1) → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]),
      D K (FractionRing (MvPolynomial (Fin n) K)) f = 0 →
      μ = Fin.cons (η 0 + ((-1 : FractionRing (MvPolynomial (Fin n) K)) ^ (m + 1) * f) •
        η (Fin.last (m + 1))) (fun j : Fin m ↦ η j.succ.castSucc) →
      (∀ j, μ j ∈ tangentOneForms K n ω) →
      (∀ j, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
        (ExteriorAlgebra.ι _ (μ j)) = 0) →
      exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) (m + 1) μ = 0 →
      ∃ g : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω g) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  let S := FractionRing (MvPolynomial (Fin n) K)
  by_cases hω : (ω : ExteriorAlgebra S Ω[S⁄K]) = 0
  · have hn0 : 0 < n := by omega
    let x₀ : S := algebraMap (MvPolynomial (Fin n) K) S (X ⟨0, hn0⟩)
    have hD0 : D K S x₀ ≠ 0 := fun h0 ↦ by
      have h := congrArg (fun ξ ↦ (ratKaehlerBasis K n).repr ξ ⟨0, hn0⟩) h0
      rw [← ratKaehlerBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same, map_zero,
        Finsupp.zero_apply] at h; exact one_ne_zero h
    exact ⟨x₀, (isRationalFirstIntegral_iff K n).mpr ⟨hD0, by rw [hω, zero_mul]⟩⟩
  · let η₁ : Fin (m + 1) → Ω[S⁄K] := fun i ↦ η i.castSucc
    let η₂ : Fin (m + 1) → Ω[S⁄K] := fun i ↦ η i.succ
    let τ₁ := exteriorPower.ιMulti S (m + 1) η₁
    let τ₂ := exteriorPower.ιMulti S (m + 1) η₂
    obtain ⟨h₁, hω₁⟩ := tangentOneForms_wedge_eq K n ω η₁ (fun i ↦ hη_mem i.castSucc)
      ((exteriorPower.ιMulti_ne_zero_iff (K := S) η₁).mp hτ₁)
    obtain ⟨h₂, hω₂⟩ := tangentOneForms_wedge_eq K n ω η₂ (fun i ↦ hη_mem i.succ)
      ((exteriorPower.ιMulti_ne_zero_iff (K := S) η₂).mp hτ₂)
    have hh₁ : h₁ ≠ 0 := fun h0 ↦ hω (by rw [hω₁, h0, zero_smul])
    let f : S := h₂ / h₁
    have hτ₁_eq : (τ₁ : ExteriorAlgebra S Ω[S⁄K]) = f • (τ₂ : ExteriorAlgebra S Ω[S⁄K]) := by
      have hsm := congrArg (h₁⁻¹ • ·) hω₁
      rw [smul_smul, inv_mul_cancel₀ hh₁, one_smul, hω₂, smul_smul] at hsm
      change (τ₁ : ExteriorAlgebra S Ω[S⁄K]) = (h₂ / h₁) • (τ₂ : ExteriorAlgebra S Ω[S⁄K])
      rw [div_eq_inv_mul]; exact hsm.symm
    have hdτ₁ : deRhamDiff K S (τ₁ : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
      rw [exteriorPower.ιMulti_apply_coe]
      exact deRhamDiff_ιMulti_eq_zero η₁ fun i ↦ hη_closed i.castSucc
    have hdτ₂ : deRhamDiff K S (τ₂ : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
      rw [exteriorPower.ιMulti_apply_coe]
      exact deRhamDiff_ιMulti_eq_zero η₂ fun i ↦ hη_closed i.succ
    have hιDf_τ₂ : ExteriorAlgebra.ι S (D K S f) * (τ₂ : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
      have h := congrArg (deRhamDiff K S) hτ₁_eq
      rw [hdτ₁, KaehlerDifferential.deRhamDiff_smul, hdτ₂, smul_zero, add_zero] at h
      exact h.symm
    have hω_wedge : (ω : ExteriorAlgebra S Ω[S⁄K]) * ExteriorAlgebra.ι S (D K S f) = 0 := by
      have hcomm : ExteriorAlgebra.ι S (D K S f) * (ω : ExteriorAlgebra S Ω[S⁄K]) = 0 := by
        rw [hω₂, mul_smul_comm, hιDf_τ₂, smul_zero]
      rw [ExteriorAlgebra.ι_mul_eq_neg_one_pow_smul_mul ω.2 (D K S f), smul_eq_zero] at hcomm
      exact hcomm.resolve_left (pow_ne_zero (m + 1) (neg_ne_zero.mpr one_ne_zero))
    by_cases hDf0 : D K S f = 0
    · let σ : Fin m → Ω[S⁄K] := fun j ↦ η j.succ.castSucc
      let μ : Fin (m + 1) → Ω[S⁄K] :=
        Fin.cons (η 0 + ((-1 : S) ^ (m + 1) * f) • η (Fin.last (m + 1))) σ
      have hμ_mem : ∀ j, μ j ∈ tangentOneForms K n ω := by
        intro j; induction j using Fin.cases with
        | zero =>
          exact (tangentOneForms K n ω).add_mem (hη_mem 0)
            ((tangentOneForms K n ω).smul_mem ((-1 : S) ^ (m + 1) * f)
              (hη_mem (Fin.last (m + 1))))
        | succ k => exact hη_mem k.succ.castSucc
      have hμ_closed : ∀ j, deRhamDiff K S (ExteriorAlgebra.ι S (μ j)) = 0 := fun j ↦ by
        induction j using Fin.cases with
        | zero =>
          have hDc : D K S ((-1 : S) ^ (m + 1) * f) = 0 := by
            have heq : ((-1 : S) ^ (m + 1) * f) = ((-1 : K) ^ (m + 1)) • f := by
              rw [Algebra.smul_def, map_pow, map_neg, map_one]
            rw [heq, Derivation.map_smul, hDf0, smul_zero]
          dsimp only [μ]
          rw [Fin.cons_zero, map_add, map_smul, map_add, KaehlerDifferential.deRhamDiff_smul,
            hDc, map_zero, zero_mul, zero_add, hη_closed 0, hη_closed (Fin.last (m + 1)),
            smul_zero, add_zero]
        | succ k => exact hη_closed k.succ.castSucc
      have hμ_wedge : exteriorPower.ιMulti S (m + 1) μ = 0 := by
        apply Subtype.ext
        rw [ZeroMemClass.coe_zero, exteriorPower.ιMulti_apply_coe,
          ExteriorAlgebra.ιMulti_succ_apply, show Matrix.vecTail μ = σ from by ext k; rfl]
        change ExteriorAlgebra.ι S (η 0 + ((-1 : S) ^ (m + 1) * f) • η (Fin.last (m + 1))) *
            ExteriorAlgebra.ιMulti S m σ = 0
        have hη₁_eq : ExteriorAlgebra.ιMulti S (m + 1) η₁ =
            ExteriorAlgebra.ι S (η 0) * ExteriorAlgebra.ιMulti S m σ := by
          rw [ExteriorAlgebra.ιMulti_succ_apply]; rfl
        have hη₂_eq : η₂ = Fin.snoc σ (η (Fin.last (m + 1))) := by
          ext j; induction j using Fin.lastCases with
          | last => simp [η₂, Fin.snoc_last]
          | cast k => simp [η₂, σ, Fin.snoc_castSucc]
        have hswap_last : ExteriorAlgebra.ι S (η (Fin.last (m + 1))) *
              ExteriorAlgebra.ιMulti S m σ =
            (-1 : S) ^ m • (τ₂ : ExteriorAlgebra S Ω[S⁄K]) := by
          rw [exteriorPower.ιMulti_apply_coe, hη₂_eq, ι_mul_ιMulti_eq_neg_one_pow_snoc]
        rw [map_add, map_smul, add_mul, smul_mul_assoc, hswap_last, ← hη₁_eq,
          ← exteriorPower.ιMulti_apply_coe, smul_smul]
        have hcoeff : ((-1 : S) ^ (m + 1) * f) * (-1 : S) ^ m = -f := by
          calc ((-1 : S) ^ (m + 1) * f) * (-1 : S) ^ m
              = ((-1 : S) ^ (m + 1) * (-1 : S) ^ m) * f := by ring
            _ = (-1 : S) ^ (2 * m + 1) * f := by
              rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega]
            _ = -f := by
              rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
        rw [hcoeff, neg_smul, hτ₁_eq, add_neg_cancel]
      exact hconst f μ hDf0 rfl hμ_mem hμ_closed hμ_wedge
    · exact ⟨f, (isRationalFirstIntegral_iff K n).mpr ⟨hDf0, hω_wedge⟩⟩

/-- Darboux–Jouanolou independence criterion (Lemma 5.2, `main.tex:606-637`): if `1 ≤ r < n` and
`r + 1` closed `K(z^p)`-linearly independent tangent `1`-forms `η₀, …, ηᵣ ∈ E*(ω)` satisfy
`η₀ ∧ … ∧ η_{r-1} ≠ 0` and `η₁ ∧ … ∧ ηᵣ ≠ 0`, then `ω` admits a rational first integral. -/
theorem lemma_independence (K : Type*) [Field K] (n : ℕ) {p r : ℕ} [Fact p.Prime] [CharP K p]
    (hr1 : 1 ≤ r) (hrn : r < n)
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin (r + 1) → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω)
    (hη_ind : LinearIndependent (ratDiffConstants K n p) η)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hτ₁ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
      (fun i ↦ η i.castSucc) ≠ 0)
    (hτ₂ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
      (fun i ↦ η i.succ) ≠ 0) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  rcases r with _ | m
  · omega
  refine independence_core hrn ω η hη_mem hη_closed hτ₁ hτ₂
    fun f μ hf0 hμ_eq hμ_mem hμ_closed hμ_wedge ↦ ?_
  let α : ratDiffConstants K n p :=
    (-1 : ratDiffConstants K n p) ^ (m + 1) * ⟨f, (D_rat_eq_zero_iff K n p f).mp hf0⟩
  have hμ_ind : LinearIndependent (ratDiffConstants K n p) μ := by
    rw [hμ_eq]; exact linearIndependent_cons_snoc_helper hη_ind α
  exact lemma_dependence K n ω μ hμ_mem hμ_ind hμ_closed hμ_wedge

/-- Darboux–Jouanolou independence criterion (Lemma 5.2, `main.tex:606-637`) in characteristic `0`:
if `1 ≤ r < n` and `r + 1` closed `K`-linearly independent tangent `1`-forms `η₀, …, ηᵣ ∈ E*(ω)`
satisfy `η₀ ∧ … ∧ η_{r-1} ≠ 0` and `η₁ ∧ … ∧ ηᵣ ≠ 0`, then `ω` admits a rational first
integral. -/
theorem lemma_independence_charZero (K : Type*) [Field K] [CharZero K] (n : ℕ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r < n)
    (ω : ↥(⋀[FractionRing (MvPolynomial (Fin n) K)]^r
      Ω[FractionRing (MvPolynomial (Fin n) K)⁄K]))
    (η : Fin (r + 1) → Ω[FractionRing (MvPolynomial (Fin n) K)⁄K])
    (hη_mem : ∀ i, η i ∈ tangentOneForms K n ω) (hη_ind : LinearIndependent K η)
    (hη_closed : ∀ i, deRhamDiff K (FractionRing (MvPolynomial (Fin n) K))
      (ExteriorAlgebra.ι _ (η i)) = 0)
    (hτ₁ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
      (fun i ↦ η i.castSucc) ≠ 0)
    (hτ₂ : exteriorPower.ιMulti (FractionRing (MvPolynomial (Fin n) K)) r
      (fun i ↦ η i.succ) ≠ 0) :
    ∃ f : FractionRing (MvPolynomial (Fin n) K), IsRationalFirstIntegral K n ω f := by
  rcases r with _ | m
  · omega
  refine independence_core hrn ω η hη_mem hη_closed hτ₁ hτ₂
    fun f μ hf0 hμ_eq hμ_mem hμ_closed hμ_wedge ↦ ?_
  obtain ⟨c, hc⟩ := (D_rat_eq_zero_iff_charZero K n f).mp hf0
  let α : K := (-1 : K) ^ (m + 1) * c
  have hα : α • η (Fin.last (m + 1)) =
      ((-1 : FractionRing (MvPolynomial (Fin n) K)) ^ (m + 1) * f) • η (Fin.last (m + 1)) := by
    rw [← algebraMap_smul (FractionRing (MvPolynomial (Fin n) K)) α, ← hc]; simp [α]
  have hμ_ind : LinearIndependent K μ := by
    rw [hμ_eq, ← hα]; exact linearIndependent_cons_snoc_helper hη_ind α
  exact lemma_dependence_charZero K n ω μ hμ_mem hμ_ind hμ_closed hμ_wedge

end DarbouxJouanolouCriterion

end Papers.arxiv_2102_00520
