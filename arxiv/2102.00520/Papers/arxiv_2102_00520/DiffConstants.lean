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

public import Papers.arxiv_2102_00520.DifferentialForms

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Characterization of Differential Constants in Positive and Zero Characteristic

This module formalizes the differential-constant characterizations (Proposition 2.3,
`main.tex:250-276`) and their characteristic-$0$ counterparts inside
`namespace Papers.arxiv_2102_00520`:

1. Degree drop of partial derivatives (`pderiv_totalDegree_le`) and coordinate formulas for
   `KaehlerDifferential.D` on polynomials and rational functions.
2. Positive characteristic (Proposition 2.3, `main.tex:250-259`):
   $\{F \in K[z] : dF = 0\} = K[z^p]$ (`D_poly_eq_zero_iff`) and
   $\{f \in K(z) : df = 0\} = K(z^p)$ (`D_rat_eq_zero_iff`).
3. Characteristic $0$: $\{F \in K[z] : dF = 0\} = K$ (`D_poly_eq_zero_iff_charZero`) and
   $\{f \in K(z) : df = 0\} = K$ (`D_rat_eq_zero_iff_charZero`).

## Main declarations

* `Papers.arxiv_2102_00520.pderiv_totalDegree_le`
* `Papers.arxiv_2102_00520.D_poly_eq_zero_iff_forall_pderiv`,
  `Papers.arxiv_2102_00520.ratKaehlerBasis_repr_D_algebraMap`
* `Papers.arxiv_2102_00520.D_poly_eq_zero_iff`, `Papers.arxiv_2102_00520.D_rat_eq_zero_iff`
* `Papers.arxiv_2102_00520.D_poly_eq_zero_iff_charZero`,
  `Papers.arxiv_2102_00520.D_rat_eq_zero_iff_charZero`
-/

public section

namespace Papers.arxiv_2102_00520

open MvPolynomial PaperLib.Field

private lemma finsupp_sum_apply {ι α M : Type*} [AddCommMonoid M] (s : Finset ι)
    (f : ι → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finsupp.add_apply, ih, Finset.sum_insert hx]

private lemma basis_sum_repr_univ {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Fintype ι] (b : Module.Basis ι R M) (x : M) :
    (∑ i : ι, b.repr x i • b i) = x :=
  b.sum_repr x

section DiffConstantsChar

variable (K : Type*) [Field K] (n p : ℕ)

/-- Partial derivatives reduce total degree by at least `1`. -/
theorem pderiv_totalDegree_le (j : Fin n) (F : MvPolynomial (Fin n) K) :
    (MvPolynomial.pderiv j F).totalDegree ≤ F.totalDegree - 1 := by
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun d hd ↦ ?_
  have hd_supp : d ∈ (MvPolynomial.pderiv j F).support := hd
  rw [MvPolynomial.mem_support_iff] at hd_supp
  conv_lhs at hd_supp => rw [MvPolynomial.as_sum F]
  rw [map_sum, MvPolynomial.coeff_sum] at hd_supp
  obtain ⟨e, he, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd_supp
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hne
  split_ifs at hne with hed
  · subst hed
    have hej : e j ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hle : (e - Finsupp.single j 1).degree + 1 ≤ e.degree := by
      let e' : Fin n →₀ ℕ := e - Finsupp.single j 1
      change e'.degree + 1 ≤ e.degree
      rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum]
      have h1 : (∑ i : Fin n, e' i) = e' j + ∑ i ∈ Finset.univ.erase j, e' i :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ e' i) (Finset.mem_univ j)).symm
      have h2 : (∑ i : Fin n, e i) = e j + ∑ i ∈ Finset.univ.erase j, e i :=
        (Finset.add_sum_erase Finset.univ (fun i ↦ e i) (Finset.mem_univ j)).symm
      have heq : (∑ x ∈ Finset.univ.erase j, e' x) = ∑ x ∈ Finset.univ.erase j, e x := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [e', hij]
      rw [h1, h2, heq]
      dsimp [e']
      rw [Finsupp.single_eq_same]
      omega
    exact le_trans (Nat.le_sub_of_add_le hle)
      (Nat.sub_le_sub_right (MvPolynomial.le_totalDegree he) 1)
  · exact absurd rfl hne

private lemma pderiv_expand_eq_zero [CharP K p] (j : Fin n)
    (Q : MvPolynomial (Fin n) K) :
    MvPolynomial.pderiv j (MvPolynomial.expand p Q) = 0 := by
  induction Q using MvPolynomial.induction_on' with
  | monomial d a =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.pderiv_monomial, Finsupp.smul_apply,
      smul_eq_mul, Nat.cast_mul, CharP.cast_eq_zero, zero_mul, mul_zero, MvPolynomial.monomial_zero]
  | add f g ihf ihg => rw [map_add, map_add, ihf, ihg, add_zero]

private lemma pderiv_prod_eq_zero_of_forall {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) K) (j : Fin n)
    (hf : ∀ i ∈ s, MvPolynomial.pderiv j (f i) = 0) :
    MvPolynomial.pderiv j (∏ i ∈ s, f i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, hf a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)), smul_zero, smul_zero, add_zero]

private lemma pderiv_pMonomialPoly_eq (j : Fin n) (m : PMonomialIndex p n) :
    MvPolynomial.pderiv j (pMonomialPoly (R := K) m) =
      if (m j : ℕ) = 0 then 0 else
        ((m j : ℕ) : K) • pMonomialPoly (R := K)
          (Function.update m j ⟨(m j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m j).2⟩) := by
  rw [pMonomialPoly_def]
  have hprod : (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^ (m i : ℕ)) =
      X j ^ (m j : ℕ) * ∏ i ∈ Finset.univ.erase j, (X i : MvPolynomial (Fin n) K) ^ (m i : ℕ) :=
    (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)).symm
  rw [hprod, Derivation.leibniz]
  have hrest : MvPolynomial.pderiv j
      (∏ i ∈ Finset.univ.erase j, (X i : MvPolynomial (Fin n) K) ^ (m i : ℕ)) = 0 := by
    refine pderiv_prod_eq_zero_of_forall K n _ _ j fun i hi ↦ ?_
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hij, smul_zero, nsmul_eq_mul,
      mul_zero]
  rw [hrest, smul_zero, zero_add, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self]
  simp only [nsmul_eq_mul, smul_eq_mul, mul_one]
  split_ifs with h0
  · simp [h0]
  · rw [pMonomialPoly_def]
    have hprod2 : (∏ i : Fin n, (X i : MvPolynomial (Fin n) K) ^
          ((Function.update m j ⟨(m j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m j).2⟩) i :
            ℕ)) =
        X j ^ ((m j : ℕ) - 1) *
          ∏ i ∈ Finset.univ.erase j, (X i : MvPolynomial (Fin n) K) ^ (m i : ℕ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := Finset.ne_of_mem_erase hi
        simp [Function.update_of_ne hij]
    rw [hprod2, Algebra.smul_def, map_natCast]
    ring

private lemma totalDegree_eq_zero_iff_C (F : MvPolynomial (Fin n) K) :
    F.totalDegree = 0 ↔ ∃ c : K, F = MvPolynomial.C c := by
  constructor
  · intro h
    refine ⟨F.coeff 0, ?_⟩
    ext d
    by_cases hd : d = 0
    · simp [hd]
    · have hnotin : d ∉ F.support := by
        intro hmem
        have hle := MvPolynomial.le_totalDegree hmem
        rw [h, Nat.le_zero, Finsupp.sum] at hle
        rw [Finset.sum_eq_zero_iff] at hle
        exact hd (Finsupp.ext fun i ↦ if hi : i ∈ d.support then hle i hi
          else Finsupp.notMem_support_iff.mp hi)
      rw [MvPolynomial.notMem_support_iff.mp hnotin, MvPolynomial.coeff_C, ite_eq_right]
      exact fun h0 ↦ absurd h0.symm hd
  · rintro ⟨c, rfl⟩
    exact MvPolynomial.totalDegree_C c

/-- The polynomial differential `dF` vanishes iff `pderiv j F = 0` for all `j`. -/
theorem D_poly_eq_zero_iff_forall_pderiv (F : MvPolynomial (Fin n) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin n) K) F = 0 ↔
      ∀ j : Fin n, MvPolynomial.pderiv j F = 0 := by
  constructor
  · intro h j
    rw [← KaehlerDifferential.mvPolynomialBasis_repr_apply (R := K) (Fin n) F j, h, map_zero,
      Finsupp.zero_apply]
  · intro h
    apply (polyKaehlerBasis K n).repr.injective
    ext j
    rw [polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply, h j, map_zero,
      Finsupp.zero_apply]

/-- `ratKaehlerBasis` agrees with `KaehlerDifferential.mapSemilinear` on `polyKaehlerBasis`. -/
theorem mapSemilinear_polyKaehlerBasis (i : Fin n) :
    KaehlerDifferential.mapSemilinear
        (IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K)))
        (polyKaehlerBasis K n i) = ratKaehlerBasis K n i := by
  rw [polyKaehlerBasis_apply, ratKaehlerBasis_apply, KaehlerDifferential.mapSemilinear_D]
  rfl

/-- In `ratKaehlerBasis`, the `j`-th coordinate of `D (algebraMap F)` is
`algebraMap (pderiv j F)`. -/
@[simp]
theorem ratKaehlerBasis_repr_D_algebraMap (F : MvPolynomial (Fin n) K) (j : Fin n) :
    (ratKaehlerBasis K n).repr
        (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
          (algebraMap (MvPolynomial (Fin n) K) _ F)) j =
      algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.pderiv j F) := by
  let f := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
  have hD : KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) (f F) =
      KaehlerDifferential.mapSemilinear f (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F) :=
    (KaehlerDifferential.mapSemilinear_D f F).symm
  change (ratKaehlerBasis K n).repr (KaehlerDifferential.D K _ (f F)) j =
    f (MvPolynomial.pderiv j F)
  rw [hD]
  conv_lhs =>
    rw [← basis_sum_repr_univ (polyKaehlerBasis K n)
      (KaehlerDifferential.D K (MvPolynomial (Fin n) K) F)]
  rw [map_sum, map_sum, finsupp_sum_apply]
  have hcoord : ∀ i ∈ Finset.univ,
      (ratKaehlerBasis K n).repr
        (KaehlerDifferential.mapSemilinear f
          (((polyKaehlerBasis K n).repr (KaehlerDifferential.D K _ F) i) •
            polyKaehlerBasis K n i)) j =
      if i = j then f (MvPolynomial.pderiv j F) else 0 := by
    intro i _
    rw [KaehlerDifferential.mapSemilinear_smul, mapSemilinear_polyKaehlerBasis, map_smul,
      Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
    split_ifs with hij
    · subst hij
      rw [mul_one, polyKaehlerBasis_def, KaehlerDifferential.mvPolynomialBasis_repr_apply]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hcoord, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ j) h)]

private lemma sum_pMonomial_shift_eq {R : Type*} [AddCommMonoid R] [NeZero p] (j : Fin n)
    (g : PMonomialIndex p n → R) (h : PMonomialIndex p n → R)
    (hmatch : ∀ q : PMonomialIndex p n, (hq : (q j : ℕ) + 1 < p) →
      h q = g (Function.update q j ⟨(q j : ℕ) + 1, hq⟩)) :
    (∑ q : PMonomialIndex p n, if (q j : ℕ) + 1 < p then h q else 0) =
      ∑ m' : PMonomialIndex p n, if (m' j : ℕ) = 0 then 0 else g m' := by
  let pred : PMonomialIndex p n → PMonomialIndex p n := fun m' ↦
    Function.update m' j ⟨(m' j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m' j).2⟩
  have hL : (∑ q : PMonomialIndex p n, if (q j : ℕ) + 1 < p then h q else 0) =
      ∑ q ∈ Finset.univ.filter (fun q : PMonomialIndex p n ↦ (q j : ℕ) + 1 < p), h q := by
    rw [Finset.sum_filter]
  have hR : (∑ m' : PMonomialIndex p n, if (m' j : ℕ) = 0 then 0 else g m') =
      ∑ m' ∈ Finset.univ.filter (fun m' : PMonomialIndex p n ↦ (m' j : ℕ) ≠ 0), g m' := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m' _ ↦ by by_cases h0 : (m' j : ℕ) = 0 <;> simp [h0]
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun q hq ↦ Function.update q j ⟨(q j : ℕ) + 1, (Finset.mem_filter.mp hq).2⟩)
    (fun m' _ ↦ pred m') ?_ ?_ ?_ ?_ ?_
  · intro q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩
  · intro m' hm'
    have hm'' := (Finset.mem_filter.mp hm').2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm'')]⟩
  · intro q _
    ext k
    by_cases hk : k = j
    · subst hk; simp [pred]
    · simp [pred, hk]
  · intro m' hm'
    have hm'' := (Finset.mem_filter.mp hm').2
    ext k
    by_cases hk : k = j
    · subst hk; simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hm'')]
    · simp [pred, hk]
  · intro q hq
    exact hmatch q (Finset.mem_filter.mp hq).2

/-- Characterization `K[z^p] = {F ∈ K[z] : dF = 0}` in characteristic `p > 0`
(Proposition 2.3, `main.tex:250-259`). -/
theorem D_poly_eq_zero_iff [Fact p.Prime] [CharP K p] (F : MvPolynomial (Fin n) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin n) K) F = 0 ↔ F ∈ polyDiffConstants K n p := by
  constructor
  · intro hD
    rw [D_poly_eq_zero_iff_forall_pderiv] at hD
    obtain ⟨c, hc, -⟩ := existsUnique_poly_pMonomial_decomp K n p F
    have hc_zero : ∀ m : PMonomialIndex p n, m ≠ 0 → c m = 0 := by
      intro m hm0
      have ⟨j, hj⟩ : ∃ j : Fin n, (m j : ℕ) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hm0 (funext fun j ↦ Fin.ext (hnone j))
      have hderiv := hD j
      conv_lhs at hderiv => rw [hc]
      rw [map_sum] at hderiv
      have hu : ∀ m' : PMonomialIndex p n,
          MvPolynomial.pderiv j (MvPolynomial.expand p (c m') * pMonomialPoly (R := K) m') =
            if (m' j : ℕ) = 0 then 0 else
              MvPolynomial.expand p (((m' j : ℕ) : K) • c m') *
                pMonomialPoly (R := K)
                  (Function.update m' j
                    ⟨(m' j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m' j).2⟩) := by
        intro m'
        rw [Derivation.leibniz, pderiv_expand_eq_zero, smul_zero, add_zero, smul_eq_mul,
          pderiv_pMonomialPoly_eq]
        split_ifs with h0
        · rw [mul_zero]
        · rw [map_smul, smul_mul_assoc, mul_smul_comm]
      simp_rw [hu] at hderiv
      let pred : PMonomialIndex p n → PMonomialIndex p n := fun m' ↦
        Function.update m' j ⟨(m' j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m' j).2⟩
      let d : PMonomialIndex p n → MvPolynomial (Fin n) K := fun q ↦
        if hlt : (q j : ℕ) + 1 < p then
          ((q j : ℕ) + 1 : K) • c (Function.update q j ⟨(q j : ℕ) + 1, hlt⟩)
        else 0
      have hreidx :
          (∑ q : PMonomialIndex p n,
            MvPolynomial.expand p (d q) * pMonomialPoly (R := K) q) = 0 := by
        have hstep : (∑ q : PMonomialIndex p n,
            if (q j : ℕ) + 1 < p then
              MvPolynomial.expand p (d q) * pMonomialPoly (R := K) q
            else 0) =
            ∑ q : PMonomialIndex p n, MvPolynomial.expand p (d q) * pMonomialPoly (R := K) q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs with hlt
          · rfl
          · dsimp [d]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlt), map_zero, zero_mul]
        rw [← hstep, sum_pMonomial_shift_eq n p j _ _ (fun q hq ↦ ?_), hderiv]
        simp only [d, hq, ↓reduceDIte, Function.update_self]
        congr 2
        · push_cast; rfl
        · ext k
          by_cases hk : k = j
          · subst hk; simp
          · simp [hk]
      have hzero_sum : (0 : MvPolynomial (Fin n) K) =
          ∑ q : PMonomialIndex p n, MvPolynomial.expand p ((fun _ ↦ 0) q) *
            pMonomialPoly (R := K) q := by
        simp
      have hu_zero := (existsUnique_poly_pMonomial_decomp K n p 0).unique hzero_sum hreidx.symm
      have hpred : d (pred m) = 0 := (congrFun hu_zero (pred m)).symm
      have hlt : ((pred m) j : ℕ) + 1 < p := by
        simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
      have hmj : ((m j : ℕ) : K) ≠ 0 := by
        intro hc0
        have hdvd : p ∣ (m j : ℕ) := (CharP.cast_eq_zero_iff K p _).mp hc0
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdvd) (not_le.mpr (m j).2)
      have hup : Function.update (pred m) j ⟨((pred m) j : ℕ) + 1, hlt⟩ = m := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [pred, hk]
      simp only [d, hlt, ↓reduceDIte, hup] at hpred
      have hm_eq : (((pred m) j : ℕ) : K) + 1 = ((m j : ℕ) : K) := by
        have hnat : (pred m j : ℕ) + 1 = (m j : ℕ) := by
          simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg Nat.cast hnat
      rw [hm_eq] at hpred
      exact (smul_eq_zero.mp hpred).resolve_left hmj
    have hF0 : F = MvPolynomial.expand p (c 0) := by
      conv_lhs => rw [hc]
      rw [Finset.sum_eq_single 0]
      · simp [pMonomialPoly_def]
      · intro m _ hm0
        rw [hc_zero m hm0, map_zero, zero_mul]
      · simp
    rw [mem_polyDiffConstants_iff]
    exact ⟨c 0, hF0.symm⟩
  · intro hmem
    rw [mem_polyDiffConstants_iff] at hmem
    obtain ⟨Q, rfl⟩ := hmem
    rw [D_poly_eq_zero_iff_forall_pderiv]
    exact fun j ↦ pderiv_expand_eq_zero K n p j Q

/-- For `g ∈ K(z^p)` in prime characteristic `p`, `dg = 0`. -/
theorem D_rat_eq_zero_of_mem_ratDiffConstants [Fact p.Prime] [CharP K p]
    {f : FractionRing (MvPolynomial (Fin n) K)} (hf : f ∈ ratDiffConstants K n p) :
    KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f = 0 := by
  rw [mem_ratDiffConstants_iff] at hf
  obtain ⟨g, rfl⟩ := hf
  obtain ⟨P, Q, hQ0, rfl⟩ := frac_surj K n g
  rw [map_div₀, ratExpandHom_algebraMap, ratExpandHom_algebraMap]
  set EP := MvPolynomial.expand p P
  set EQ := MvPolynomial.expand p Q
  have hEQ0 : EQ ≠ 0 := fun h ↦ hQ0 (MvPolynomial.expand_injective (NeZero.pos p)
    (by simpa [EQ] using h))
  have hEQ' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) EQ ≠ 0 :=
    fun h ↦ hEQ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
      (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
  let algHom := IsScalarTower.toAlgHom K (MvPolynomial (Fin n) K)
    (FractionRing (MvPolynomial (Fin n) K))
  have hDEP : KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ EP) = 0 := by
    change KaehlerDifferential.D K _ (algHom EP) = 0
    rw [← KaehlerDifferential.mapSemilinear_D algHom EP,
      (D_poly_eq_zero_iff K n p EP).mpr ((mem_polyDiffConstants_iff K n p).mpr ⟨P, rfl⟩),
      map_zero]
  have hDEQ : KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
      (algebraMap (MvPolynomial (Fin n) K) _ EQ) = 0 := by
    change KaehlerDifferential.D K _ (algHom EQ) = 0
    rw [← KaehlerDifferential.mapSemilinear_D algHom EQ,
      (D_poly_eq_zero_iff K n p EQ).mpr ((mem_polyDiffConstants_iff K n p).mpr ⟨Q, rfl⟩),
      map_zero]
  have hprod : (algebraMap (MvPolynomial (Fin n) K) _ EP /
      algebraMap (MvPolynomial (Fin n) K) _ EQ) *
      algebraMap (MvPolynomial (Fin n) K) _ EQ =
      algebraMap (MvPolynomial (Fin n) K) _ EP := div_mul_cancel₀ _ hEQ'
  have hleib := congrArg (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))) hprod
  rw [Derivation.leibniz, hDEP, hDEQ, smul_zero, zero_add] at hleib
  exact (smul_eq_zero.mp hleib).resolve_left hEQ'

/-- Characterization `K(z^p) = {f ∈ K(z) : df = 0}` in characteristic `p > 0`
(Proposition 2.3, `main.tex:250-259`). -/
theorem D_rat_eq_zero_iff [Fact p.Prime] [CharP K p]
    (f : FractionRing (MvPolynomial (Fin n) K)) :
    KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f = 0 ↔
      f ∈ ratDiffConstants K n p := by
  constructor
  · intro hDf
    let b := ratPBasis K n p
    have hf : f = ∑ m : PMonomialIndex p n,
        (b.repr f m : FractionRing (MvPolynomial (Fin n) K)) *
          algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) m) := by
      conv_lhs => rw [← basis_sum_repr_univ b f]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [ratPBasis_apply]
      rfl
    have hcoeff_zero : ∀ m : PMonomialIndex p n, m ≠ 0 → b.repr f m = 0 := by
      intro m hm0
      have ⟨j, hj⟩ : ∃ j : Fin n, (m j : ℕ) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        exact hm0 (funext fun j ↦ Fin.ext (hnone j))
      have hDf' := congrArg (fun ω ↦ (ratKaehlerBasis K n).repr ω j) hDf
      rw [map_zero, Finsupp.zero_apply] at hDf'
      conv_lhs at hDf' => rw [hf]
      rw [map_sum, map_sum, finsupp_sum_apply] at hDf'
      have hterm : ∀ m' : PMonomialIndex p n,
          (ratKaehlerBasis K n).repr
            (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))
              ((b.repr f m' : FractionRing (MvPolynomial (Fin n) K)) *
                algebraMap (MvPolynomial (Fin n) K) _ (pMonomialPoly (R := K) m'))) j =
            (b.repr f m' : FractionRing (MvPolynomial (Fin n) K)) *
              algebraMap (MvPolynomial (Fin n) K) _
                (MvPolynomial.pderiv j (pMonomialPoly (R := K) m')) := by
        intro m'
        rw [Derivation.leibniz, D_rat_eq_zero_of_mem_ratDiffConstants K n p (b.repr f m').2,
          smul_zero, add_zero, map_smul, Finsupp.smul_apply, smul_eq_mul,
          ratKaehlerBasis_repr_D_algebraMap]
      simp_rw [hterm] at hDf'
      set pred : PMonomialIndex p n → PMonomialIndex p n := fun m' ↦
        Function.update m' j ⟨(m' j : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (m' j).2⟩
      let c' : PMonomialIndex p n → ratDiffConstants K n p := fun q ↦
        if hlt : (q j : ℕ) + 1 < p then
          ⟨algebraMap K _ (((q j : ℕ) : K) + 1), algebraMap_mem_ratDiffConstants K n p _⟩ *
            b.repr f (Function.update q j ⟨(q j : ℕ) + 1, hlt⟩)
        else 0
      have hlin : (∑ q : PMonomialIndex p n, (c' q : ratDiffConstants K n p) • b q) = 0 := by
        have hstep : (∑ q : PMonomialIndex p n,
            if (q j : ℕ) + 1 < p then (c' q : ratDiffConstants K n p) • b q else 0) =
            ∑ q : PMonomialIndex p n, (c' q : ratDiffConstants K n p) • b q := by
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          split_ifs with hlt
          · rfl
          · dsimp [c']; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hlt), zero_smul]
        have hR : (∑ m' : PMonomialIndex p n,
            (b.repr f m' : FractionRing (MvPolynomial (Fin n) K)) *
              algebraMap (MvPolynomial (Fin n) K) _
                (MvPolynomial.pderiv j (pMonomialPoly (R := K) m'))) =
            ∑ m' : PMonomialIndex p n, if (m' j : ℕ) = 0 then 0 else
              (b.repr f m' : FractionRing (MvPolynomial (Fin n) K)) *
                algebraMap (MvPolynomial (Fin n) K) _
                  (((m' j : ℕ) : K) • pMonomialPoly (R := K) (pred m')) := by
          refine Finset.sum_congr rfl fun m' _ ↦ ?_
          rw [pderiv_pMonomialPoly_eq]
          by_cases h0 : (m' j : ℕ) = 0
          · simp [h0]
          · simp [h0, pred]
        rw [← hstep, sum_pMonomial_shift_eq n p j _ _ (fun q hq ↦ ?_), ← hR, hDf']
        simp only [c', hq, ↓reduceDIte]
        have hidx : pred (Function.update q j ⟨(q j : ℕ) + 1, hq⟩) = q := by
          ext k
          by_cases hk : k = j <;> simp [pred, hk]
        have hval : ((Function.update q j ⟨(q j : ℕ) + 1, hq⟩ j : ℕ) : K) =
            ((q j : ℕ) : K) + 1 := by
          simp
        rw [hidx, hval, Algebra.smul_def (((q j : ℕ) : K) + 1) (pMonomialPoly (R := K) q),
          map_mul, ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) _,
          ← ratPBasis_apply]
        change (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (((q j : ℕ) : K) + 1) *
          (b.repr f (Function.update q j ⟨(q j : ℕ) + 1, hq⟩) : FractionRing _)) *
          ratPBasis K n p q =
          (b.repr f (Function.update q j ⟨(q j : ℕ) + 1, hq⟩) : FractionRing _) *
          (algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (((q j : ℕ) : K) + 1) *
            ratPBasis K n p q)
        ring
      have hc'_zero : ∀ q, c' q = 0 :=
        fun q ↦ (Fintype.linearIndependent_iff.mp b.linearIndependent) c' hlin q
      have hpred := hc'_zero (pred m)
      have hlt : ((pred m) j : ℕ) + 1 < p := by
        simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
      have hup : Function.update (pred m) j ⟨((pred m) j : ℕ) + 1, hlt⟩ = m := by
        ext k
        by_cases hk : k = j
        · subst hk; simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [pred, hk]
      simp only [c', hlt, ↓reduceDIte, hup] at hpred
      have hmj : ((m j : ℕ) : K) ≠ 0 := by
        intro hc0
        have hdvd : p ∣ (m j : ℕ) := (CharP.cast_eq_zero_iff K p _).mp hc0
        exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) hdvd) (not_le.mpr (m j).2)
      have hscalar0 : (⟨algebraMap K _ ((m j : ℕ) : K), algebraMap_mem_ratDiffConstants K n p _⟩ :
          ratDiffConstants K n p) ≠ 0 := by
        intro h0
        apply hmj
        have hval : algebraMap K (FractionRing (MvPolynomial (Fin n) K)) ((m j : ℕ) : K) = 0 :=
          congrArg Subtype.val h0
        exact (FaithfulSMul.algebraMap_eq_zero_iff K (FractionRing (MvPolynomial (Fin n) K))).mp
          hval
      have hm_eq : (((pred m) j : ℕ) : K) + 1 = ((m j : ℕ) : K) := by
        have hnat : (pred m j : ℕ) + 1 = (m j : ℕ) := by
          simp [pred, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact congrArg Nat.cast hnat
      have hmul0 : (⟨algebraMap K _ ((((pred m) j : ℕ) : K) + 1),
          algebraMap_mem_ratDiffConstants K n p _⟩ : ratDiffConstants K n p) =
          ⟨algebraMap K _ ((m j : ℕ) : K), algebraMap_mem_ratDiffConstants K n p _⟩ :=
        Subtype.ext (congrArg (algebraMap K (FractionRing (MvPolynomial (Fin n) K))) hm_eq)
      rw [hmul0] at hpred
      exact (mul_eq_zero.mp hpred).resolve_left hscalar0
    have hf0 : f = (b.repr f 0 : FractionRing (MvPolynomial (Fin n) K)) := by
      conv_lhs => rw [hf]
      rw [Finset.sum_eq_single 0]
      · simp [pMonomialPoly_def]
      · intro m _ hm0
        rw [hcoeff_zero m hm0, ZeroMemClass.coe_zero, zero_mul]
      · simp
    rw [hf0]
    exact (b.repr f 0).2
  · exact D_rat_eq_zero_of_mem_ratDiffConstants K n p

/-- In characteristic `0`, `dF = 0` iff `F` is a constant polynomial `MvPolynomial.C c`. -/
theorem D_poly_eq_zero_iff_charZero [CharZero K] (F : MvPolynomial (Fin n) K) :
    KaehlerDifferential.D K (MvPolynomial (Fin n) K) F = 0 ↔
      F ∈ Set.range (MvPolynomial.C : K →+* MvPolynomial (Fin n) K) := by
  constructor
  · intro hD
    rw [D_poly_eq_zero_iff_forall_pderiv] at hD
    refine ⟨F.coeff 0, ?_⟩
    ext α
    by_cases hα : α = 0
    · simp [hα]
    · have hnotin : α ∉ F.support := by
        intro hmem
        obtain ⟨j, hj⟩ : ∃ j : Fin n, α j ≠ 0 := by
          by_contra hnone
          push Not at hnone
          exact hα (Finsupp.ext hnone)
        let β : Fin n →₀ ℕ := α - Finsupp.single j 1
        have hβ : β + Finsupp.single j 1 = α := by
          ext i
          by_cases hi : i = j
          · subst hi; simp [β, Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
          · simp [β, hi]
        have hcoeff0 : (MvPolynomial.pderiv j F).coeff β = 0 := by
          simp [hD j]
        rw [MvPolynomial.coeff_pderiv, hβ] at hcoeff0
        have hβj : (β j + 1 : K) ≠ 0 := by norm_cast
        have hFc0 : F.coeff α = 0 := (mul_eq_zero.mp hcoeff0).resolve_right hβj
        exact (MvPolynomial.mem_support_iff.mp hmem) hFc0
      rw [MvPolynomial.notMem_support_iff.mp hnotin, MvPolynomial.coeff_C, ite_eq_right]
      exact fun h0 ↦ absurd h0.symm hα
  · rintro ⟨c, rfl⟩
    rw [MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap]

private lemma dvd_of_dvd_mul_of_not_irreducible_dvd {A B C : MvPolynomial (Fin n) K}
    (hA : A ≠ 0) (hdvd : A ∣ B * C)
    (hcop : ∀ π : MvPolynomial (Fin n) K, Irreducible π → ¬ (π ∣ A ∧ π ∣ B)) :
    A ∣ C := by
  classical
  induction A using WfDvdMonoid.induction_on_irreducible generalizing C with
  | zero => exact absurd rfl hA
  | unit u hu => exact hu.dvd
  | mul a π ha0 hπ ih =>
    have hπB : ¬ π ∣ B := fun h ↦ hcop π hπ ⟨dvd_mul_of_dvd_left dvd_rfl a, h⟩
    have hπC : π ∣ C :=
      ((UniqueFactorizationMonoid.irreducible_iff_prime.mp hπ).dvd_or_dvd
        (dvd_trans (dvd_mul_right π a) hdvd)).resolve_left hπB
    obtain ⟨C₀, rfl⟩ := hπC
    have hdvd₀ : a ∣ B * C₀ := by
      rw [mul_left_comm] at hdvd
      exact (mul_dvd_mul_iff_left hπ.ne_zero).mp hdvd
    have hcop₀ : ∀ p, Irreducible p → ¬ (p ∣ a ∧ p ∣ B) :=
      fun p hp ⟨hpa, hpB⟩ ↦ hcop p hp ⟨dvd_mul_of_dvd_right hpa π, hpB⟩
    exact mul_dvd_mul_left π (ih ha0 hdvd₀ hcop₀)

/-- In characteristic `0`, `df = 0` iff `f` is a constant `algebraMap K _ c`. -/
theorem D_rat_eq_zero_iff_charZero [CharZero K]
    (f : FractionRing (MvPolynomial (Fin n) K)) :
    KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K)) f = 0 ↔
      f ∈ Set.range (algebraMap K (FractionRing (MvPolynomial (Fin n) K))) := by
  classical
  constructor
  · intro hDf
    have hex : ∃ d : ℕ, ∃ P Q : MvPolynomial (Fin n) K, Q ≠ 0 ∧ Q.totalDegree = d ∧
        f = algebraMap (MvPolynomial (Fin n) K) _ P /
          algebraMap (MvPolynomial (Fin n) K) _ Q := by
      obtain ⟨P, Q, hQ0, hPQ⟩ := frac_surj K n f
      exact ⟨Q.totalDegree, P, Q, hQ0, rfl, hPQ⟩
    let d₀ := Nat.find hex
    obtain ⟨P, Q, hQ0, hdQ, hf⟩ := Nat.find_spec hex
    have hcop : ∀ π : MvPolynomial (Fin n) K, Irreducible π → ¬ (π ∣ P ∧ π ∣ Q) := by
      rintro π hπ ⟨⟨P', rfl⟩, ⟨Q', rfl⟩⟩
      have hπ0 : π ≠ 0 := hπ.ne_zero
      have hQ'0 : Q' ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
      have hπdeg : 1 ≤ π.totalDegree := by
        by_contra hlt
        obtain ⟨c, rfl⟩ := (totalDegree_eq_zero_iff_C K n π).mp (Nat.lt_one_iff.mp (not_le.mp hlt))
        have hc0 : c ≠ 0 := fun hc ↦ hπ0 (by simp [hc])
        exact hπ.not_isUnit (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C c⁻¹, by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩)
      have hlt : Q'.totalDegree < d₀ := by
        dsimp only [d₀]
        rw [← hdQ, MvPolynomial.totalDegree_mul_of_isDomain hπ0 hQ'0]
        omega
      have hf' : f = algebraMap (MvPolynomial (Fin n) K) _ P' /
          algebraMap (MvPolynomial (Fin n) K) _ Q' := by
        rw [hf, map_mul, map_mul]
        have hπ_rat : algebraMap (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) π ≠ 0 :=
          fun h ↦ hπ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
            (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
        exact mul_div_mul_left _ _ hπ_rat
      exact Nat.find_min hex hlt ⟨P', Q', hQ'0, rfl, hf'⟩
    have hQ' : algebraMap (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) Q ≠ 0 :=
      fun h ↦ hQ0 (IsFractionRing.injective (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h))
    have hprod : f * algebraMap (MvPolynomial (Fin n) K) _ Q =
        algebraMap (MvPolynomial (Fin n) K) _ P := by
      rw [hf, div_mul_cancel₀ _ hQ']
    have hleib := congrArg (KaehlerDifferential.D K (FractionRing (MvPolynomial (Fin n) K))) hprod
    rw [Derivation.leibniz, hDf, smul_zero, add_zero] at hleib
    have hpderiv_Q : ∀ j : Fin n, MvPolynomial.pderiv j Q = 0 := by
      intro j
      have hj := congrArg (fun ω ↦ (ratKaehlerBasis K n).repr ω j) hleib
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, ratKaehlerBasis_repr_D_algebraMap,
        ratKaehlerBasis_repr_D_algebraMap, hf] at hj
      have hj_poly : Q * MvPolynomial.pderiv j P = P * MvPolynomial.pderiv j Q := by
        apply IsFractionRing.injective (MvPolynomial (Fin n) K)
          (FractionRing (MvPolynomial (Fin n) K))
        rw [map_mul, map_mul]
        have hj' : algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) P /
              algebraMap (MvPolynomial (Fin n) K) _ Q *
              algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.pderiv j Q) =
            algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.pderiv j P) := hj
        field_simp [hQ'] at hj'
        exact hj'.symm
      have hdvdQ : Q ∣ MvPolynomial.pderiv j Q :=
        dvd_of_dvd_mul_of_not_irreducible_dvd K n hQ0 ⟨MvPolynomial.pderiv j P, hj_poly.symm⟩
          (fun π hπ ⟨hQπ, hPπ⟩ ↦ hcop π hπ ⟨hPπ, hQπ⟩)
      by_cases hpj : MvPolynomial.pderiv j Q = 0
      · exact hpj
      · obtain ⟨R, hR⟩ := hdvdQ
        have hR0 : R ≠ 0 := fun h0 ↦ hpj (by simp [hR, h0])
        have hdeg : (MvPolynomial.pderiv j Q).totalDegree = Q.totalDegree + R.totalDegree := by
          rw [hR, MvPolynomial.totalDegree_mul_of_isDomain hQ0 hR0]
        by_cases hQdeg : Q.totalDegree = 0
        · obtain ⟨q, rfl⟩ := (totalDegree_eq_zero_iff_C K n Q).mp hQdeg
          simp at hpj
        · have hd_le := pderiv_totalDegree_le K n j Q
          omega
    have hDQ0 : KaehlerDifferential.D K (MvPolynomial (Fin n) K) Q = 0 :=
      (D_poly_eq_zero_iff_forall_pderiv K n Q).mpr hpderiv_Q
    obtain ⟨q, rfl⟩ := (D_poly_eq_zero_iff_charZero K n Q).mp hDQ0
    have hq0 : q ≠ 0 := fun h0 ↦ hQ0 (by simp [h0])
    have hf_poly : f = algebraMap (MvPolynomial (Fin n) K) _ (MvPolynomial.C q⁻¹ * P) := by
      rw [hf, map_mul, MvPolynomial.C_eq_algebraMap,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) _,
        ← IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K) _, map_inv₀]
      field_simp [hq0]
    have hpderiv_poly : ∀ j : Fin n, MvPolynomial.pderiv j (MvPolynomial.C q⁻¹ * P) = 0 := by
      intro j
      have h0 := congrArg (fun ω ↦ (ratKaehlerBasis K n).repr ω j) hDf
      rw [hf_poly, ratKaehlerBasis_repr_D_algebraMap, map_zero, Finsupp.zero_apply] at h0
      exact IsFractionRing.injective (MvPolynomial (Fin n) K)
        (FractionRing (MvPolynomial (Fin n) K)) (by simpa using h0)
    obtain ⟨c, hc⟩ := (D_poly_eq_zero_iff_charZero K n _).mp
      ((D_poly_eq_zero_iff_forall_pderiv K n _).mpr hpderiv_poly)
    refine ⟨c, ?_⟩
    rw [hf_poly, ← hc, MvPolynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, rfl⟩
    exact Derivation.map_algebraMap _ _

end DiffConstantsChar

end Papers.arxiv_2102_00520
