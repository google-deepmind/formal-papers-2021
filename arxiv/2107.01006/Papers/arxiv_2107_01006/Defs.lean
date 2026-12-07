module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander J. Sutherland, "G.N. Chebotarev's
   "On the Problem of Resolvents"", arXiv:2107.01006 (v2), https://arxiv.org/abs/2107.01006.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Minpoly.Tschirnhaus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.Polynomial.Tschirnhaus

import Mathlib.FieldTheory.SplittingField.Construction

/-!
# Definitions for Chebotarev's "On the Problem of Resolvents"

This module defines the algebraic and geometric objects for G. N. Chebotarev's 1954 paper
"On the Problem of Resolvents" (English translation `arXiv:2107.01006v2`):

1. **Generic degree-$n$ equation (`genericPoly`)**: the monic polynomial
   $f(x) = x^n + a_1 x^{n-1} + \cdots + a_n$ over $k(a_1, \dots, a_n)$.
2. **Tschirnhaus transformations and homogeneous coefficient forms**: for a monic degree-$n$
   polynomial $f$ and transformation $T(x) = \sum_{i=0}^{n-1} t_i x^i$, the coefficients
   $C_1, \dots, C_n$ of `f.tschirnhausPolynomial T` are realized as homogeneous polynomials
   `tschirnhausCoeffForm f k` of degree $k + 1$ in $(t_0, \dots, t_{n-1})$.
3. **Quadratic and cubic Taylor/polar expansions**: characteristic-free expansion of homogeneous
   degree-$3$ polynomials at a base point (`cubicPolarLinear`, `cubicPolarQuad`).
4. **Recursive $s$-parameter resolvents**: `HasDirectParamResolvent` and
   `AdmitsParamResolvent` formalizing the recursive definition of $s$-parameter resolvents and
   secondary resolvent towers inside a fixed algebraically closed ambient field $\Omega$.

## Main declarations

- `GenCoeffField`, `genericCoeff`, `genericPoly`, `genericPoly_monic`, `genericPoly_natDegree`.
- `tschirnhausPoly`, `affineTschirnhausPoly`, `tschirnhausCoeff`, `tschirnhausCoeffForm`,
  `eval_tschirnhausCoeffForm`, `isHomogeneous_tschirnhausCoeffForm`.
- `linearMapOfHomog`, `quadraticFormOfHomog`, `cubicPolarLinear`, `cubicPolarQuad`,
  `eval_smul_add_cubic`, `cubicPolarLinear_self`.
- `HasDirectParamResolvent`, `HasNormalizedParamResolvent`, `AdmitsParamResolvent`.
- `AdmitsParamResolvent.mono`, `admitsParamResolvent_of_coeff_mem_adjoin`,
  `admitsParamResolvent_of_natDegree_le_one`, `admitsParamResolvent_one_radical`.

## Source correspondence

- `main.tex` (`arXiv:2107.01006v2`):
  - Setup & Eq. (1)–(2) (lines 230–248): `genericPoly`, `tschirnhausPoly`,
    `affineTschirnhausPoly`, `tschirnhausCoeff`, `tschirnhausCoeffForm`,
    `isHomogeneous_tschirnhausCoeffForm`.
  - Definition of $s$-parameter resolvent (line 250): `HasDirectParamResolvent`,
    `AdmitsParamResolvent`.
  - Eq. (3) normalized form (line 254): `HasNormalizedParamResolvent`.
  - Tangent hyperplane / Taylor expansion (lines 292–303, 324–336): `cubicPolarLinear`,
    `cubicPolarQuad`, `eval_smul_add_cubic`.

## Formalization notes

See `README.md#formalization-notes`. Here we work with homogeneous Tschirnhaus coordinates
$t \in K^n \setminus \{0\}$ (covering both the affine chart $t_{n-1} = 1$ of `main.tex:238` and
points at infinity $t_{n-1} = 0$) as noted in the Translator's Note (`main.tex:229`).
-/

public section

namespace Papers.arxiv_2107_01006

open Polynomial

section GenericPolynomial

/-- The field of rational functions $k(a_1, \dots, a_n)$ in $n$ indeterminates over $k$. -/
@[nolint defsWithUnderscore]
abbrev GenCoeffField (k : Type*) [Field k] (n : ℕ) : Type _ :=
  FractionRing (MvPolynomial (Fin n) k)

/-- The $j$-th indeterminate coefficient $a_{j+1}$ inside `GenCoeffField k n`. -/
@[nolint defsWithUnderscore]
noncomputable def genericCoeff (k : Type*) [Field k] (n : ℕ) (j : Fin n) :
    GenCoeffField k n :=
  algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n) (MvPolynomial.X j)

lemma genericCoeff_def (k : Type*) [Field k] (n : ℕ) (j : Fin n) :
    genericCoeff k n j =
      algebraMap (MvPolynomial (Fin n) k) (GenCoeffField k n) (MvPolynomial.X j) := by
  rfl

/-- The general degree-$n$ monic equation $x^n + a_1 x^{n-1} + \dots + a_n$ over
$k(a_1, \dots, a_n)$. -/
@[nolint defsWithUnderscore]
noncomputable def genericPoly (k : Type*) [Field k] (n : ℕ) : (GenCoeffField k n)[X] :=
  X ^ n + ∑ j : Fin n, C (genericCoeff k n j) * X ^ (n - 1 - (j : ℕ))

lemma genericPoly_def (k : Type*) [Field k] (n : ℕ) :
    genericPoly k n = X ^ n + ∑ j : Fin n, C (genericCoeff k n j) * X ^ (n - 1 - (j : ℕ)) := by
  rfl

private lemma degree_sum_generic_lt (k : Type*) [Field k] {n : ℕ} (hn : 1 ≤ n) :
    (∑ j : Fin n, C (genericCoeff k n j) * X ^ (n - 1 - (j : ℕ))).degree < (n : WithBot ℕ) := by
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun j _ ↦
    (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hn Nat.zero_lt_one)))

/-- `genericPoly k n` is monic for every `n : ℕ` (for `n = 0` it equals `1`). -/
theorem genericPoly_monic (k : Type*) [Field k] (n : ℕ) : (genericPoly k n).Monic := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [genericPoly]
  · rw [genericPoly_def]
    exact Polynomial.monic_X_pow_add (degree_sum_generic_lt k hn)

/-- `genericPoly k n` has degree `n` for every `n : ℕ`. -/
@[simp]
theorem genericPoly_natDegree (k : Type*) [Field k] (n : ℕ) :
    (genericPoly k n).natDegree = n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [genericPoly]
  · rw [genericPoly_def]
    have hlt := degree_sum_generic_lt k hn
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt (by simpa using hlt),
      Polynomial.natDegree_X_pow]

@[simp]
theorem genericPoly_ne_zero (k : Type*) [Field k] (n : ℕ) : genericPoly k n ≠ 0 :=
  (genericPoly_monic k n).ne_zero

theorem genericPoly_coeff_sub (k : Type*) [Field k] {n : ℕ} (j : Fin n) :
    (genericPoly k n).coeff (n - 1 - (j : ℕ)) = genericCoeff k n j := by
  rw [genericPoly_def, coeff_add, coeff_X_pow]
  have hne : n - 1 - (j : ℕ) ≠ n := by omega
  simp only [hne, ↓reduceIte, zero_add, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hidx : n - 1 - (j : ℕ) ≠ n - 1 - (i : ℕ) := by
      intro heq; apply hij; exact Fin.ext (by omega)
    simp [hidx]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end GenericPolynomial

section TschirnhausForms

variable {K : Type*} [Field K]

/-- The Tschirnhaus transformation polynomial $\sum_{i=0}^{n-1} t_i x^i$ associated to a
homogeneous coordinate vector `t : Fin n → K`. -/
@[nolint defsWithUnderscore]
noncomputable def tschirnhausPoly {n : ℕ} (t : Fin n → K) : K[X] :=
  ∑ i : Fin n, C (t i) * X ^ (i : ℕ)

lemma tschirnhausPoly_def {n : ℕ} (t : Fin n → K) :
    tschirnhausPoly t = ∑ i : Fin n, C (t i) * X ^ (i : ℕ) := by
  rfl

@[simp]
lemma tschirnhausPoly_zero {n : ℕ} : tschirnhausPoly (0 : Fin n → K) = 0 := by
  simp [tschirnhausPoly]

@[simp]
lemma tschirnhausPoly_add {n : ℕ} (t u : Fin n → K) :
    tschirnhausPoly (t + u) = tschirnhausPoly t + tschirnhausPoly u := by
  simp only [tschirnhausPoly_def, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
lemma tschirnhausPoly_smul {n : ℕ} (c : K) (t : Fin n → K) :
    tschirnhausPoly (c • t) = C c * tschirnhausPoly t := by
  simp only [tschirnhausPoly_def, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem tschirnhausPoly_eval {n : ℕ} (t : Fin n → K) (x : K) :
    (tschirnhausPoly t).eval x = ∑ i : Fin n, t i * x ^ (i : ℕ) := by
  simp [tschirnhausPoly_def, eval_finsetSum]

theorem natDegree_tschirnhausPoly_lt {n : ℕ} (hn : 1 ≤ n) (t : Fin n → K) :
    (tschirnhausPoly t).natDegree < n := by
  by_cases h0 : tschirnhausPoly t = 0
  · simp [h0]; omega
  · have hdeg : (tschirnhausPoly t).degree < (n : WithBot ℕ) := by
      rw [tschirnhausPoly_def]
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      exact (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun i _ ↦
        (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.mpr i.2)
    exact (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg

theorem tschirnhausPoly_eq_zero_iff {n : ℕ} (t : Fin n → K) :
    tschirnhausPoly t = 0 ↔ t = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hc := congrArg (fun p : K[X] ↦ p.coeff (i : ℕ)) h
  simp only [tschirnhausPoly_def, coeff_zero, finsetSum_coeff, coeff_C_mul_X_pow] at hc
  rw [Finset.sum_eq_single i] at hc
  · simpa using hc
  · intro j _ hj
    simp [Fin.val_ne_of_ne hj.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Affine-chart Tschirnhaus polynomial $t_0 + t_1 x + \dots + t_{n-2} x^{n-2} + x^{n-1}$
(`main.tex:238`). -/
@[nolint defsWithUnderscore]
noncomputable def affineTschirnhausPoly {n : ℕ} (t : Fin (n - 1) → K) : K[X] :=
  tschirnhausPoly fun i : Fin n ↦ if h : (i : ℕ) < n - 1 then t ⟨i, h⟩ else 1

lemma affineTschirnhausPoly_def {n : ℕ} (t : Fin (n - 1) → K) :
    affineTschirnhausPoly t =
      tschirnhausPoly fun i : Fin n ↦ if h : (i : ℕ) < n - 1 then t ⟨i, h⟩ else 1 := by
  rfl

/-- The $(k+1)$-st coefficient $C_{k+1}$ of the Tschirnhaus transform
$y^n + C_1 y^{n-1} + \dots + C_n$ of a degree-$n$ monic polynomial `f`. -/
@[nolint defsWithUnderscore]
noncomputable def tschirnhausCoeff {n : ℕ} (f : K[X]) (t : Fin n → K) (k : Fin n) : K :=
  (f.tschirnhausPolynomial (tschirnhausPoly t)).coeff (n - 1 - (k : ℕ))

lemma tschirnhausCoeff_def {n : ℕ} (f : K[X]) (t : Fin n → K) (k : Fin n) :
    tschirnhausCoeff f t k =
      (f.tschirnhausPolynomial (tschirnhausPoly t)).coeff (n - 1 - (k : ℕ)) := by
  rfl

/-- Universal multivariate polynomial in `t₀, ..., t_{n-1}` representing the $(k+1)$-st
Tschirnhaus coefficient $C_{k+1}$. -/
@[nolint defsWithUnderscore]
noncomputable def tschirnhausCoeffForm {n : ℕ} (f : K[X]) (k : Fin n) : MvPolynomial (Fin n) K :=
  ((f.map MvPolynomial.C).tschirnhausPolynomial
    (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ))).coeff (n - 1 - (k : ℕ))

lemma tschirnhausCoeffForm_def {n : ℕ} (f : K[X]) (k : Fin n) :
    tschirnhausCoeffForm f k =
      ((f.map MvPolynomial.C).tschirnhausPolynomial
        (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ))).coeff (n - 1 - (k : ℕ)) := by
  rfl

/-- Evaluating `tschirnhausCoeffForm f k` at `t : Fin n → K` yields `tschirnhausCoeff f t k`. -/
@[simp]
theorem eval_tschirnhausCoeffForm {n : ℕ} {f : K[X]} (hf : f.Monic) (t : Fin n → K)
    (k : Fin n) :
    MvPolynomial.eval t (tschirnhausCoeffForm f k) = tschirnhausCoeff f t k := by
  let ev : MvPolynomial (Fin n) K →+* K := MvPolynomial.eval t
  have h1 : (f.map MvPolynomial.C).map ev = f := by
    rw [Polynomial.map_map]
    have hcomp : ev.comp MvPolynomial.C = RingHom.id K := by ext a; simp [ev]
    rw [hcomp, Polynomial.map_id]
  have h2 : (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ)).map ev = tschirnhausPoly t := by
    simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_X, tschirnhausPoly_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [ev]
  rw [tschirnhausCoeffForm_def, ← Polynomial.coeff_map,
    Polynomial.map_tschirnhausPolynomial (hf.map MvPolynomial.C) _ ev, h1, h2,
    tschirnhausCoeff_def]

private lemma isHomogeneous_of_map_injective {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) {d : ℕ} {P : MvPolynomial σ R}
    (h : (MvPolynomial.map φ P).IsHomogeneous d) : P.IsHomogeneous d := by
  intro m hm
  apply h
  rw [MvPolynomial.coeff_map]
  exact fun h0 ↦ hm (hφ (h0.trans (map_zero φ).symm))

/-- `tschirnhausCoeffForm f k` is homogeneous of degree `(k : ℕ) + 1` in $(t_0, \dots, t_{n-1})$
whenever `f` is monic of degree `n` (`main.tex:248`). -/
theorem isHomogeneous_tschirnhausCoeffForm {n : ℕ} {f : K[X]} (hf : f.Monic)
    (hdeg : f.natDegree = n) (k : Fin n) :
    (tschirnhausCoeffForm f k).IsHomogeneous ((k : ℕ) + 1) := by
  let L := f.SplittingField
  let φ : K →+* L := algebraMap K L
  have hφ : Function.Injective φ := φ.injective
  refine isHomogeneous_of_map_injective hφ ?_
  let mapMv : MvPolynomial (Fin n) K →+* MvPolynomial (Fin n) L := MvPolynomial.map φ
  let fL : (MvPolynomial (Fin n) L)[X] := (f.map φ).map MvPolynomial.C
  let TL : (MvPolynomial (Fin n) L)[X] :=
    ∑ i : Fin n, C (MvPolynomial.X i : MvPolynomial (Fin n) L) * X ^ (i : ℕ)
  have heq_coeff :
      MvPolynomial.map φ (tschirnhausCoeffForm f k) =
        (fL.tschirnhausPolynomial TL).coeff (n - 1 - (k : ℕ)) := by
    rw [tschirnhausCoeffForm_def]
    change mapMv (((f.map MvPolynomial.C).tschirnhausPolynomial
      (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ))).coeff (n - 1 - (k : ℕ))) = _
    rw [← Polynomial.coeff_map, Polynomial.map_tschirnhausPolynomial (hf.map MvPolynomial.C)]
    have hfL : (f.map MvPolynomial.C).map mapMv = fL := by
      dsimp only [fL]
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1; ext a; simp [mapMv]
    have hTL : (∑ i : Fin n, C (MvPolynomial.X i) * X ^ (i : ℕ)).map mapMv = TL := by
      simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, TL]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mapMv]
    rw [hfL, hTL]
  rw [heq_coeff]
  have hsL : (f.map φ).Splits := IsSplittingField.splits L f
  have hsplit : fL.Splits := hsL.map MvPolynomial.C
  have hmonL : fL.Monic := (hf.map φ).map MvPolynomial.C
  rw [Polynomial.tschirnhausPolynomial_eq_prod_roots hmonL hsplit]
  have hroots : fL.roots = (f.map φ).roots.map MvPolynomial.C :=
    hsL.roots_map_of_injective (MvPolynomial.C_injective (Fin n) L)
  have hcard : fL.roots.card = n := by
    rw [hroots, Multiset.card_map, hsL.natDegree_eq_card_roots.symm, hf.natDegree_map φ, hdeg]
  have hhom_root : ∀ α ∈ fL.roots, (TL.eval α).IsHomogeneous 1 := by
    intro α hα
    rw [hroots, Multiset.mem_map] at hα
    obtain ⟨r, _, rfl⟩ := hα
    simp only [TL, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
    rw [mul_comm, ← MvPolynomial.C_pow]
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (r ^ (i : ℕ))).mul
      (MvPolynomial.isHomogeneous_X L i)
  have hprod_hom : ∀ s : Multiset (MvPolynomial (Fin n) L),
      (∀ p ∈ s, p.IsHomogeneous 1) →
      ∀ m : ℕ, m ≤ s.card →
      ((s.map fun b ↦ X - C b).prod.coeff m).IsHomogeneous (s.card - m) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      simpa using MvPolynomial.isHomogeneous_one (Fin n) L
    | @cons a s ih =>
      intro m hm
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      have ha : a.IsHomogeneous 1 := hs a (Multiset.mem_cons_self a s)
      have hs' : ∀ p ∈ s, p.IsHomogeneous 1 := fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp)
      let P := (s.map fun b ↦ X - C b).prod
      have hP_deg : P.natDegree ≤ s.card := by
        refine (Polynomial.natDegree_multiset_prod_le _).trans ?_
        rw [Multiset.map_map]
        simp only [Function.comp_def, Polynomial.natDegree_X_sub_C, Multiset.map_const',
          Multiset.sum_replicate, smul_eq_mul, mul_one, le_refl]
      change ((X - C a) * P).coeff m |>.IsHomogeneous (s.card + 1 - m)
      rw [sub_mul, X_mul]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [coeff_sub, coeff_mul_X_zero, coeff_C_mul, zero_sub]
        have h0 := ih hs' 0 (Nat.zero_le s.card)
        rw [Nat.sub_zero] at h0 ⊢
        simpa [add_comm] using (ha.mul h0).neg
      · have hprev : (P * X).coeff m = P.coeff (m - 1) := by
          obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          simp
        rw [coeff_sub, hprev, coeff_C_mul]
        have h1 : (P.coeff (m - 1)).IsHomogeneous (s.card + 1 - m) := by
          have hm1 : m - 1 ≤ s.card := by rw [Multiset.card_cons] at hm; omega
          have heq : s.card - (m - 1) = s.card + 1 - m := by
            rw [Multiset.card_cons] at hm; omega
          exact heq ▸ ih hs' (m - 1) hm1
        by_cases hms : m ≤ s.card
        · have h2 := ha.mul (ih hs' m hms)
          have heq : 1 + (s.card - m) = s.card + 1 - m := by omega
          exact h1.sub (heq ▸ h2)
        · have hP0 : P.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          rw [hP0, mul_zero, sub_zero]
          exact h1
  have hfin := hprod_hom (fL.roots.map TL.eval) (fun p hp ↦ by
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hp
    exact hhom_root α hα) (n - 1 - (k : ℕ)) (by rw [Multiset.card_map, hcard]; omega)
  rw [Multiset.card_map, hcard] at hfin
  have heq : n - (n - 1 - (k : ℕ)) = (k : ℕ) + 1 := by omega
  exact heq ▸ hfin

private lemma homog_one_exists_single {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.degree = 1) : ∃ i : Fin n, m = Finsupp.single i 1 := by
  have hne : m ≠ 0 := by intro h; simp [h] at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi0 : m i ≠ 0 := Finsupp.mem_support_iff.mp hi
  rw [Finsupp.degree_eq_sum] at hm
  have hi_le : m i ≤ ∑ x : Fin n, m x :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have hi1 : m i = 1 := by omega
  refine ⟨i, Finsupp.ext fun k ↦ ?_⟩
  by_cases hk : k = i
  · subst hk; simp [hi1]
  · have hpair : ∑ x ∈ ({i, k} : Finset (Fin n)), m x ≤ ∑ x : Fin n, m x :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    rw [Finset.sum_pair (Ne.symm hk)] at hpair
    have hk0 : m k = 0 := by omega
    simp [hk, hk0]

private lemma homog_two_exists_single_add_single {n : ℕ} {m : Fin n →₀ ℕ}
    (hm : m.degree = 2) :
    ∃ i j : Fin n, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  have hne : m ≠ 0 := by intro h; simp [h] at hm
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi1 : 1 ≤ m i := Nat.succ_le_of_lt (Finsupp.mem_support_iff.mp hi |> Nat.pos_of_ne_zero)
  let m' := m - Finsupp.single i 1
  have hm' : m = Finsupp.single i 1 + m' := by
    ext k; by_cases hk : k = i
    · subst hk; simp [m', Nat.add_sub_of_le hi1]
    · simp [m', hk]
  have hm'deg : m'.degree = 1 := by
    have := congrArg Finsupp.degree hm'
    rw [map_add, Finsupp.degree_single, hm] at this
    omega
  obtain ⟨j, hj⟩ := homog_one_exists_single hm'deg
  exact ⟨i, j, hm'.trans (congrArg _ hj)⟩

/-- The linear map `(Fin n → K) →ₗ[K] K` induced by a homogeneous degree-`1` polynomial. -/
@[nolint defsWithUnderscore]
noncomputable def linearMapOfHomog {n : ℕ} (P : MvPolynomial (Fin n) K) :
    (Fin n → K) →ₗ[K] K :=
  ∑ i : Fin n, P.coeff (Finsupp.single i 1) • LinearMap.proj i

lemma linearMapOfHomog_def {n : ℕ} (P : MvPolynomial (Fin n) K) :
    linearMapOfHomog P = ∑ i : Fin n, P.coeff (Finsupp.single i 1) • LinearMap.proj i := by
  rfl

@[simp]
theorem linearMapOfHomog_apply {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous 1) (x : Fin n → K) :
    linearMapOfHomog P x = MvPolynomial.eval x P := by
  classical
  have hm_deg : ∀ {m : Fin n →₀ ℕ}, m ∈ P.support → m.degree = 1 := fun hm ↦ by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [linearMapOfHomog_def, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  rw [P.as_sum, map_sum]
  have hsub : P.support ⊆ Finset.univ.image (fun i : Fin n ↦ Finsupp.single i 1) := by
    intro m hm
    obtain ⟨i, rfl⟩ := homog_one_exists_single (hm_deg hm)
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  symm
  rw [Finset.sum_subset hsub (fun m _ hm ↦ by
    have h0 : P.coeff m = 0 := by simpa [MvPolynomial.mem_support_iff] using hm
    simp [h0])]
  rw [Finset.sum_image (fun i _ j _ hij ↦
    Finsupp.single_left_injective (by decide : (1 : ℕ) ≠ 0) hij)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [MvPolynomial.eval_monomial, Finsupp.prod_single_index]

/-- Auxiliary bilinear form `(Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] K` representing a homogeneous
degree-`2` polynomial `P`. -/
@[nolint defsWithUnderscore]
noncomputable def bilinOfHomog {n : ℕ} (P : MvPolynomial (Fin n) K)
    (hP : P.IsHomogeneous 2) : LinearMap.BilinForm K (Fin n → K) :=
  ∑ m ∈ P.support.attach,
    let hij := homog_two_exists_single_add_single (by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp m.2))
    P.coeff m.1 • (LinearMap.proj hij.choose).smulRight (LinearMap.proj hij.choose_spec.choose)

/-- The quadratic form `QuadraticForm K (Fin n → K)` induced by a homogeneous degree-`2`
polynomial `P`. -/
@[nolint defsWithUnderscore]
noncomputable def quadraticFormOfHomog {n : ℕ} (P : MvPolynomial (Fin n) K)
    (hP : P.IsHomogeneous 2) : QuadraticForm K (Fin n → K) :=
  (bilinOfHomog P hP).toQuadraticMap

lemma quadraticFormOfHomog_def {n : ℕ} (P : MvPolynomial (Fin n) K)
    (hP : P.IsHomogeneous 2) :
    quadraticFormOfHomog P hP = (bilinOfHomog P hP).toQuadraticMap := by
  rfl

@[simp]
theorem quadraticFormOfHomog_apply {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous 2) (x : Fin n → K) :
    quadraticFormOfHomog P hP x = MvPolynomial.eval x P := by
  classical
  rw [quadraticFormOfHomog_def, LinearMap.BilinMap.toQuadraticMap_apply, bilinOfHomog]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, LinearMap.proj_apply, smul_eq_mul]
  conv_rhs => rw [P.as_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmdeg : m.1.degree = 2 := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp m.2)
  have e := (homog_two_exists_single_add_single hmdeg).choose_spec.choose_spec
  have he' : (m.1 : Fin n →₀ ℕ).prod (fun k b ↦ x k ^ b) =
      x (homog_two_exists_single_add_single hmdeg).choose *
        x (homog_two_exists_single_add_single hmdeg).choose_spec.choose := by
    conv_lhs => rw [e]
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  rw [MvPolynomial.eval_monomial, he']

end TschirnhausForms

section CubicPolar

variable {K : Type*} [Field K]

/-- Univariate polynomial in `T` obtained by evaluating a multivariate polynomial `P` at
`T • p + w` over `MvPolynomial (Fin n) K`. -/
private noncomputable def shiftLinePoly {n : ℕ} (P : MvPolynomial (Fin n) K) (p : Fin n → K) :
    Polynomial (MvPolynomial (Fin n) K) :=
  MvPolynomial.eval₂ (C.comp MvPolynomial.C)
    (fun i ↦ C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i)) P

private lemma eval_shiftLinePoly {n : ℕ} (P : MvPolynomial (Fin n) K) (p w : Fin n → K) (s : K) :
    Polynomial.eval s ((shiftLinePoly P p).map (MvPolynomial.eval w)) =
      MvPolynomial.eval (s • p + w) P := by
  let φ : Polynomial (MvPolynomial (Fin n) K) →+* K :=
    (Polynomial.evalRingHom s).comp (Polynomial.mapRingHom (MvPolynomial.eval w))
  change φ (shiftLinePoly P p) = MvPolynomial.eval (s • p + w) P
  rw [shiftLinePoly, MvPolynomial.hom_eval₂]
  have h1 : φ.comp (C.comp MvPolynomial.C) = RingHom.id K := by
    ext a; simp [φ]
  have h2 : (fun i ↦ φ (C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i))) = s • p + w := by
    ext i
    simp [φ, mul_comm s (p i)]
  rw [h1, h2]
  rfl

private lemma coeff_shiftLinePoly_monomial_isHomogeneous {n : ℕ} (p : Fin n → K) :
    ∀ (m : Fin n →₀ ℕ) (k : ℕ),
      ((shiftLinePoly (MvPolynomial.monomial m (1 : K)) p).coeff k).IsHomogeneous
          (m.degree - k) ∧
        (m.degree < k → (shiftLinePoly (MvPolynomial.monomial m (1 : K)) p).coeff k = 0) := by
  intro m
  induction m using Finsupp.induction with
  | zero =>
    intro k
    rw [MvPolynomial.monomial_zero', shiftLinePoly, map_one, map_zero]
    rcases eq_or_ne k 0 with rfl | hk
    · simp [MvPolynomial.isHomogeneous_one]
    · simp [Polynomial.coeff_one, hk, MvPolynomial.isHomogeneous_zero, Nat.pos_of_ne_zero hk]
  | @single_add i b m _ hb ih =>
    have hadd : ∀ (t : ℕ) (Q : Polynomial (MvPolynomial (Fin n) K)) (D : ℕ),
        (∀ k, (Q.coeff k).IsHomogeneous (D - k) ∧ (D < k → Q.coeff k = 0)) →
        ∀ k, (((C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i)) ^ t * Q).coeff
            k).IsHomogeneous (t + D - k) ∧
          (t + D < k →
            ((C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i)) ^ t * Q).coeff k = 0) := by
      intro t
      induction t with
      | zero =>
        intro Q D hQ k
        simpa using hQ k
      | succ t iht =>
        intro Q D hQ k
        rw [pow_succ', mul_assoc]
        let L := C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i)
        let R := L ^ t * Q
        have hR := iht Q D hQ
        have heq : L * R = C (MvPolynomial.C (p i)) * (X * R) + C (MvPolynomial.X i) * R := by
          dsimp [L]; ring
        rw [heq, coeff_add, coeff_C_mul, coeff_C_mul]
        rcases eq_or_ne k 0 with rfl | hk
        · simp only [coeff_X_mul_zero, mul_zero, zero_add]
          refine ⟨?_, fun hlt ↦ by omega⟩
          have h0 := (hR 0).1
          rw [Nat.sub_zero] at h0 ⊢
          have heq0 : 1 + (t + D) = t + 1 + D := by omega
          exact heq0 ▸ (MvPolynomial.isHomogeneous_X K i).mul h0
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          simp only [coeff_X_mul]
          refine ⟨?_, fun hlt ↦ ?_⟩
          · have hA : (MvPolynomial.C (p i) * R.coeff k').IsHomogeneous
                (t + 1 + D - (k' + 1)) := by
              have heqA : 0 + (t + D - k') = t + 1 + D - (k' + 1) := by omega
              exact heqA ▸ (MvPolynomial.isHomogeneous_C (Fin n) (p i)).mul (hR k').1
            have hB : (MvPolynomial.X i * R.coeff (k' + 1)).IsHomogeneous
                (t + 1 + D - (k' + 1)) := by
              by_cases hgt : t + D < k' + 1
              · rw [(hR (k' + 1)).2 hgt, mul_zero]
                exact MvPolynomial.isHomogeneous_zero _ _ _
              · have heqB : 1 + (t + D - (k' + 1)) = t + 1 + D - (k' + 1) := by omega
                exact heqB ▸ (MvPolynomial.isHomogeneous_X K i).mul (hR (k' + 1)).1
            exact hA.add hB
          · rw [(hR k').2 (by omega), (hR (k' + 1)).2 (by omega), mul_zero, mul_zero, add_zero]
    have hm_single : MvPolynomial.monomial (Finsupp.single i b + m) (1 : K) =
        MvPolynomial.monomial (Finsupp.single i b) 1 * MvPolynomial.monomial m 1 := by
      rw [MvPolynomial.monomial_mul_monomial, mul_one]
    rw [hm_single, map_add Finsupp.degree, Finsupp.degree_single]
    change ∀ k, ((shiftLinePoly (MvPolynomial.monomial (Finsupp.single i b) (1 : K) *
        MvPolynomial.monomial m 1) p).coeff k).IsHomogeneous (b + m.degree - k) ∧
      (b + m.degree < k → (shiftLinePoly (MvPolynomial.monomial (Finsupp.single i b) (1 : K) *
        MvPolynomial.monomial m 1) p).coeff k = 0)
    have hmul_sl : shiftLinePoly (MvPolynomial.monomial (Finsupp.single i b) (1 : K) *
        MvPolynomial.monomial m 1) p =
        (C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i)) ^ b *
          shiftLinePoly (MvPolynomial.monomial m 1) p := by
      rw [shiftLinePoly, MvPolynomial.eval₂_mul, ← MvPolynomial.X_pow_eq_monomial,
        MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
      rfl
    rw [hmul_sl]
    exact hadd b _ m.degree ih

private lemma coeff_shiftLinePoly_isHomogeneous {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous d) (p : Fin n → K) (k : ℕ) :
    ((shiftLinePoly P p).coeff k).IsHomogeneous (d - k) ∧
      (d < k → (shiftLinePoly P p).coeff k = 0) := by
  have hsum : shiftLinePoly P p = ∑ m ∈ P.support,
      C (MvPolynomial.C (P.coeff m)) * shiftLinePoly (MvPolynomial.monomial m (1 : K)) p := by
    rw [shiftLinePoly]
    conv_lhs => rw [P.as_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [shiftLinePoly, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    simp
  rw [hsum, finsetSum_coeff]
  refine ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_, fun hlt ↦ Finset.sum_eq_zero
    fun m hm ↦ ?_⟩
  · have hmd : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hm)
    rw [coeff_C_mul]
    have hc := (coeff_shiftLinePoly_monomial_isHomogeneous p m k).1
    rw [hmd] at hc
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) (P.coeff m)).mul hc
  · have hmd : m.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hP (MvPolynomial.mem_support_iff.mp hm)
    rw [coeff_C_mul, (coeff_shiftLinePoly_monomial_isHomogeneous p m k).2 (hmd ▸ hlt), mul_zero]

/-- Polar linear polynomial $\phi_1(w)$ of a homogeneous cubic $P$ at base point $p$
(`main.tex:295, 324`). -/
@[nolint defsWithUnderscore]
noncomputable def cubicPolarLinearPoly {n : ℕ} (P : MvPolynomial (Fin n) K) (p : Fin n → K) :
    MvPolynomial (Fin n) K :=
  (shiftLinePoly P p).coeff 2

/-- Polar quadratic polynomial $\phi_2(w)$ of a homogeneous cubic $P$ at base point $p$
(`main.tex:295, 336`). -/
@[nolint defsWithUnderscore]
noncomputable def cubicPolarQuadPoly {n : ℕ} (P : MvPolynomial (Fin n) K) (p : Fin n → K) :
    MvPolynomial (Fin n) K :=
  (shiftLinePoly P p).coeff 1

theorem isHomogeneous_cubicPolarLinearPoly {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous 3) (p : Fin n → K) :
    (cubicPolarLinearPoly P p).IsHomogeneous 1 :=
  (coeff_shiftLinePoly_isHomogeneous hP p 2).1

theorem isHomogeneous_cubicPolarQuadPoly {n : ℕ} {P : MvPolynomial (Fin n) K}
    (hP : P.IsHomogeneous 3) (p : Fin n → K) :
    (cubicPolarQuadPoly P p).IsHomogeneous 2 :=
  (coeff_shiftLinePoly_isHomogeneous hP p 1).1

/-- Linear map $\phi_1 : K^n \to K$ tangent to the cubic $P = 0$ at base point $p$. -/
@[nolint defsWithUnderscore]
noncomputable def cubicPolarLinear {n : ℕ} (P : MvPolynomial (Fin n) K) (p : Fin n → K) :
    (Fin n → K) →ₗ[K] K :=
  linearMapOfHomog (cubicPolarLinearPoly P p)

lemma cubicPolarLinear_def {n : ℕ} (P : MvPolynomial (Fin n) K) (p : Fin n → K) :
    cubicPolarLinear P p = linearMapOfHomog (cubicPolarLinearPoly P p) := by
  rfl

/-- Quadratic form $\phi_2$ in the Taylor expansion of a homogeneous cubic $P$ at $p$. -/
@[nolint defsWithUnderscore]
noncomputable def cubicPolarQuad {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous 3)
    (p : Fin n → K) : QuadraticForm K (Fin n → K) :=
  quadraticFormOfHomog (cubicPolarQuadPoly P p) (isHomogeneous_cubicPolarQuadPoly hP p)

lemma cubicPolarQuad_def {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous 3)
    (p : Fin n → K) :
    cubicPolarQuad hP p =
      quadraticFormOfHomog (cubicPolarQuadPoly P p) (isHomogeneous_cubicPolarQuadPoly hP p) := by
  rfl

theorem eval_smul_add_cubic {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous 3)
    (p w : Fin n → K) (s : K) :
    MvPolynomial.eval (s • p + w) P =
      s ^ 3 * MvPolynomial.eval p P +
        s ^ 2 * cubicPolarLinear P p w +
        s * cubicPolarQuad hP p w +
        MvPolynomial.eval w P := by
  have hdeg : (shiftLinePoly P p).natDegree ≤ 3 :=
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦
      (coeff_shiftLinePoly_isHomogeneous hP p k).2 hk
  have hev := eval_shiftLinePoly P p w s
  have hmap_deg : ((shiftLinePoly P p).map (MvPolynomial.eval w)).natDegree < 4 :=
    lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hdeg)
  have hexp : (shiftLinePoly P p).map (MvPolynomial.eval w) =
      ∑ k ∈ Finset.range 4, C (MvPolynomial.eval w ((shiftLinePoly P p).coeff k)) * X ^ k := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow (shiftLinePoly P p |>.map _)]
    have hlen : ((shiftLinePoly P p).map (MvPolynomial.eval w)).natDegree + 1 ≤ 4 := hmap_deg
    have hsplit := Finset.sum_range_add (fun k ↦ C (((shiftLinePoly P p).map
      (MvPolynomial.eval w)).coeff k) * X ^ k) (((shiftLinePoly P p).map
      (MvPolynomial.eval w)).natDegree + 1) (4 - (((shiftLinePoly P p).map
      (MvPolynomial.eval w)).natDegree + 1))
    rw [Nat.add_sub_of_le hlen] at hsplit
    have htail : ∑ x ∈ Finset.range (4 - (((shiftLinePoly P p).map
        (MvPolynomial.eval w)).natDegree + 1)),
        C (((shiftLinePoly P p).map (MvPolynomial.eval w)).coeff
          (((shiftLinePoly P p).map (MvPolynomial.eval w)).natDegree + 1 + x)) *
        X ^ (((shiftLinePoly P p).map (MvPolynomial.eval w)).natDegree + 1 + x) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
    rw [htail, add_zero] at hsplit
    rw [← hsplit]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Polynomial.coeff_map]
  rw [hexp, eval_finsetSum] at hev
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    eval_mul, eval_C, eval_pow, eval_X, pow_zero, mul_one, pow_one] at hev
  have hc0 : MvPolynomial.eval w ((shiftLinePoly P p).coeff 0) = MvPolynomial.eval w P := by
    have h0 := eval_shiftLinePoly P p w 0
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h0
    simpa using h0
  have hc3 : MvPolynomial.eval w ((shiftLinePoly P p).coeff 3) = MvPolynomial.eval p P := by
    have h0' := eval_shiftLinePoly P p 0 1
    rw [add_zero, one_smul] at h0'
    have hhom3 := (coeff_shiftLinePoly_isHomogeneous hP p 3).1
    rw [Nat.sub_self] at hhom3
    have hc3_const : ((shiftLinePoly P p).coeff 3) =
        MvPolynomial.C (MvPolynomial.eval 0 ((shiftLinePoly P p).coeff 3)) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
      · simp only [MvPolynomial.coeff_C, Ne.symm hm, ↓reduceIte]
        by_contra hnz
        have hdeg0 := hhom3 hnz
        have hdeg0' : m.degree = 0 := by
          rw [Finsupp.degree_apply]
          rw [Finsupp.weight_apply, Finsupp.sum] at hdeg0
          simpa only [Pi.one_apply, smul_eq_mul, mul_one] using hdeg0
        rw [Finsupp.degree_eq_zero_iff] at hdeg0'
        exact hm hdeg0'
    have hmap0_deg : ((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree < 4 :=
      lt_of_le_of_lt Polynomial.natDegree_map_le (Nat.lt_succ_of_le hdeg)
    have hpoly0 : (shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K)) =
        C (MvPolynomial.eval p P) * X ^ 3 := by
      have hc_lt : ∀ j < 3,
          MvPolynomial.constantCoeff ((shiftLinePoly P p).coeff j) = 0 := by
        intro j hj
        have hhomj := (coeff_shiftLinePoly_isHomogeneous hP p j).1
        by_contra hnz
        have h0 : ((shiftLinePoly P p).coeff j).coeff 0 ≠ 0 := by
          simpa [MvPolynomial.constantCoeff_eq] using hnz
        have hw := hhomj h0
        simp at hw
        omega
      have h3eq : MvPolynomial.constantCoeff ((shiftLinePoly P p).coeff 3) =
          MvPolynomial.eval p P := by
        have hsum4 : ∑ j ∈ Finset.range 4,
            C (MvPolynomial.eval (0 : Fin n → K) ((shiftLinePoly P p).coeff j)) * X ^ j =
            (shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K)) := by
          rw [Polynomial.as_sum_range_C_mul_X_pow ((shiftLinePoly P p).map _)]
          have hlen : ((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1 ≤
              4 := hmap0_deg
          have hsplit := Finset.sum_range_add (fun k ↦ C (((shiftLinePoly P p).map
            (MvPolynomial.eval (0 : Fin n → K))).coeff k) * X ^ k)
            (((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1)
            (4 - (((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1))
          rw [Nat.add_sub_of_le hlen] at hsplit
          have htail : ∑ x ∈ Finset.range (4 - (((shiftLinePoly P p).map
              (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1)),
              C (((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).coeff
                (((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1 + x)) *
              X ^ (((shiftLinePoly P p).map (MvPolynomial.eval (0 : Fin n → K))).natDegree + 1 +
                x) = 0 := by
            refine Finset.sum_eq_zero fun x _ ↦ ?_
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_mul]
          rw [htail, add_zero] at hsplit
          rw [← hsplit]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [Polynomial.coeff_map]
        have hev1' := congrArg (Polynomial.eval (1 : K)) hsum4
        rw [h0', eval_finsetSum] at hev1'
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one, MvPolynomial.eval_zero] at hev1'
        rw [hc_lt 0 (by decide), hc_lt 1 (by decide), hc_lt 2 (by decide)] at hev1'
        simpa using hev1'
      ext k
      simp only [Polynomial.coeff_map, coeff_C_mul_X_pow]
      rcases lt_trichotomy k 3 with hk | rfl | hk
      · simp [hk.ne, MvPolynomial.eval_zero, hc_lt k hk]
      · simpa [MvPolynomial.eval_zero] using h3eq
      · simp [hk.ne', (coeff_shiftLinePoly_isHomogeneous hP p k).2 hk]
    have hcoeff3 := congrArg (fun q : K[X] ↦ q.coeff 3) hpoly0
    simp only [Polynomial.coeff_map, coeff_C_mul_X_pow, ↓reduceIte] at hcoeff3
    rw [hc3_const, MvPolynomial.eval_C]
    exact hcoeff3
  have hc1 : MvPolynomial.eval w ((shiftLinePoly P p).coeff 1) = cubicPolarQuad hP p w := by
    rw [cubicPolarQuad, quadraticFormOfHomog_apply]
    rfl
  have hc2 : MvPolynomial.eval w ((shiftLinePoly P p).coeff 2) = cubicPolarLinear P p w := by
    rw [cubicPolarLinear, linearMapOfHomog_apply (isHomogeneous_cubicPolarLinearPoly hP p)]
    rfl
  rw [← hev, hc0, hc1, hc2, hc3]
  ring

theorem isHomogeneous_eval_smul {σ R : Type*} [CommSemiring R] {d : ℕ}
    {P : MvPolynomial σ R} (hP : P.IsHomogeneous d) (c : R) (x : σ → R) :
    MvPolynomial.eval (c • x) P = c ^ d * MvPolynomial.eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hdeg : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hP (MvPolynomial.mem_support_iff.mp hm)
  simp only [MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod_mul]
  have hc : (m.prod fun _ e ↦ c ^ e) = c ^ d := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hdeg]
  rw [hc]
  ring

theorem tschirnhausCoeff_smul {n : ℕ} {f : K[X]} (hf : f.Monic) (hdeg : f.natDegree = n)
    (c : K) (t : Fin n → K) (k : Fin n) :
    tschirnhausCoeff f (c • t) k = c ^ ((k : ℕ) + 1) * tschirnhausCoeff f t k := by
  rw [← eval_tschirnhausCoeffForm hf (c • t) k, ← eval_tschirnhausCoeffForm hf t k]
  exact isHomogeneous_eval_smul (isHomogeneous_tschirnhausCoeffForm hf hdeg k) c t

theorem cubicPolarLinear_self {n : ℕ} {P : MvPolynomial (Fin n) K} (hP : P.IsHomogeneous 3)
    {p : Fin n → K} (hp : MvPolynomial.eval p P = 0) :
    cubicPolarLinear P p p = 0 ∧ cubicPolarQuad hP p p = 0 := by
  let φ : Polynomial (MvPolynomial (Fin n) K) →+* K[X] :=
    Polynomial.mapRingHom (MvPolynomial.eval p)
  have hpoly : φ (shiftLinePoly P p) = 0 := by
    have hcomp : φ.comp (C.comp MvPolynomial.C) = C := by
      ext a; simp [φ]
    have hvar : (fun i ↦ φ (C (MvPolynomial.C (p i)) * X + C (MvPolynomial.X i))) =
        fun i ↦ (X + 1) * C (p i) := by
      funext i
      simp [φ]
      ring
    change φ (MvPolynomial.eval₂ _ _ P) = 0
    rw [MvPolynomial.hom_eval₂, hcomp, hvar]
    have hhomC : (MvPolynomial.map (C : K →+* K[X]) P).IsHomogeneous 3 := hP.map _
    have hev_eq : MvPolynomial.eval₂ (C : K →+* K[X]) (fun i ↦ (X + 1) * C (p i)) P =
        MvPolynomial.eval ((X + 1 : K[X]) • fun i ↦ C (p i))
          (MvPolynomial.map (C : K →+* K[X]) P) := by
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq']
      congr 1
      funext i
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hev_eq, isHomogeneous_eval_smul hhomC]
    have hevC : MvPolynomial.eval (fun i ↦ C (p i)) (MvPolynomial.map (C : K →+* K[X]) P) =
        C (MvPolynomial.eval p P) := by
      rw [MvPolynomial.eval_map]
      change MvPolynomial.eval₂ (C : K →+* K[X]) (fun i ↦ C (p i)) P =
        C (MvPolynomial.eval₂ (RingHom.id K) p P)
      rw [MvPolynomial.hom_eval₂]
      rfl
    rw [hevC, hp, map_zero, mul_zero]
  have hc2 := congrArg (fun q : K[X] ↦ q.coeff 2) hpoly
  have hc1 := congrArg (fun q : K[X] ↦ q.coeff 1) hpoly
  simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, coeff_zero] at hc2 hc1
  refine ⟨?_, ?_⟩
  · rw [cubicPolarLinear, linearMapOfHomog_apply (isHomogeneous_cubicPolarLinearPoly hP p)]
    exact hc2
  · rw [cubicPolarQuad, quadraticFormOfHomog_apply]
    exact hc1

end CubicPolar

section ResolventDefs

/-- An algebraic extension `M : IntermediateField k Ω` admits a direct `s`-parameter resolvent
for a monic polynomial `f : M[X]` if either `f.natDegree ≤ 1` or there exist an admissible
Tschirnhaus transformation `T : M[X]` (`TschirnhausAdmissible f T`) and parameters `v : Fin s → M`
such that every coefficient of `f.tschirnhausPolynomial T` lies in `k⟮Set.range v⟯`. -/
@[nolint defsWithUnderscore]
def HasDirectParamResolvent (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (s : ℕ) (M : IntermediateField k Ω) (f : M[X]) : Prop :=
  f.natDegree ≤ 1 ∨
    ∃ (T : M[X]) (v : Fin s → M),
      Polynomial.TschirnhausAdmissible f T ∧
        ∀ i : ℕ, ((f.tschirnhausPolynomial T).coeff i : Ω) ∈ IntermediateField.adjoin k
          (Set.range (fun j ↦ (v j : Ω)))

lemma hasDirectParamResolvent_def (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (s : ℕ) (M : IntermediateField k Ω) (f : M[X]) :
    HasDirectParamResolvent k s M f ↔
      f.natDegree ≤ 1 ∨
        ∃ (T : M[X]) (v : Fin s → M),
          Polynomial.TschirnhausAdmissible f T ∧
            ∀ i : ℕ, ((f.tschirnhausPolynomial T).coeff i : Ω) ∈ IntermediateField.adjoin k
              (Set.range (fun j ↦ (v j : Ω))) := by
  rfl

/-- Chebotarev's canonical normalized `s`-parameter resolvent form (`main.tex:254`):
$y^n + C_{n-s} y^s + \cdots + C_{n-1} y + 1 = 0$, i.e., `C_1 = ... = C_{n-s-1} = 0` and
`C_n = 1` (with coefficients depending rationally on `s` parameters). -/
@[nolint defsWithUnderscore]
def HasNormalizedParamResolvent (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (s : ℕ) (M : IntermediateField k Ω) (f : M[X]) : Prop :=
  ∃ (T : M[X]) (v : Fin s → M),
    Polynomial.TschirnhausAdmissible f T ∧
      (∀ i : ℕ, ((f.tschirnhausPolynomial T).coeff i : Ω) ∈ IntermediateField.adjoin k
        (Set.range (fun j ↦ (v j : Ω)))) ∧
      (∀ j : ℕ, s < j → j < f.natDegree → (f.tschirnhausPolynomial T).coeff j = 0) ∧
      (1 ≤ f.natDegree → (f.tschirnhausPolynomial T).coeff 0 = 1)

lemma hasNormalizedParamResolvent_def (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (s : ℕ) (M : IntermediateField k Ω) (f : M[X]) :
    HasNormalizedParamResolvent k s M f ↔
      ∃ (T : M[X]) (v : Fin s → M),
        Polynomial.TschirnhausAdmissible f T ∧
          (∀ i : ℕ, ((f.tschirnhausPolynomial T).coeff i : Ω) ∈ IntermediateField.adjoin k
            (Set.range (fun j ↦ (v j : Ω)))) ∧
          (∀ j : ℕ, s < j → j < f.natDegree → (f.tschirnhausPolynomial T).coeff j = 0) ∧
          (1 ≤ f.natDegree → (f.tschirnhausPolynomial T).coeff 0 = 1) := by
  rfl

theorem HasNormalizedParamResolvent.hasDirectParamResolvent {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {s : ℕ} {M : IntermediateField k Ω} {f : M[X]}
    (h : HasNormalizedParamResolvent k s M f) : HasDirectParamResolvent k s M f := by
  obtain ⟨T, v, hT, hcoeff, _⟩ := h
  exact Or.inr ⟨T, v, hT, hcoeff⟩

/-- Recursive definition of admitting an `s`-parameter resolvent (`main.tex:250`):
`f : M[X]` admits an `s`-parameter resolvent over `M : IntermediateField k Ω` if it can be
transformed into a direct `s`-parameter resolvent after adjoining roots of a finite chain of
secondary resolvents `g` which themselves admit `s`-parameter resolvents. -/
inductive AdmitsParamResolvent (k : Type*) {Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    (s : ℕ) : ∀ M : IntermediateField k Ω, M[X] → Prop
  | base {M : IntermediateField k Ω} {f : M[X]} (hf : f.Monic) (hsep : f.Separable)
      (hdir : HasDirectParamResolvent k s M f) : AdmitsParamResolvent k s M f
  | adjoin_root {M : IntermediateField k Ω} {f g : M[X]} (hg_mon : g.Monic)
      (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree)
      (hg_res : AdmitsParamResolvent k s M g) (β : Ω)
      (hβ : Polynomial.aeval β g = 0)
      (hf_res : AdmitsParamResolvent k s (M ⊔ IntermediateField.adjoin k {β})
        (f.map (IntermediateField.inclusion le_sup_left).toRingHom)) :
      AdmitsParamResolvent k s M f

theorem HasDirectParamResolvent.mono {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {M : IntermediateField k Ω} {f : M[X]}
    (h : HasDirectParamResolvent k s₁ M f) : HasDirectParamResolvent k s₂ M f := by
  rcases h with hdeg | ⟨T, v, hT, hcoeff⟩
  · exact Or.inl hdeg
  · refine Or.inr ⟨T, fun j ↦ if hj : (j : ℕ) < s₁ then v ⟨j, hj⟩ else 0, hT, fun i ↦ ?_⟩
    have hle : IntermediateField.adjoin k (Set.range (fun j : Fin s₁ ↦ (v j : Ω))) ≤
        IntermediateField.adjoin k
          (Set.range (fun j : Fin s₂ ↦
            ((if hj : (j : ℕ) < s₁ then v ⟨j, hj⟩ else 0 : M) : Ω))) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      refine IntermediateField.subset_adjoin _ _ ⟨⟨j, Nat.lt_of_lt_of_le j.2 hs⟩, ?_⟩
      simp [j.2]
    exact hle (hcoeff i)

theorem AdmitsParamResolvent.mono {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) {M : IntermediateField k Ω} {f : M[X]}
    (h : AdmitsParamResolvent k s₁ M f) : AdmitsParamResolvent k s₂ M f := by
  induction h with
  | base hf hsep hdir => exact AdmitsParamResolvent.base hf hsep (hdir.mono hs)
  | adjoin_root hg_mon hg_sep hg_deg _ β hβ _ ih_g ih_f =>
    exact AdmitsParamResolvent.adjoin_root hg_mon hg_sep hg_deg ih_g β hβ ih_f

/-- Recursive definition of admitting a normalized `s`-parameter resolvent
(`main.tex:250, 254`). -/
inductive AdmitsNormalizedParamResolvent (k : Type*) {Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] (s : ℕ) : ∀ M : IntermediateField k Ω, M[X] → Prop
  | base {M : IntermediateField k Ω} {f : M[X]} (hf : f.Monic) (hsep : f.Separable)
      (hnorm : HasNormalizedParamResolvent k s M f) : AdmitsNormalizedParamResolvent k s M f
  | adjoin_root {M : IntermediateField k Ω} {f g : M[X]} (hg_mon : g.Monic)
      (hg_sep : g.Separable) (hg_deg : 1 ≤ g.natDegree)
      (hg_res : AdmitsParamResolvent k s M g) (β : Ω)
      (hβ : Polynomial.aeval β g = 0)
      (hf_res : AdmitsNormalizedParamResolvent k s (M ⊔ IntermediateField.adjoin k {β})
        (f.map (IntermediateField.inclusion le_sup_left).toRingHom)) :
      AdmitsNormalizedParamResolvent k s M f

theorem AdmitsNormalizedParamResolvent.admitsParamResolvent {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {s : ℕ} {M : IntermediateField k Ω} {f : M[X]}
    (h : AdmitsNormalizedParamResolvent k s M f) : AdmitsParamResolvent k s M f := by
  induction h with
  | base hf hsep hnorm =>
    exact AdmitsParamResolvent.base hf hsep hnorm.hasDirectParamResolvent
  | adjoin_root hg_mon hg_sep hg_deg hg_res β hβ _ ih_f =>
    exact AdmitsParamResolvent.adjoin_root hg_mon hg_sep hg_deg hg_res β hβ ih_f

/-- Any monic separable polynomial over `M` whose coefficients already lie in a subfield generated
over `k` by `s` parameters admits an `s`-parameter resolvent (with `T = X`). -/
theorem admitsParamResolvent_of_coeff_mem_adjoin {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s : ℕ} {M : IntermediateField k Ω} {f : M[X]} (hf : f.Monic) (hsep : f.Separable)
    (v : Fin s → M)
    (hcoeff : ∀ i : ℕ, (f.coeff i : Ω) ∈
      IntermediateField.adjoin k (Set.range (fun j ↦ (v j : Ω)))) :
    AdmitsParamResolvent k s M f :=
  AdmitsParamResolvent.base hf hsep <| Or.inr ⟨Polynomial.X, v,
    Polynomial.tschirnhausAdmissible_X f, fun i ↦ by
      rw [Polynomial.tschirnhausPolynomial_X]; exact hcoeff i⟩

/-- Any monic polynomial of degree at most `1` admits a `0`-parameter resolvent. -/
theorem admitsParamResolvent_of_natDegree_le_one {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {M : IntermediateField k Ω} {f : M[X]} (hf : f.Monic) (hsep : f.Separable)
    (hdeg : f.natDegree ≤ 1) : AdmitsParamResolvent k 0 M f :=
  AdmitsParamResolvent.base hf hsep (Or.inl hdeg)

/-- Every pure radical polynomial $X^d - c$ (`1 ≤ d`, `c ≠ 0`, `CharZero k`) admits a
`1`-parameter resolvent. -/
theorem admitsParamResolvent_one_radical {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    [CharZero k] {M : IntermediateField k Ω} {d : ℕ} (hd : 1 ≤ d) {c : M} (hc : c ≠ 0) :
    AdmitsParamResolvent k 1 M (Polynomial.X ^ d - Polynomial.C c) := by
  have hf : (Polynomial.X ^ d - Polynomial.C c : M[X]).Monic :=
    Polynomial.monic_X_pow_sub_C c (Nat.ne_of_gt hd)
  have hdM : (d : M) ≠ 0 := by
    rw [← map_natCast (algebraMap k M)]
    exact (map_ne_zero (algebraMap k M)).mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd))
  have hsep : (Polynomial.X ^ d - Polynomial.C c : M[X]).Separable :=
    Polynomial.separable_X_pow_sub_C c hdM hc
  refine admitsParamResolvent_of_coeff_mem_adjoin hf hsep ![c] fun i ↦ ?_
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
  rcases eq_or_ne i d with rfl | hid <;> rcases eq_or_ne i 0 with h0 | h0
  · omega
  · simp [h0]
  · simp only [h0, ↓reduceIte, (Nat.ne_of_gt hd).symm, zero_sub, IntermediateField.coe_neg]
    exact neg_mem (IntermediateField.subset_adjoin k
      (Set.range fun j : Fin 1 ↦ (![c] j : Ω)) ⟨0, rfl⟩)
  · simp [hid, h0]

theorem HasDirectParamResolvent.map_inclusion {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s : ℕ} {M₁ M₂ : IntermediateField k Ω} (hle : M₁ ≤ M₂) {f : M₁[X]}
    (hsep : f.Separable) (h : HasDirectParamResolvent k s M₁ f) :
    HasDirectParamResolvent k s M₂ (f.map (IntermediateField.inclusion hle).toRingHom) := by
  let ι := (IntermediateField.inclusion hle).toRingHom
  have hι : Function.Injective ι := (IntermediateField.inclusion hle).injective
  rcases h with hdeg | ⟨T, v, hT, hcoeff⟩
  · exact Or.inl (Polynomial.natDegree_map_le.trans hdeg)
  · refine Or.inr ⟨T.map ι, fun j ↦ IntermediateField.inclusion hle (v j), ?_, fun i ↦ ?_⟩
    · have hsep_T : (f.tschirnhausPolynomial T).Separable :=
        (Polynomial.separable_tschirnhausPolynomial_iff hsep.ne_zero T).mpr ⟨hsep, hT⟩
      have hfmap : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hsep.ne_zero
      have hsep' : ((f.map ι).tschirnhausPolynomial (T.map ι)).Separable := by
        rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι]
        exact hsep_T.map
      exact ((Polynomial.separable_tschirnhausPolynomial_iff hfmap (T.map ι)).mp hsep').2
    · rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι, Polynomial.coeff_map]
      exact hcoeff i

theorem HasNormalizedParamResolvent.map_inclusion {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s : ℕ} {M₁ M₂ : IntermediateField k Ω} (hle : M₁ ≤ M₂) {f : M₁[X]}
    (hf : f.Monic) (hsep : f.Separable) (h : HasNormalizedParamResolvent k s M₁ f) :
    HasNormalizedParamResolvent k s M₂ (f.map (IntermediateField.inclusion hle).toRingHom) := by
  let ι := (IntermediateField.inclusion hle).toRingHom
  have hι : Function.Injective ι := (IntermediateField.inclusion hle).injective
  obtain ⟨T, v, hT, hcoeff, hvanish, hconst⟩ := h
  refine ⟨T.map ι, fun j ↦ IntermediateField.inclusion hle (v j), ?_, fun i ↦ ?_, ?_, ?_⟩
  · have hsep_T : (f.tschirnhausPolynomial T).Separable :=
      (Polynomial.separable_tschirnhausPolynomial_iff hsep.ne_zero T).mpr ⟨hsep, hT⟩
    have hfmap : f.map ι ≠ 0 := (Polynomial.map_ne_zero_iff hι).mpr hsep.ne_zero
    have hsep' : ((f.map ι).tschirnhausPolynomial (T.map ι)).Separable := by
      rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι]
      exact hsep_T.map
    exact ((Polynomial.separable_tschirnhausPolynomial_iff hfmap (T.map ι)).mp hsep').2
  · rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι, Polynomial.coeff_map]
    exact hcoeff i
  · intro j hsj hjn
    rw [hf.natDegree_map ι] at hjn
    rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι, Polynomial.coeff_map,
      hvanish j hsj hjn, map_zero]
  · intro hn
    rw [hf.natDegree_map ι] at hn
    rw [← Polynomial.map_tschirnhausPolynomial_of_injective f T ι hι, Polynomial.coeff_map,
      hconst hn, map_one]

theorem AdmitsParamResolvent.map_inclusion {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]
    {s : ℕ} {M₁ : IntermediateField k Ω} {f : M₁[X]} (h : AdmitsParamResolvent k s M₁ f) :
    ∀ {M₂ : IntermediateField k Ω} (hle : M₁ ≤ M₂),
      AdmitsParamResolvent k s M₂ (f.map (IntermediateField.inclusion hle).toRingHom) := by
  induction h with
  | @base M f hf hsep hdir =>
    intro M₂ hle
    exact AdmitsParamResolvent.base (hf.map _) hsep.map (hdir.map_inclusion hle hsep)
  | @adjoin_root M f g hg_mon hg_sep hg_deg hg_res β hβ hf_res ih_g ih_f =>
    intro M₂ hle
    let ι := (IntermediateField.inclusion hle).toRingHom
    have hsup : M ⊔ IntermediateField.adjoin k {β} ≤ M₂ ⊔ IntermediateField.adjoin k {β} :=
      sup_le_sup_right hle _
    have hβ' : Polynomial.aeval β (g.map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have heq : (algebraMap M₂ Ω).comp ι = algebraMap M Ω := by ext x; rfl
      simpa [Polynomial.aeval_def, heq] using hβ
    have hfmap_eq :
        (f.map ι).map (IntermediateField.inclusion le_sup_left).toRingHom =
          (f.map (IntermediateField.inclusion le_sup_left).toRingHom).map
            (IntermediateField.inclusion hsup).toRingHom := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
    refine AdmitsParamResolvent.adjoin_root (hg_mon.map ι) hg_sep.map
      (by rw [hg_mon.natDegree_map ι]; exact hg_deg) (ih_g hle) β hβ' ?_
    rw [hfmap_eq]
    exact ih_f hsup

theorem AdmitsNormalizedParamResolvent.map_inclusion {k Ω : Type*} [Field k] [Field Ω]
    [Algebra k Ω] {s : ℕ} {M₁ : IntermediateField k Ω} {f : M₁[X]}
    (h : AdmitsNormalizedParamResolvent k s M₁ f) :
    ∀ {M₂ : IntermediateField k Ω} (hle : M₁ ≤ M₂),
      AdmitsNormalizedParamResolvent k s M₂
        (f.map (IntermediateField.inclusion hle).toRingHom) := by
  induction h with
  | @base M f hf hsep hnorm =>
    intro M₂ hle
    exact AdmitsNormalizedParamResolvent.base (hf.map _) hsep.map
      (hnorm.map_inclusion hle hf hsep)
  | @adjoin_root M f g hg_mon hg_sep hg_deg hg_res β hβ hf_res ih_f =>
    intro M₂ hle
    let ι := (IntermediateField.inclusion hle).toRingHom
    have hsup : M ⊔ IntermediateField.adjoin k {β} ≤ M₂ ⊔ IntermediateField.adjoin k {β} :=
      sup_le_sup_right hle _
    have hβ' : Polynomial.aeval β (g.map ι) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have heq : (algebraMap M₂ Ω).comp ι = algebraMap M Ω := by ext x; rfl
      simpa [Polynomial.aeval_def, heq] using hβ
    have hfmap_eq :
        (f.map ι).map (IntermediateField.inclusion le_sup_left).toRingHom =
          (f.map (IntermediateField.inclusion le_sup_left).toRingHom).map
            (IntermediateField.inclusion hsup).toRingHom := by
      rw [Polynomial.map_map, Polynomial.map_map]
      congr 1
    refine AdmitsNormalizedParamResolvent.adjoin_root (hg_mon.map ι) hg_sep.map
      (by rw [hg_mon.natDegree_map ι]; exact hg_deg) (hg_res.map_inclusion hle) β hβ' ?_
    rw [hfmap_eq]
    exact ih_f hsup

end ResolventDefs

end Papers.arxiv_2107_01006

end
