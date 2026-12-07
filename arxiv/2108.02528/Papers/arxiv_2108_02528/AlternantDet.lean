/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam W. Marcus, "A Determinantal Identity
   for the Permanent of a Rank 2 Matrix", arXiv:2108.02528, https://arxiv.org/abs/2108.02528.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02528.Alternating

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Logic.Equiv.Sum
import TauCeti.Algebra.MvPolynomial.Equiv

/-!
# Determinant of $Q_{\vec{x}}^k$ via Alternating Polynomials (`arXiv:2108.02528v2`)

This module proves Lemma 5 of Section 3 (``) and verifies the explicit $3 \times 3$
matrix examples ($k = 0, 1, 3$) in Adam W. Marcus, *"A Determinantal Identity for the Permanent of
a Rank 2 Matrix"* (`arXiv:2108.02528v2`), under standard Lean axioms. Following the paper's exact
argument, $\det Q_{\vec{X}}^k$ is factored over $\mathbb{Z}$ as $\Delta(\vec{X}) \cdot t_k(\vec{X})$
via Vandermonde divisibility of alternating polynomials, $t_k$ is shown to be homogeneous of degree
$n - k$ with individual variable degrees at most $1$ and hence a constant multiple of
$e_{n-k}(\vec{X})$, the constant is pinned to $1$ via the diagonal monomial coefficient, and the
universal polynomial identity is transferred to arbitrary commutative rings.

## Main declarations

* `Papers.arxiv_2108_02528.det_QMatrixPoly`:
  universal polynomial identity $\det Q_{\vec{X}}^k = e_{n-k}(\vec{X}) \Delta(\vec{X})$ over any
  commutative ring $R$ for $k \le n$.
* `Papers.arxiv_2108_02528.det_QMatrix`:
  evaluation identity $\det Q_{\vec{x}}^k = e_{n-k}(\vec{x}) \Delta(\vec{x})$ over any commutative
  ring $R$ for $k \le n$.
* `Papers.arxiv_2108_02528.QMatrix_fin_three_zero`,
  `Papers.arxiv_2108_02528.QMatrix_fin_three_one`,
  `Papers.arxiv_2108_02528.QMatrix_fin_three_three`,
  `Papers.arxiv_2108_02528.det_QMatrix_fin_three_zero`,
  `Papers.arxiv_2108_02528.det_QMatrix_fin_three_one`,
  `Papers.arxiv_2108_02528.det_QMatrix_fin_three_three`:
  explicit $3 \times 3$ matrices and determinants for $\vec{x} = (a, b, c)$ at $k = 0, 1, 3$.

## Source correspondence

* `main.tex` (`arXiv:2108.02528v2`):
  - Section 3 (`main.tex:358–380`): explicit $3 \times 3$ examples $Q_{\vec{x}}^0$, $Q_{\vec{x}}^1$,
    and $Q_{\vec{x}}^3$.
  - Section 3, Lemma 5 (``, `main.tex:382–421`): $\det Q_{\vec{x}}^k =
    e_{n-k}(\vec{x}) \Delta(\vec{x})$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_02528

open Equiv Equiv.Perm Finset MvPolynomial
open scoped Matrix

/-! ### 1. Determinant of $Q_{\vec{x}}^k$ (`lem:Q`) -/

section DetQMatrix

/-- Exponent profile $\alpha_{n, k}(i) = i + 1$ for $k \le i$ and $i$ for $i < k$. -/
private def qExponent (n k : ℕ) (i : Fin n) : ℕ :=
  if k ≤ (i : ℕ) then (i : ℕ) + 1 else (i : ℕ)

private theorem strictMono_qExponent (n k : ℕ) : StrictMono (qExponent n k) := by
  intro i j hij
  rw [Fin.lt_def] at hij
  dsimp [qExponent]
  split_ifs <;> omega

private theorem sum_qExponent {n k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, qExponent n k i) = (∑ i : Fin n, (i : ℕ)) + (n - k) := by
  have hpoint : ∀ i : Fin n, qExponent n k i = (i : ℕ) + if k ≤ (i : ℕ) then 1 else 0 := by
    intro i
    dsimp [qExponent]
    split_ifs <;> omega
  simp_rw [hpoint, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_eq_of_bijective (fun r hr ↦ ⟨k + r, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨(i : ℕ) - k, by omega, ?_⟩
    ext
    dsimp
    omega
  · intro r hr
    simp
  · intro r₁ r₂ _ _ h
    have hv := congrArg Fin.val h
    dsimp at hv
    omega

/-- Over an integral domain, if $p \neq 0$ is homogeneous of degree $a$ and $p \cdot q$ is
homogeneous of degree $a + b$, then $q$ is homogeneous of degree $b$. -/
private theorem isHomogeneous_right_of_mul {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} {a b : ℕ} (hp_ne : p ≠ 0) (hp : p.IsHomogeneous a)
    (hpq : (p * q).IsHomogeneous (a + b)) : q.IsHomogeneous b := by
  have hcomp_zero : ∀ m : ℕ, m ≠ b → MvPolynomial.homogeneousComponent m q = 0 := by
    intro m hm
    by_cases hle : m ≤ q.totalDegree
    · have hmem_mem : m ∈ Finset.range (q.totalDegree + 1) := Finset.mem_range.mpr (by omega)
      have hdecomp : p * q =
          ∑ d ∈ Finset.range (q.totalDegree + 1), p * MvPolynomial.homogeneousComponent d q := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
        rw [Finset.mul_sum]
      have hlhs : MvPolynomial.homogeneousComponent (a + m) (p * q) = 0 := by
        rw [MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.mem_homogeneousSubmodule (a + b) (p * q)).mpr hpq)]
        simp [hm]
      have hrhs : MvPolynomial.homogeneousComponent (a + m) (p * q) =
          p * MvPolynomial.homogeneousComponent m q := by
        rw [hdecomp, map_sum]
        rw [Finset.sum_eq_single m]
        · have hhom : (p * MvPolynomial.homogeneousComponent m q).IsHomogeneous (a + m) :=
            hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous m q)
          exact MvPolynomial.homogeneousComponent_eq_self hhom
        · intro d _ hdm
          have hhom : (p * MvPolynomial.homogeneousComponent d q).IsHomogeneous (a + d) :=
            hp.mul (MvPolynomial.homogeneousComponent_isHomogeneous d q)
          rw [MvPolynomial.homogeneousComponent_of_mem
            ((MvPolynomial.mem_homogeneousSubmodule (a + d) _).mpr hhom)]
          simp [hdm.symm]
        · intro hnot
          exact False.elim (hnot hmem_mem)
      rw [hlhs] at hrhs
      exact (mul_eq_zero.mp hrhs.symm).resolve_left hp_ne
    · exact MvPolynomial.homogeneousComponent_eq_zero m q (by omega)
  have hq_eq : q = MvPolynomial.homogeneousComponent b q := by
    conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (φ := q)]
    by_cases hb : b ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single b]
      · intro d _ hdb
        exact hcomp_zero d hdb
      · intro hnot
        exact False.elim (hnot hb)
    · rw [Finset.sum_eq_zero]
      · symm
        exact MvPolynomial.homogeneousComponent_eq_zero b q
          (by simp only [Finset.mem_range, not_lt] at hb; omega)
      · intro d hd
        exact hcomp_zero d (fun h ↦ hb (h ▸ hd))
  rw [hq_eq]
  exact MvPolynomial.homogeneousComponent_isHomogeneous b q

/-- Individual variable degree bound $\deg_{x_j}(\det Q_{\vec{X}}^k) \le n$. -/
private theorem degreeOf_det_QMatrixPoly_le (n : ℕ) (R : Type*) [CommRing R] (k : ℕ) (j : Fin n) :
    ((QMatrixPoly n R k).det).degreeOf j ≤ n := by
  rw [det_QMatrixPoly_eq_alternant, MvPolynomial.degreeOf_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff] at hm
  rw [show (fun i : Fin n ↦ if k ≤ (i : ℕ) then (i : ℕ) + 1 else (i : ℕ)) = qExponent n k
    from rfl, TauCeti.coeff_alternant] at hm
  have hnonempty :
      (Finset.univ.filter fun τ : Equiv.Perm (Fin n) ↦ ⇑m ∘ ⇑τ = qExponent n k).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hm
  obtain ⟨τ, hτ⟩ := hnonempty
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  have hval := congrFun hτ (τ.symm j)
  simp only [Function.comp_apply, Equiv.apply_symm_apply, qExponent] at hval
  have hlt : (τ.symm j : ℕ) < n := (τ.symm j).isLt
  split_ifs at hval <;> omega

/-- Squarefree exponent vector associated to a subset $S \subseteq \mathrm{Fin}\, n$. -/
private noncomputable def sqfreeMonomial {n : ℕ} (S : Finset (Fin n)) : Fin n →₀ ℕ :=
  ∑ i ∈ S, Finsupp.single i 1

private theorem sqfreeMonomial_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    sqfreeMonomial S j = if j ∈ S then 1 else 0 := by
  classical
  dsimp only [sqfreeMonomial]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.add_apply, ih, Finsupp.single_apply]
    by_cases hja : j = a
    · subst hja
      simp [hat]
    · simp [hja, Ne.symm hja]

private theorem sqfreeMonomial_mapDomain {n : ℕ} (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)) :
    (sqfreeMonomial S).mapDomain π = sqfreeMonomial (S.map π.toEmbedding) := by
  classical
  dsimp only [sqfreeMonomial]
  induction S using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.sum_insert hat, Finsupp.mapDomain_add, Finsupp.mapDomain_single, ih,
      Finset.map_insert, Finset.sum_insert (by simpa using hat), Equiv.toEmbedding_apply]

private theorem sqfreeMonomial_injective {n : ℕ} :
    Function.Injective (sqfreeMonomial (n := n)) := by
  intro S₁ S₂ h
  ext j
  have hj := congrFun (congrArg DFunLike.coe h) j
  simp only [sqfreeMonomial_apply] at hj
  by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp_all

/-- Any two subsets of `Fin n` of equal cardinality are related by a permutation of `Fin n`. -/
private theorem exists_perm_map_eq_of_card_eq {n : ℕ} {S₁ S₂ : Finset (Fin n)}
    (hcard : S₁.card = S₂.card) :
    ∃ π : Equiv.Perm (Fin n), S₁.map π.toEmbedding = S₂ := by
  classical
  have hc1 : Fintype.card {a : Fin n // a ∈ S₁} = Fintype.card {a : Fin n // a ∈ S₂} := by
    simpa [Fintype.card_coe] using hcard
  have hc2 : Fintype.card {a : Fin n // a ∉ S₁} = Fintype.card {a : Fin n // a ∉ S₂} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hc1]
  let e₁ : {a : Fin n // a ∈ S₁} ≃ {a : Fin n // a ∈ S₂} := Fintype.equivOfCardEq hc1
  let e₂ : {a : Fin n // a ∉ S₁} ≃ {a : Fin n // a ∉ S₂} := Fintype.equivOfCardEq hc2
  let π : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ S₁)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ S₂)))
  refine ⟨π, ?_⟩
  ext b
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨a, ha, rfl⟩
    dsimp [π]
    rw [Equiv.sumCompl_symm_apply_of_pos ha, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    exact (e₁ ⟨a, ha⟩).2
  · intro hb
    let a := e₁.symm ⟨b, hb⟩
    refine ⟨a.1, a.2, ?_⟩
    dsimp [π]
    rw [Equiv.sumCompl_symm_apply_of_pos a.2, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumCompl_apply_inl]
    simp [a]

/-- Classification of symmetric homogeneous multilinear polynomials: any symmetric polynomial
$t \in R[X_0, \dots, X_{n-1}]$ that is homogeneous of degree $d \le n$ and has degree at most $1$
in each variable is a constant multiple of $e_d$. -/
private theorem eq_C_mul_esymm_of_isSymmetric_isHomogeneous_degreeOf_le_one {n d : ℕ}
    {R : Type*} [CommSemiring R] {t : MvPolynomial (Fin n) R} (hd : d ≤ n)
    (ht_symm : t.IsSymmetric) (ht_hom : t.IsHomogeneous d)
    (ht_deg : ∀ j : Fin n, t.degreeOf j ≤ 1) :
    ∃ w : R, t = MvPolynomial.C w * MvPolynomial.esymm (Fin n) R d := by
  have hsupp_form : ∀ m ∈ t.support,
      ∃ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)), m = sqfreeMonomial S := by
    intro m hm
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ m j = 1
    have hm_eq : m = sqfreeMonomial S := by
      ext j
      have hj_le : m j ≤ 1 := (MvPolynomial.le_degreeOf_of_mem_support j hm).trans (ht_deg j)
      rw [sqfreeMonomial_apply]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj_le with h | h <;> simp [S, h]
    refine ⟨S, ?_, hm_eq⟩
    rw [Finset.mem_powersetCard_univ]
    have hdeg := ht_hom.degree_eq_sum_deg_support hm
    have hsupp_eq : m.support = S := by
      ext j
      rw [Finsupp.mem_support_iff, hm_eq, sqfreeMonomial_apply]
      by_cases hj : j ∈ S <;> simp [hj]
    rw [hdeg, hsupp_eq]
    have hsum : ∑ i ∈ S, m i = S.card := by
      calc
        ∑ i ∈ S, m i = ∑ _i ∈ S, 1 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [hm_eq, sqfreeMonomial_apply]
          simp [hi]
        _ = S.card := by simp
    exact hsum.symm
  have hcoeff_eq : ∀ S₁ S₂ : Finset (Fin n),
      S₁ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) →
      S₂ ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)) →
      t.coeff (sqfreeMonomial S₁) = t.coeff (sqfreeMonomial S₂) := by
    intro S₁ S₂ hS₁ hS₂
    have hcard : S₁.card = S₂.card := by
      rw [Finset.mem_powersetCard_univ.mp hS₁, Finset.mem_powersetCard_univ.mp hS₂]
    obtain ⟨π, hπ⟩ := exists_perm_map_eq_of_card_eq hcard
    have hmap : (sqfreeMonomial S₁).mapDomain π = sqfreeMonomial S₂ := by
      rw [sqfreeMonomial_mapDomain, hπ]
    calc
      t.coeff (sqfreeMonomial S₁)
          = (MvPolynomial.rename π t).coeff ((sqfreeMonomial S₁).mapDomain π) :=
            (MvPolynomial.coeff_rename_mapDomain π π.injective t (sqfreeMonomial S₁)).symm
      _ = t.coeff (sqfreeMonomial S₂) := by rw [ht_symm π, hmap]
  have hne : (Finset.powersetCard d (Finset.univ : Finset (Fin n))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hd)
  obtain ⟨S₀, hS₀⟩ := hne
  let w : R := t.coeff (sqfreeMonomial S₀)
  refine ⟨w, ?_⟩
  ext m
  rw [MvPolynomial.esymm_eq_sum_monomial, Finset.mul_sum, MvPolynomial.coeff_sum]
  change t.coeff m =
    ∑ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
      (MvPolynomial.C w * MvPolynomial.monomial (sqfreeMonomial S) 1).coeff m
  simp_rw [MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
  by_cases hm_im : ∃ S ∈ Finset.powersetCard d (Finset.univ : Finset (Fin n)),
      sqfreeMonomial S = m
  · obtain ⟨S, hS, rfl⟩ := hm_im
    rw [Finset.sum_eq_single S]
    · simp [w, hcoeff_eq S S₀ hS hS₀]
    · intro T _ hTS
      have hne_m : sqfreeMonomial T ≠ sqfreeMonomial S :=
        fun h ↦ hTS (sqfreeMonomial_injective h)
      simp [hne_m]
    · intro hnot
      exact False.elim (hnot hS)
  · have ht_zero : t.coeff m = 0 := by
      by_contra hne0
      obtain ⟨S, hS, hmS⟩ := hsupp_form m (MvPolynomial.mem_support_iff.mpr hne0)
      exact hm_im ⟨S, hS, hmS.symm⟩
    rw [ht_zero, Finset.sum_eq_zero]
    intro S hS
    have hne_m : sqfreeMonomial S ≠ m := fun h ↦ hm_im ⟨S, hS, h⟩
    simp [hne_m]

/-- Any strictly monotone permutation of `Fin n` is the identity permutation. -/
private theorem strictMono_perm_eq_one {n : ℕ} {τ : Equiv.Perm (Fin n)} (hτ : StrictMono τ) :
    τ = 1 := by
  have hid_le : ∀ {f : Fin n → Fin n}, StrictMono f → ∀ i : Fin n, i ≤ f i := by
    intro f hf ⟨i, hi⟩
    induction i with
    | zero =>
      rw [Fin.le_def]
      exact Nat.zero_le _
    | succ a ih =>
      have ha : a < n := Nat.lt_of_succ_lt hi
      have h1 : (⟨a, ha⟩ : Fin n) ≤ f ⟨a, ha⟩ := ih ha
      have h2 : f ⟨a, ha⟩ < f ⟨a + 1, hi⟩ := hf (by rw [Fin.lt_def]; exact Nat.lt_succ_self a)
      simp only [Fin.le_def] at h1 ⊢
      simp only [Fin.lt_def] at h2
      omega
  have hsymm : StrictMono τ.symm := by
    intro a b hab
    by_contra hnot
    have hba : τ.symm b ≤ τ.symm a := le_of_not_gt hnot
    have hle : b ≤ a := by
      simpa using hτ.monotone hba
    exact not_lt_of_ge hle hab
  refine Equiv.Perm.ext fun i ↦ ?_
  have h1 : i ≤ τ i := hid_le hτ i
  have h2 : τ i ≤ i := by simpa using hid_le hsymm (τ i)
  exact le_antisymm h2 h1

/-- Diagonal monomial coefficient of $e_{n-k} \cdot \Delta$ over $\mathbb{Z}$ equals $1$. -/
private theorem coeff_diag_esymm_mul_vandermondePoly {n k : ℕ} (hk : k ≤ n) :
    (MvPolynomial.esymm (Fin n) ℤ (n - k) * vandermondePoly n ℤ).coeff
      (Finsupp.equivFunOnFinite.symm (qExponent n k)) = 1 := by
  classical
  let m_diag : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (qExponent n k)
  let β : Finset (Fin n) → Fin n → ℕ :=
    fun T j ↦ (j : ℕ) + if j ∈ T then 1 else 0
  let T₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ k ≤ (j : ℕ)
  have hT₀_mem : T₀ ∈ Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)) := by
    rw [Finset.mem_powersetCard_univ]
    refine Finset.card_eq_of_bijective (fun r hr ↦ ⟨k + r, by omega⟩) ?_ ?_ ?_
    · intro i hi
      simp only [T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine ⟨(i : ℕ) - k, by omega, ?_⟩
      ext
      dsimp
      omega
    · intro r hr
      simp [T₀]
    · intro r₁ r₂ _ _ h
      have hv := congrArg Fin.val h
      dsimp at hv
      omega
  have hβ_T₀ : β T₀ = qExponent n k := by
    funext j
    simp only [β, T₀, Finset.mem_filter, Finset.mem_univ, true_and, qExponent]
    split_ifs <;> omega
  rw [vandermondePoly_eq_alternant, TauCeti.esymm_mul_alternant, MvPolynomial.coeff_sum]
  change ∑ T ∈ Finset.powersetCard (n - k) (Finset.univ : Finset (Fin n)),
      (TauCeti.alternant (Fin n) ℤ (β T)).coeff m_diag = 1
  rw [Finset.sum_eq_single T₀]
  · rw [hβ_T₀]
    simpa [m_diag] using
      TauCeti.coeff_alternant_of_injective (strictMono_qExponent n k).injective
        (1 : Equiv.Perm (Fin n))
  · intro T _ hT_ne
    rw [TauCeti.coeff_alternant]
    refine Finset.sum_eq_zero fun τ hτ ↦ False.elim ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    have hcomp : qExponent n k ∘ τ = β T := hτ
    have hβ_mono : Monotone (β T) := by
      intro i j hij
      rcases eq_or_lt_of_le hij with rfl | hlt
      · exact le_rfl
      · rw [Fin.lt_def] at hlt
        dsimp [β]
        split_ifs <;> omega
    have hτ_strict : StrictMono τ := by
      intro i j hij
      by_contra hnot
      have hji : τ j ≤ τ i := le_of_not_gt hnot
      have hj_ne : τ j ≠ τ i := fun h ↦ hij.ne' (τ.injective h)
      have hlt : τ j < τ i := lt_of_le_of_ne hji hj_ne
      have h1 : qExponent n k (τ j) < qExponent n k (τ i) := strictMono_qExponent n k hlt
      have h2 : qExponent n k (τ i) ≤ qExponent n k (τ j) := by
        have hi_eq := congrFun hcomp i
        have hj_eq := congrFun hcomp j
        simp only [Function.comp_apply] at hi_eq hj_eq
        rw [hi_eq, hj_eq]
        exact hβ_mono hij.le
      exact not_lt_of_ge h2 h1
    have hτ1 : τ = 1 := strictMono_perm_eq_one hτ_strict
    rw [hτ1, Equiv.Perm.coe_one, Function.comp_id] at hcomp
    apply hT_ne
    ext j
    have hj := congrFun hcomp j
    simp only [qExponent, β, T₀, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_cases hkj : k ≤ (j : ℕ) <;> by_cases hjT : j ∈ T <;> simp_all
  · intro hnot
    exact False.elim (hnot hT₀_mem)

/-- Universal determinant identity $\det Q_{\vec{X}}^k = e_{n-k}(\vec{X}) \Delta(\vec{X})$ over
$\mathbb{Z}$, proved via Vandermonde divisibility, degree bounds, symmetry, and the diagonal
monomial coefficient. -/
private theorem det_QMatrixPoly_int {n k : ℕ} (hk : k ≤ n) :
    (QMatrixPoly n ℤ k).det = MvPolynomial.esymm (Fin n) ℤ (n - k) * vandermondePoly n ℤ := by
  have halt : IsAlternatingPoly (QMatrixPoly n ℤ k).det := by
    rw [det_QMatrixPoly_eq_alternant]
    exact isAlternatingPoly_alternant _
  obtain ⟨t, ht_symm, ht_eq⟩ := exists_isSymmetric_mul_vandermondePoly halt
  have hdet_ne : (QMatrixPoly n ℤ k).det ≠ 0 := by
    rw [det_QMatrixPoly_eq_alternant]
    exact TauCeti.alternant_ne_zero_of_injective (strictMono_qExponent n k).injective
  have hvan_ne : vandermondePoly n ℤ ≠ 0 := vandermondePoly_ne_zero n ℤ
  have ht_ne : t ≠ 0 := right_ne_zero_of_mul (ht_eq ▸ hdet_ne)
  have hdet_hom : ((QMatrixPoly n ℤ k).det).IsHomogeneous
      ((∑ i : Fin n, (i : ℕ)) + (n - k)) := by
    rw [det_QMatrixPoly_eq_alternant, ← sum_qExponent hk]
    exact TauCeti.isHomogeneous_alternant (qExponent n k)
  have ht_hom : t.IsHomogeneous (n - k) :=
    isHomogeneous_right_of_mul hvan_ne (isHomogeneous_vandermondePoly n ℤ) (ht_eq ▸ hdet_hom)
  have ht_deg : ∀ j : Fin n, t.degreeOf j ≤ 1 := by
    intro j
    have hmul_deg : ((QMatrixPoly n ℤ k).det).degreeOf j =
        (vandermondePoly n ℤ).degreeOf j + t.degreeOf j := by
      rw [ht_eq, MvPolynomial.degreeOf_mul_eq hvan_ne ht_ne]
    have hle := degreeOf_det_QMatrixPoly_le n ℤ k j
    rw [hmul_deg, degreeOf_vandermondePoly n ℤ j] at hle
    omega
  obtain ⟨w, rfl⟩ :=
    eq_C_mul_esymm_of_isSymmetric_isHomogeneous_degreeOf_le_one (Nat.sub_le n k)
      ht_symm ht_hom ht_deg
  have hrew : (QMatrixPoly n ℤ k).det =
      MvPolynomial.C w * (MvPolynomial.esymm (Fin n) ℤ (n - k) * vandermondePoly n ℤ) := by
    rw [ht_eq]
    ring
  let m_diag : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (qExponent n k)
  have hlhs : ((QMatrixPoly n ℤ k).det).coeff m_diag = 1 := by
    rw [det_QMatrixPoly_eq_alternant,
      show (fun i : Fin n ↦ if k ≤ (i : ℕ) then (i : ℕ) + 1 else (i : ℕ)) = qExponent n k
        from rfl]
    simpa [m_diag] using
      TauCeti.coeff_alternant_of_injective (strictMono_qExponent n k).injective
        (1 : Equiv.Perm (Fin n))
  have hrhs := congrArg (fun p : MvPolynomial (Fin n) ℤ ↦ p.coeff m_diag) hrew
  rw [hlhs, MvPolynomial.coeff_C_mul, coeff_diag_esymm_mul_vandermondePoly hk, mul_one] at hrhs
  subst hrhs
  simpa using hrew

/-- Universal polynomial identity $\det Q_{\vec{X}}^k = e_{n-k}(\vec{X}) \Delta(\vec{X})$ over any
commutative ring $R$ for $k \le n$. -/
theorem det_QMatrixPoly {n : ℕ} (R : Type*) [CommRing R] {k : ℕ} (hk : k ≤ n) :
    (QMatrixPoly n R k).det = MvPolynomial.esymm (Fin n) R (n - k) * vandermondePoly n R := by
  let φ : MvPolynomial (Fin n) ℤ →+* MvPolynomial (Fin n) R :=
    MvPolynomial.map (Int.castRingHom R)
  have hmat : (QMatrixPoly n ℤ k).map φ = QMatrixPoly n R k := by
    ext i j
    simp only [Matrix.map_apply, QMatrixPoly_apply, φ]
    split_ifs <;> simp
  have hdet : φ (QMatrixPoly n ℤ k).det = (QMatrixPoly n R k).det := by
    rw [← hmat, show (QMatrixPoly n ℤ k).map φ = φ.mapMatrix (QMatrixPoly n ℤ k) from rfl,
      RingHom.map_det]
  have hvan : φ (vandermondePoly n ℤ) = vandermondePoly n R := by
    simp [φ, vandermondePoly_def, map_prod]
  have hesymm : φ (MvPolynomial.esymm (Fin n) ℤ (n - k)) = MvPolynomial.esymm (Fin n) R (n - k) :=
    MvPolynomial.map_esymm (Fin n) ℤ (n - k) (Int.castRingHom R)
  rw [← hdet, det_QMatrixPoly_int hk, map_mul, hesymm, hvan]

/-- Determinant formula $\det Q_{\vec{x}}^k = e_{n-k}(\vec{x}) \Delta(\vec{x})$ over any
commutative ring $R$ for $k \le n$. -/
theorem det_QMatrix {n : ℕ} {R : Type*} [CommRing R] (x : Fin n → R) {k : ℕ} (hk : k ≤ n) :
    (QMatrix x k).det =
      MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R (n - k)) * vandermondeProd x := by
  rw [det_QMatrix_eq_eval_det_QMatrixPoly, det_QMatrixPoly R hk, map_mul, eval_vandermondePoly]

/-! ### 2. Explicit $3 \times 3$ Examples (`k = 0, 1, 3`) -/

/-- Explicit $3 \times 3$ matrix $Q_{(a, b, c)}^0$ with rows $(a, b, c)$, $(a^2, b^2, c^2)$, and
$(a^3, b^3, c^3)$. -/
theorem QMatrix_fin_three_zero {R : Type*} [Monoid R] (a b c : R) :
    QMatrix ![a, b, c] 0 =
      Matrix.of ![![a, b, c], ![a ^ 2, b ^ 2, c ^ 2], ![a ^ 3, b ^ 3, c ^ 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QMatrix_apply]

/-- Explicit $3 \times 3$ matrix $Q_{(a, b, c)}^1$ with rows $(1, 1, 1)$, $(a^2, b^2, c^2)$, and
$(a^3, b^3, c^3)$. -/
theorem QMatrix_fin_three_one {R : Type*} [Monoid R] (a b c : R) :
    QMatrix ![a, b, c] 1 =
      Matrix.of ![![1, 1, 1], ![a ^ 2, b ^ 2, c ^ 2], ![a ^ 3, b ^ 3, c ^ 3]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QMatrix_apply]

/-- Explicit $3 \times 3$ matrix $Q_{(a, b, c)}^3$ with rows $(1, 1, 1)$, $(a, b, c)$, and
$(a^2, b^2, c^2)$. -/
theorem QMatrix_fin_three_three {R : Type*} [Monoid R] (a b c : R) :
    QMatrix ![a, b, c] 3 =
      Matrix.of ![![1, 1, 1], ![a, b, c], ![a ^ 2, b ^ 2, c ^ 2]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [QMatrix_apply]

/-- Explicit determinant of $Q_{(a, b, c)}^0$: $a b c (b - a)(c - a)(c - b)$. -/
theorem det_QMatrix_fin_three_zero {R : Type*} [CommRing R] (a b c : R) :
    (QMatrix ![a, b, c] 0).det = a * b * c * ((b - a) * (c - a) * (c - b)) := by
  rw [QMatrix_fin_three_zero]
  simp [Matrix.det_fin_three]
  ring

/-- Explicit determinant of $Q_{(a, b, c)}^1$: $(a b + a c + b c)(b - a)(c - a)(c - b)$. -/
theorem det_QMatrix_fin_three_one {R : Type*} [CommRing R] (a b c : R) :
    (QMatrix ![a, b, c] 1).det = (a * b + a * c + b * c) * ((b - a) * (c - a) * (c - b)) := by
  rw [QMatrix_fin_three_one]
  simp [Matrix.det_fin_three]
  ring

/-- Explicit determinant of $Q_{(a, b, c)}^3$: $(b - a)(c - a)(c - b)$. -/
theorem det_QMatrix_fin_three_three {R : Type*} [CommRing R] (a b c : R) :
    (QMatrix ![a, b, c] 3).det = (b - a) * (c - a) * (c - b) := by
  rw [QMatrix_fin_three_three]
  simp [Matrix.det_fin_three]
  ring

end DetQMatrix

end Papers.arxiv_2108_02528
