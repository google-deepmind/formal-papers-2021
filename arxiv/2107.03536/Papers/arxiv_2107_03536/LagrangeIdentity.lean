module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Changgui Zhang, "On the positive powers of
   $q$-analogs of Euler series", arXiv:2107.03536 (v1), https://arxiv.org/abs/2107.03536.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.FieldTheory.RatFunc.Basic

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Symmetric Partial-Fraction Polynomial Identity

Formalization of Lemma 2.2 and its two proofs in Section 3
of Changgui Zhang, *On the positive powers of $q$-analogs of Euler series* (`arXiv:2107.03536v1`):

1. **Induction proof (`sym_partial_fraction_poly_by_induction`)**: inductive evaluation of
   $\mathcal{P}(T) = \sum_{j=0}^{n+1} \tilde a_j^{-1} (T - \alpha_j)^{n+1}$ at the $n + 2$
   distinct nodes $\alpha_0, \dots, \alpha_{n+1}$.
2. **Lagrange interpolation proof (`sym_partial_fraction_poly`)**: comparison of the leading
   $X^n$-coefficients in the Lagrange interpolation formula for $F(X) = (T - X)^n \in K(T)[X]$
   at the distinct nodes $\alpha_0, \dots, \alpha_n$.
3. **Algebraic evaluation (`sym_partial_fraction_eval`)**: specialization at any element $f$ of a
   commutative $K$-algebra.

## Main declarations

* `Papers.arxiv_2107_03536.nodeProd`: denominator product
  $a_j = \prod_{\ell \ne j} (\alpha_j - \alpha_\ell)$ attached to an $(n+1)$-tuple of nodes.
* `Papers.arxiv_2107_03536.sym_partial_fraction_poly_by_induction`: inductive proof of Lemma 2.2.
* `Papers.arxiv_2107_03536.sym_partial_fraction_poly`: Lagrange-interpolation proof of Lemma 2.2.
* `Papers.arxiv_2107_03536.sym_partial_fraction_eval`: evaluated identity in any $K$-algebra.

## Source correspondence

* `main.tex` (`arXiv:2107.03536v1`):
  - Lemma 2.2, Eq. (2.10): `sym_partial_fraction_poly`,
    `sym_partial_fraction_eval`.
  - Section 3, Eq. (3.7):
    `sym_partial_fraction_poly_by_induction`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2107_03536

open Finset Polynomial

section NodeProd

variable {R : Type*} [CommRing R]

/-- Denominator product $a_j = \prod_{\ell \ne j} (\alpha_j - \alpha_\ell)$ for a tuple
$\alpha : \mathrm{Fin}\,(n + 1) \to R$. -/
def nodeProd {n : ℕ} (α : Fin (n + 1) → R) (j : Fin (n + 1)) : R :=
  ∏ l ∈ univ.erase j, (α j - α l)

theorem nodeProd_def {n : ℕ} (α : Fin (n + 1) → R) (j : Fin (n + 1)) :
    nodeProd α j = ∏ l ∈ univ.erase j, (α j - α l) := by
  rfl

@[simp]
theorem nodeProd_zero (α : Fin 1 → R) (j : Fin 1) : nodeProd α j = 1 := by
  have h : (univ : Finset (Fin 1)).erase j = ∅ := by
    ext x
    simp [Subsingleton.elim x j]
  rw [nodeProd_def, h, prod_empty]

theorem nodeProd_ne_zero [IsDomain R] {n : ℕ} {α : Fin (n + 1) → R} (hα : Function.Injective α)
    (j : Fin (n + 1)) : nodeProd α j ≠ 0 := by
  rw [nodeProd_def, prod_ne_zero_iff]
  intro l hl
  exact sub_ne_zero.mpr (fun h ↦ (mem_erase.mp hl).1 (hα h).symm)

private lemma map_succAboveEmb_univ {n : ℕ} (k : Fin (n + 2)) :
    (univ : Finset (Fin (n + 1))).map (Fin.succAboveEmb k) = univ.erase k := by
  ext x
  simp only [mem_map, mem_univ, Fin.succAboveEmb_apply, true_and, mem_erase, and_true]
  exact Fin.exists_succAbove_eq_iff

private lemma nodeProd_succ_eq_mul_sub {n : ℕ} (α : Fin (n + 2) → R) (k : Fin (n + 2))
    (i : Fin (n + 1)) :
    nodeProd α (k.succAbove i) =
      (α (k.succAbove i) - α k) * nodeProd (fun m : Fin (n + 1) ↦ α (k.succAbove m)) i := by
  have hne : k.succAbove i ≠ k := k.succAbove_ne i
  rw [nodeProd_def, nodeProd_def]
  have hk_mem : k ∈ (univ : Finset (Fin (n + 2))).erase (k.succAbove i) :=
    mem_erase.mpr ⟨hne.symm, mem_univ k⟩
  rw [← mul_prod_erase _ _ hk_mem]
  congr 1
  have herase :
      ((univ : Finset (Fin (n + 2))).erase (k.succAbove i)).erase k =
        ((univ : Finset (Fin (n + 1))).erase i).map (Fin.succAboveEmb k) := by
    rw [Finset.erase_right_comm, ← map_succAboveEmb_univ k]
    ext x
    simp only [mem_erase, mem_map, mem_univ, Fin.succAboveEmb_apply, true_and]
    constructor
    · rintro ⟨hxne, m, rfl⟩
      exact ⟨m, ⟨fun hmi ↦ hxne (congrArg k.succAbove hmi), trivial⟩, rfl⟩
    · rintro ⟨m, ⟨hmi, _⟩, rfl⟩
      exact ⟨fun h ↦ hmi (Fin.succAbove_right_injective h), m, rfl⟩
  rw [herase, Finset.prod_map]
  rfl

end NodeProd

section InductionProof

variable {K : Type*} [Field K]

/-- Symmetric partial-fraction polynomial identity (inductive proof): for any field $K$, $n \ge 0$,
and pairwise distinct $(\alpha_0, \dots, \alpha_n) \in K^{n+1}$,
$$\sum_{j=0}^n \frac{1}{a_j}(T - \alpha_j)^n = (-1)^n \quad \text{in } K[T].$$ -/
theorem sym_partial_fraction_poly_by_induction :
    ∀ (n : ℕ) (α : Fin (n + 1) → K), Function.Injective α →
      ∑ j : Fin (n + 1), C (nodeProd α j)⁻¹ * (X - C (α j)) ^ n = C ((-1 : K) ^ n)
  | 0, α, _ => by
    simp
  | n + 1, α, hα => by
    classical
    let P : K[X] := ∑ j : Fin (n + 2), C (nodeProd α j)⁻¹ * (X - C (α j)) ^ (n + 1)
    have hP_deg : P.natDegree ≤ n + 1 := by
      refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
      exact (natDegree_C_mul_le _ _).trans_eq (by simp)
    have hP_eval (k : Fin (n + 2)) : P.eval (α k) = (-1 : K) ^ (n + 1) := by
      let β : Fin (n + 1) → K := fun i ↦ α (k.succAbove i)
      have hβ : Function.Injective β := hα.comp Fin.succAbove_right_injective
      have ih := sym_partial_fraction_poly_by_induction n β hβ
      have ih_eval := congrArg (evalRingHom (α k)) ih
      simp only [map_sum, map_mul, map_pow, map_sub, coe_evalRingHom, eval_C, eval_X] at ih_eval
      have hP_k : eval (α k) P =
          ∑ j ∈ (univ : Finset (Fin (n + 2))).erase k,
            (nodeProd α j)⁻¹ * (α k - α j) ^ (n + 1) := by
        change evalRingHom (α k) P = _
        dsimp only [P]
        rw [← add_sum_erase _ _ (mem_univ k)]
        simp only [map_add, map_sum, map_mul, map_pow, map_sub, coe_evalRingHom, eval_C, eval_X,
          sub_self, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_add]
      rw [hP_k, ← map_succAboveEmb_univ k, Finset.sum_map]
      simp only [Fin.succAboveEmb_apply]
      have hsum_eq :
          ∑ i : Fin (n + 1),
            (nodeProd α (k.succAbove i))⁻¹ * (α k - α (k.succAbove i)) ^ (n + 1) =
          -∑ i : Fin (n + 1), (nodeProd β i)⁻¹ * (α k - β i) ^ n := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hne : k.succAbove i ≠ k := k.succAbove_ne i
        have hnp : nodeProd α (k.succAbove i) =
            (α (k.succAbove i) - α k) * nodeProd β i := nodeProd_succ_eq_mul_sub α k i
        have hnp_ne : nodeProd β i ≠ 0 := nodeProd_ne_zero hβ i
        have hsub_ne : α (k.succAbove i) - α k ≠ 0 := sub_ne_zero.mpr (fun h ↦ hne (hα h))
        have hsub_neg : α k - α (k.succAbove i) = -(α (k.succAbove i) - α k) := by ring
        rw [hnp, pow_succ, hsub_neg]
        dsimp only [β]
        field_simp [hnp_ne, hsub_ne]
      rw [hsum_eq, ih_eval, pow_succ', neg_one_mul]
    let Q : K[X] := P - C ((-1 : K) ^ (n + 1))
    by_contra hne
    have hQ : Q ≠ 0 := sub_ne_zero.mpr hne
    have hQ_deg : Q.natDegree ≤ n + 1 :=
      (natDegree_sub_le _ _).trans (max_le hP_deg (by simp))
    have hroots_sub : Finset.image α univ ⊆ Q.roots.toFinset := by
      intro x hx
      rcases mem_image.mp hx with ⟨k, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, eval_sub, eval_C, hP_eval k, sub_self]
    have hcard_le : (Finset.image α univ).card ≤ Q.roots.toFinset.card :=
      card_le_card hroots_sub
    have hcard_img : (Finset.image α univ).card = n + 2 := by
      rw [card_image_of_injective _ hα, card_fin]
    have hcard_roots : Q.roots.toFinset.card ≤ n + 1 :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' Q).trans hQ_deg)
    omega

end InductionProof

section LagrangeProof

variable {K : Type*} [Field K]

/-- Symmetric partial-fraction polynomial identity (Lagrange interpolation proof): comparing the
leading $X^n$-coefficients of $F(X) = (T - X)^n$ and its Lagrange interpolant over
$\mathbb{K} = K(T)$ yields $\sum_{j=0}^n a_j^{-1}(T - \alpha_j)^n = (-1)^n$ in $K[T]$. -/
theorem sym_partial_fraction_poly {n : ℕ} {α : Fin (n + 1) → K} (hα : Function.Injective α) :
    ∑ j : Fin (n + 1), C (nodeProd α j)⁻¹ * (X - C (α j)) ^ n = C ((-1 : K) ^ n) := by
  let ι : K[X] →+* RatFunc K := algebraMap K[X] (RatFunc K)
  let T : RatFunc K := ι X
  let αK : Fin (n + 1) → RatFunc K := fun j ↦ algebraMap K (RatFunc K) (α j)
  have hαK : Set.InjOn αK (univ : Finset (Fin (n + 1))) := by
    intro i _ j _ h
    exact hα (RingHom.injective (algebraMap K (RatFunc K)) h)
  let F : (RatFunc K)[X] := (C T - X) ^ n
  have hF_eq : F = C ((-1 : RatFunc K) ^ n) * (X - C T) ^ n := by
    dsimp only [F]
    have hsub : (C T - X : (RatFunc K)[X]) = C (-1 : RatFunc K) * (X - C T) := by
      rw [map_neg, map_one]
      ring
    rw [hsub, mul_pow, ← map_pow]
  have hF_deg : F.degree < (univ : Finset (Fin (n + 1))).card := by
    rw [card_fin]
    have hdeg_le : F.natDegree ≤ n := by
      rw [hF_eq]
      exact (natDegree_C_mul_le _ _).trans_eq (by simp)
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hdeg_le))
  have hinterp : Lagrange.interpolate univ αK (fun j ↦ F.eval (αK j)) = F :=
    (Lagrange.eq_interpolate hαK hF_deg).symm
  have hcoeff := congrArg (fun p : (RatFunc K)[X] ↦ p.coeff n) hinterp
  have hmonic_T : ((X - C T : (RatFunc K)[X]) ^ n).Monic := (monic_X_sub_C T).pow n
  have hdeg_mon_T : ((X - C T : (RatFunc K)[X]) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hcoeff_mon_T : ((X - C T : (RatFunc K)[X]) ^ n).coeff n = 1 :=
    calc ((X - C T : (RatFunc K)[X]) ^ n).coeff n
        = ((X - C T : (RatFunc K)[X]) ^ n).coeff ((X - C T : (RatFunc K)[X]) ^ n).natDegree := by
            rw [hdeg_mon_T]
      _ = 1 := hmonic_T.coeff_natDegree
  have hF_coeff : F.coeff n = (-1 : RatFunc K) ^ n := by
    rw [hF_eq, coeff_C_mul, hcoeff_mon_T, mul_one]
  have hbasis_coeff (j : Fin (n + 1)) :
      (Lagrange.basis univ αK j).coeff n = (algebraMap K (RatFunc K) (nodeProd α j))⁻¹ := by
    rw [Lagrange.basis]
    set Qj : (RatFunc K)[X] := ∏ l ∈ univ.erase j, (X - C (αK l))
    have hprod_eq :
        ∏ l ∈ univ.erase j, Lagrange.basisDivisor (αK j) (αK l) =
          C ((algebraMap K (RatFunc K) (nodeProd α j))⁻¹) * Qj := by
      simp only [Lagrange.basisDivisor, Qj]
      rw [prod_mul_distrib, ← map_prod]
      congr 2
      simp [nodeProd_def, map_prod, Finset.prod_inv_distrib, αK]
    rw [hprod_eq, coeff_C_mul]
    have hmonic : Qj.Monic := monic_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C _
    have hdeg_prod : Qj.natDegree = n := by
      dsimp only [Qj]
      rw [natDegree_prod_of_monic _ _ fun l _ ↦ monic_X_sub_C _]
      simp [card_erase_of_mem (mem_univ j)]
    have hcoeff_prod : Qj.coeff n = 1 :=
      calc Qj.coeff n = Qj.coeff Qj.natDegree := by rw [hdeg_prod]
        _ = 1 := hmonic.coeff_natDegree
    rw [hcoeff_prod, mul_one]
  rw [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, hF_coeff] at hcoeff
  have hrat :
      ι (∑ j : Fin (n + 1), C (nodeProd α j)⁻¹ * (X - C (α j)) ^ n) =
        (-1 : RatFunc K) ^ n := by
    rw [map_sum]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hcoeff
    rw [coeff_C_mul, hbasis_coeff j, map_mul, map_pow, map_sub]
    have hFeval : F.eval (αK j) = (T - αK j) ^ n := by
      simp [F]
    rw [hFeval]
    have hC_inv : ι (C (nodeProd α j)⁻¹) = (algebraMap K (RatFunc K) (nodeProd α j))⁻¹ := by
      change algebraMap K (RatFunc K) (nodeProd α j)⁻¹ = _
      exact map_inv₀ (algebraMap K (RatFunc K)) (nodeProd α j)
    have hC_node : ι (C (α j)) = αK j := rfl
    rw [hC_inv, hC_node]
    change (algebraMap K (RatFunc K) (nodeProd α j))⁻¹ * (T - αK j) ^ n =
      (T - αK j) ^ n * (algebraMap K (RatFunc K) (nodeProd α j))⁻¹
    ring
  exact RatFunc.algebraMap_injective K (by simpa using hrat)

/-- Evaluated symmetric partial-fraction identity: for any commutative $K$-algebra $A$,
pairwise distinct $(\alpha_0, \dots, \alpha_n) \in K^{n+1}$, and any $f \in A$,
$$\sum_{j=0}^n a_j^{-1}(f - \alpha_j)^n = (-1)^n \quad \text{in } A.$$ -/
theorem sym_partial_fraction_eval {A : Type*} [CommRing A] [Algebra K A]
    {n : ℕ} {α : Fin (n + 1) → K} (hα : Function.Injective α) (f : A) :
    ∑ j : Fin (n + 1), (nodeProd α j)⁻¹ • (f - algebraMap K A (α j)) ^ n =
      algebraMap K A ((-1 : K) ^ n) := by
  have h := congrArg (aeval f) (sym_partial_fraction_poly hα)
  simpa only [map_sum, map_mul, map_pow, map_sub, aeval_C, aeval_X, Algebra.smul_def] using h

end LagrangeProof

end Papers.arxiv_2107_03536
