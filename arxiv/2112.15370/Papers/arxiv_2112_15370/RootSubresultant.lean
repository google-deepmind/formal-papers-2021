module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Jing Yang, "Subresultant of
   several univariate polynomials", arXiv:2112.15370 (v4), https://arxiv.org/abs/2112.15370.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2112_15370.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPolynomial.Symmetric.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Root-Based Multi-Polynomial Subresultants and Graded Lexicographic Order

This module formalizes the root-based multi-polynomial subresultant polynomial $S_\delta(F)$,
principal subresultant $s_\delta(F)$, worked cubic-linear example, and graded lexicographic
ordering from Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*
(`arXiv:2112.15370v4`), under standard Lean axioms:

- **Root-based subresultant polynomials and subresultants**: `subresultantPolyOfRoots` and
  `subresultantOfRoots` over arbitrary commutative rings, `rootTupleOfSplits`,
  `subresultantPoly`, and `subresultant` over algebraically closed fields, permutation invariance,
  independence of root enumeration, negative-$\delta_0$ and degree-overflow vanishing, the
  $\delta = 0$ identities $S_0(F) = a_{0, d_0}^{\delta_0 - 1} F_0$ and $s_0(F) \ne 0$, the binary
  degree bound for $t = 1$, and the worked example for $S_{(1, 1)}$.
- **Graded lexicographic order**: `glexLT`, `glexLE`, the type synonym `GlexTuple`, its
  `LinearOrder` instance, and existence of a strictly dominating prefix sum under `glexLT`.

## Main declarations

- `Papers.arxiv_2112_15370.subresultantPolyOfRoots`,
  `Papers.arxiv_2112_15370.subresultantOfRoots`,
  `Papers.arxiv_2112_15370.rootTupleOfSplits`,
  `Papers.arxiv_2112_15370.subresultantPoly`,
  `Papers.arxiv_2112_15370.subresultant`: root-based subresultant polynomials and principal
  subresultant coefficients.
- `Papers.arxiv_2112_15370.subresultantPolyOfRoots_comp_perm`,
  `Papers.arxiv_2112_15370.subresultantPoly_eq_subresultantPolyOfRoots`,
  `Papers.arxiv_2112_15370.subresultant_eq_subresultantOfRoots`,
  `Papers.arxiv_2112_15370.subresultantPolyOfRoots_eq_zpow_mul`,
  `Papers.arxiv_2112_15370.subresultantPoly_eq_zero_of_deltaZero_neg`,
  `Papers.arxiv_2112_15370.subresultantPoly_eq_zero_of_lt_sum`,
  `Papers.arxiv_2112_15370.subresultantPoly_zero`,
  `Papers.arxiv_2112_15370.subresultant_zero_eq`,
  `Papers.arxiv_2112_15370.subresultant_zero_ne_zero`,
  `Papers.arxiv_2112_15370.natDegree_subresultantPoly_lt`,
  `Papers.arxiv_2112_15370.binary_subresultant_degree_le`,
  `Papers.arxiv_2112_15370.example_subresultantPolyOfRoots_one_one`: core identities, degree
  bounds, special cases, and worked example.
- `Papers.arxiv_2112_15370.glexLT`, `Papers.arxiv_2112_15370.glexLE`,
  `Papers.arxiv_2112_15370.GlexTuple`, `Papers.arxiv_2112_15370.toGlex`,
  `Papers.arxiv_2112_15370.ofGlex`,
  `Papers.arxiv_2112_15370.exists_prefix_sum_gt_of_glexLT`: graded lexicographic ordering.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : `subresultantPolyOfRoots`, `subresultantOfRoots`, `rootTupleOfSplits`,
  `subresultantPoly`, `subresultant`, binary degree bound, and worked example for
  $S_{(1, 1)}(F_0, F_1, F_2)$.
-  (graded lexicographic ordering remark and
  $\delta = (0, \dots, 0)$ remark) and  ($\delta = 0$
  formula $S_0(F) = a_{0, d_0}^{\delta_0 - 1} F_0$).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Root-based subresultant polynomial and subresultant -/

/-- The $\delta$-th subresultant polynomial $S_\delta(F)$ evaluated at a given $d_0$-tuple
$\alpha = (\alpha_1, \dots, \alpha_{d_0})$ of roots of $F_0$ over a commutative ring $R$. -/
noncomputable def subresultantPolyOfRoots {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R) : R[X] :=
  if hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree then
    if 0 ≤ deltaZero F δ then
      Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F δ).toNat) *
        MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ)
    else 0
  else 0

/-- Definitional unfolding of `subresultantPolyOfRoots`. -/
theorem subresultantPolyOfRoots_def {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R) :
    subresultantPolyOfRoots F δ α =
      if hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree then
        if 0 ≤ deltaZero F δ then
          Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F δ).toNat) *
            MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ)
        else 0
      else 0 :=
  rfl

/-- The $\delta$-th principal subresultant $s_\delta(F)$ evaluated at a root tuple $\alpha$,
defined as the coefficient of $X^{d_0 - |\delta|}$ in `subresultantPolyOfRoots F δ α`. -/
noncomputable def subresultantOfRoots {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R) : R :=
  (subresultantPolyOfRoots F δ α).coeff ((F 0).natDegree - ∑ i : Fin t, δ i)

/-- Definitional unfolding of `subresultantOfRoots`. -/
theorem subresultantOfRoots_def {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R) :
    subresultantOfRoots F δ α =
      (subresultantPolyOfRoots F δ α).coeff ((F 0).natDegree - ∑ i : Fin t, δ i) :=
  rfl

private lemma map_univ_getElem {α : Type*} :
    ∀ (l : List α) {n : ℕ} (hn : l.length = n),
      Finset.univ.val.map (fun k : Fin n ↦ l[k.1]'(hn ▸ k.2)) = (l : Multiset α)
  | [], 0, _ => by simp
  | [], n + 1, hn => by simp at hn
  | a :: l, 0, hn => by simp at hn
  | a :: l, n + 1, hn => by
    have hn' : l.length = n := by simpa using hn
    have huniv :
        (Finset.univ : Finset (Fin (n + 1))) = insert 0 (Finset.univ.image Fin.succ) := by
      ext x
      refine Fin.cases ?_ ?_ x <;> simp
    have hnotmem : (0 : Fin (n + 1)) ∉ Finset.univ.image Fin.succ := by simp
    have hinj : Function.Injective (Fin.succ : Fin n → Fin (n + 1)) := Fin.succ_injective n
    rw [huniv, Finset.insert_val_of_notMem hnotmem, Finset.image_val_of_injOn hinj.injOn,
      Multiset.map_cons, Multiset.map_map]
    simp [map_univ_getElem l hn']

/-- An ordered $d_0$-tuple of roots of a splitting polynomial $f$ over a field $K$. -/
noncomputable def rootTupleOfSplits {K : Type*} [Field K] {f : K[X]} (hf : f.Splits) :
    Fin f.natDegree → K :=
  fun k ↦
    f.roots.toList[k.1]'(by rw [Multiset.length_toList, ← hf.natDegree_eq_card_roots]; exact k.2)

private theorem map_univ_rootTupleOfSplits {K : Type*} [Field K] {f : K[X]} (hf : f.Splits) :
    Finset.univ.val.map (rootTupleOfSplits hf) = f.roots := by
  have hfun :
      rootTupleOfSplits hf =
        fun k ↦
          f.roots.toList[k.1]'(by
            rw [Multiset.length_toList, ← hf.natDegree_eq_card_roots]
            exact k.2) :=
    rfl
  rw [hfun,
    map_univ_getElem f.roots.toList (by rw [Multiset.length_toList, hf.natDegree_eq_card_roots]),
    Multiset.coe_toList]

/-- The $\delta$-th subresultant polynomial $S_\delta(F) \in K[X]$ of a tuple
$F = (F_0, \dots, F_t)$ over an algebraically closed field $K$. -/
noncomputable def subresultantPoly {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) : K[X] :=
  subresultantPolyOfRoots F δ (rootTupleOfSplits (IsAlgClosed.splits (F 0)))

/-- Definitional unfolding of `subresultantPoly`. -/
theorem subresultantPoly_def {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) :
    subresultantPoly F δ =
      subresultantPolyOfRoots F δ (rootTupleOfSplits (IsAlgClosed.splits (F 0))) :=
  rfl

/-- The $\delta$-th subresultant $s_\delta(F) \in K$ of a tuple $F = (F_0, \dots, F_t)$ over an
algebraically closed field $K$. -/
noncomputable def subresultant {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) : K :=
  subresultantOfRoots F δ (rootTupleOfSplits (IsAlgClosed.splits (F 0)))

/-- Definitional unfolding of `subresultant`. -/
theorem subresultant_def {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) :
    subresultant F δ =
      subresultantOfRoots F δ (rootTupleOfSplits (IsAlgClosed.splits (F 0))) :=
  rfl

private lemma subresultantPolyOfRoots_of_le {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    subresultantPolyOfRoots F δ α =
      if 0 ≤ deltaZero F δ then
        Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F δ).toNat) *
          MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ)
      else 0 := by
  rw [subresultantPolyOfRoots_def, dite_eq_left hδ]

/-- Symmetry of `subresultantPolyOfRoots` under any permutation of the root tuple $\alpha$. -/
theorem subresultantPolyOfRoots_comp_perm {R : Type*} [CommRing R] {t : ℕ}
    (F : Fin (t + 1) → R[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → R)
    (σ : Equiv.Perm (Fin (F 0).natDegree)) :
    subresultantPolyOfRoots F δ (α ∘ σ) = subresultantPolyOfRoots F δ α := by
  by_cases hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree
  · rw [subresultantPolyOfRoots_of_le F δ (α ∘ σ) hδ, subresultantPolyOfRoots_of_le F δ α hδ]
    split_ifs with h0
    · congr 1
      exact Polynomial.eval_vandermondeQuot_comp_perm (subresRowPolys F δ hδ)
        (fun c ↦ Polynomial.C (α c)) σ
    · rfl
  · rw [subresultantPolyOfRoots_def, subresultantPolyOfRoots_def,
      dite_eq_right hδ, dite_eq_right hδ]

/-- Independence of `subresultantPoly` from the ordering of the roots of $F_0$: for any root
tuple $\alpha$ giving the linear factorization $F_0 = a_{0, d_0} \prod_k (X - \alpha_k)$,
`subresultantPoly F δ` agrees with `subresultantPolyOfRoots F δ α`. -/
theorem subresultantPoly_eq_subresultantPolyOfRoots {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → K)
    (hF₀ : F 0 ≠ 0)
    (hprod : F 0 = Polynomial.C (F 0).leadingCoeff *
      ∏ k : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α k))) :
    subresultantPoly F δ = subresultantPolyOfRoots F δ α := by
  have hroots : Finset.univ.val.map α = (F 0).roots := by
    have h1 := congrArg Polynomial.roots hprod
    rw [Polynomial.roots_C_mul _ (Polynomial.leadingCoeff_ne_zero.mpr hF₀)] at h1
    have hprod_eq :
        ∏ k : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α k)) =
          ((Finset.univ.val.map α).map (Polynomial.X - Polynomial.C ·)).prod := by
      rw [Multiset.map_map, Function.comp_def, Finset.prod_map_val]
    rw [hprod_eq, Polynomial.roots_multiset_prod_X_sub_C] at h1
    exact h1.symm
  have hmult :
      Finset.univ.val.map (fun c ↦ Polynomial.C (rootTupleOfSplits (IsAlgClosed.splits (F 0)) c)) =
        Finset.univ.val.map (fun c ↦ Polynomial.C (α c)) := by
    have hmap :
        (Finset.univ.val.map (rootTupleOfSplits (IsAlgClosed.splits (F 0)))).map Polynomial.C =
          (Finset.univ.val.map α).map Polynomial.C := by
      rw [map_univ_rootTupleOfSplits, hroots]
    simpa only [Multiset.map_map, Function.comp_def] using hmap
  by_cases hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree
  · rw [subresultantPoly_def, subresultantPolyOfRoots_of_le F δ _ hδ,
      subresultantPolyOfRoots_of_le F δ α hδ]
    split_ifs with h0
    · congr 1
      let q : MvPolynomial.symmetricSubalgebra (Fin (F 0).natDegree) K[X] :=
        ⟨subresVandermondeQuot F δ hδ, isSymmetric_subresVandermondeQuot F δ hδ⟩
      have hev1 := MvPolynomial.symmetricSubalgebra.aevalMultiset_map
        (fun c ↦ Polynomial.C (rootTupleOfSplits (IsAlgClosed.splits (F 0)) c)) q
      have hev2 := MvPolynomial.symmetricSubalgebra.aevalMultiset_map
        (fun c ↦ Polynomial.C (α c)) q
      change MvPolynomial.aeval _ q.1 = MvPolynomial.aeval _ q.1
      rw [← hev1, ← hev2, hmult]
    · rfl
  · rw [subresultantPoly_def, subresultantPolyOfRoots_def, subresultantPolyOfRoots_def,
      dite_eq_right hδ, dite_eq_right hδ]

/-- Independence of `subresultant` from the ordering of the roots of $F_0$. -/
theorem subresultant_eq_subresultantOfRoots {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) (α : Fin (F 0).natDegree → K)
    (hF₀ : F 0 ≠ 0)
    (hprod : F 0 = Polynomial.C (F 0).leadingCoeff *
      ∏ k : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α k))) :
    subresultant F δ = subresultantOfRoots F δ α := by
  rw [subresultant_def, subresultantOfRoots_def, subresultantOfRoots_def,
    ← subresultantPoly_def, subresultantPoly_eq_subresultantPolyOfRoots F δ α hF₀ hprod]

/-- Over a field $K$, `subresultantPolyOfRoots F δ α` equals $a_{0, d_0}^{\delta_0}$ times the
evaluated Vandermonde quotient for all $\delta_0 \in \mathbb{Z}$ (including $\delta_0 < 0$). -/
theorem subresultantPolyOfRoots_eq_zpow_mul {K : Type*} [Field K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) (α : Fin (F 0).natDegree → K) :
    subresultantPolyOfRoots F δ α =
      Polynomial.C ((F 0).leadingCoeff ^ deltaZero F δ) *
        MvPolynomial.eval (fun c ↦ Polynomial.C (α c)) (subresVandermondeQuot F δ hδ) := by
  rw [subresultantPolyOfRoots_of_le F δ α hδ]
  split_ifs with h0
  · rw [← zpow_natCast, Int.toNat_of_nonneg h0]
  · push Not at h0
    rw [subresVandermondeQuot_eq_zero_of_deltaZero_neg F δ hδ h0, map_zero, mul_zero]

/-- Vanishing of `subresultantPoly` whenever $\delta_0 < 0$. -/
theorem subresultantPoly_eq_zero_of_deltaZero_neg {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) (hneg : deltaZero F δ < 0) :
    subresultantPoly F δ = 0 := by
  by_cases hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree
  · rw [subresultantPoly_def, subresultantPolyOfRoots_of_le F δ _ hδ,
      ite_eq_right (not_le_of_gt hneg)]
  · rw [subresultantPoly_def, subresultantPolyOfRoots_def, dite_eq_right hδ]

/-- Vanishing of `subresultantPoly` whenever $d_0 < |\delta|$. -/
theorem subresultantPoly_eq_zero_of_lt_sum {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ) (h : (F 0).natDegree < ∑ i : Fin t, δ i) :
    subresultantPoly F δ = 0 := by
  rw [subresultantPoly_def, subresultantPolyOfRoots_def, dite_eq_right (not_le_of_gt h)]

/-- Explicit formula $S_0(F) = a_{0, d_0}^{\delta_0 - 1} F_0$ at $\delta = 0$ when $F_0 \ne 0$. -/
theorem subresultantPoly_zero {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultantPoly F 0 =
      Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F 0 - 1)) * F 0 := by
  have h0 : ∑ i : Fin t, (0 : Fin t → ℕ) i ≤ (F 0).natDegree := by simp
  have hlc : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
  let α := rootTupleOfSplits (IsAlgClosed.splits (F 0))
  have hprod :
      F 0 = Polynomial.C (F 0).leadingCoeff *
        ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α c)) := by
    have heq := (IsAlgClosed.splits (F 0)).eq_prod_roots
    rw [← map_univ_rootTupleOfSplits (IsAlgClosed.splits (F 0)), Multiset.map_map,
      Function.comp_def, Finset.prod_map_val] at heq
    exact heq
  calc
    subresultantPoly F 0 =
        Polynomial.C ((F 0).leadingCoeff ^ deltaZero F 0) *
          ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α c)) := by
      rw [subresultantPoly_def, subresultantPolyOfRoots_eq_zpow_mul F 0 h0 α,
        eval_subresVandermondeQuot_zero F h0 α]
    _ = Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F 0 - 1)) *
          (Polynomial.C (F 0).leadingCoeff *
            ∏ c : Fin (F 0).natDegree, (Polynomial.X - Polynomial.C (α c))) := by
      rw [← mul_assoc, ← Polynomial.C_mul, ← zpow_add_one₀ hlc, sub_add_cancel]
    _ = Polynomial.C ((F 0).leadingCoeff ^ (deltaZero F 0 - 1)) * F 0 := by
      rw [← hprod]

/-- Explicit formula $s_0(F) = a_{0, d_0}^{\delta_0}$ at $\delta = 0$ when $F_0 \ne 0$. -/
theorem subresultant_zero_eq {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultant F 0 = (F 0).leadingCoeff ^ deltaZero F 0 := by
  have hlc : (F 0).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hF₀
  rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def,
    subresultantPoly_zero F hF₀]
  simp only [Pi.zero_apply, Finset.sum_const_zero, tsub_zero, Polynomial.coeff_C_mul]
  rw [Polynomial.coeff_natDegree, ← zpow_add_one₀ hlc, sub_add_cancel]

/-- Nonvanishing $s_0(F) \ne 0$ at $\delta = 0$ whenever $F_0 \ne 0$. -/
theorem subresultant_zero_ne_zero {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (hF₀ : F 0 ≠ 0) :
    subresultant F 0 ≠ 0 := by
  rw [subresultant_zero_eq F hF₀]
  exact zpow_ne_zero _ (Polynomial.leadingCoeff_ne_zero.mpr hF₀)

/-- Degree bound $\deg S_\delta(F) < \varepsilon$ whenever $|\delta| \le d_0$. -/
theorem natDegree_subresultantPoly_lt {K : Type*} [Field K] [IsAlgClosed K] {t : ℕ}
    (F : Fin (t + 1) → K[X]) (δ : Fin t → ℕ)
    (hδ : ∑ i : Fin t, δ i ≤ (F 0).natDegree) :
    (subresultantPoly F δ).natDegree < subresultantEpsilon F δ := by
  rw [subresultantPoly_def, subresultantPolyOfRoots_of_le F δ _ hδ]
  split_ifs with h0
  · refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    exact natDegree_eval_subresVandermondeQuot_lt F δ hδ _
  · rw [Polynomial.natDegree_zero]
    exact one_le_subresultantEpsilon hδ

/-- Binary specialization ($t = 1$): for $i \le d_0$ and $\delta = (d_0 - i)$, we have
$\varepsilon = i + 1$ and $\deg S_\delta(F) \le i$. -/
theorem binary_subresultant_degree_le {K : Type*} [Field K] [IsAlgClosed K]
    (F : Fin 2 → K[X]) {i : ℕ} (hi : i ≤ (F 0).natDegree) :
    subresultantEpsilon F (fun _ ↦ (F 0).natDegree - i) = i + 1 ∧
      (subresultantPoly F (fun _ ↦ (F 0).natDegree - i)).natDegree ≤ i := by
  let δ : Fin 1 → ℕ := fun _ ↦ (F 0).natDegree - i
  have hsum : ∑ k : Fin 1, δ k = (F 0).natDegree - i := by simp [δ]
  have heps : subresultantEpsilon F δ = i + 1 := by
    rw [subresultantEpsilon_def, hsum]
    omega
  have hδ : ∑ k : Fin 1, δ k ≤ (F 0).natDegree := by omega
  refine ⟨heps, ?_⟩
  have hlt := natDegree_subresultantPoly_lt F δ hδ
  rw [heps] at hlt
  change (subresultantPoly F δ).natDegree ≤ i
  omega

/-- Worked example: for $F = (F_0, F_1, F_2)$ with
$F_0 = a_{03}(X - \alpha_1)(X - \alpha_2)(X - \alpha_3)$ ($a_{03} \ne 0$),
$F_1 = a_{13} X^3 + a_{12} X^2 + a_{11} X + a_{10}$ ($a_{13} \ne 0$), and
$F_2 = a_{21} X + a_{20}$, the $(1, 1)$-subresultant polynomial is
$-a_{03}(a_{12} + a_{13}(\alpha_1 + \alpha_2 + \alpha_3))(a_{21} X + a_{20})$. -/
theorem example_subresultantPolyOfRoots_one_one {R : Type*} [CommRing R]
    (a₀₃ a₁₃ a₁₂ a₁₁ a₁₀ a₂₁ a₂₀ α₁ α₂ α₃ : R)
    (ha₀₃ : a₀₃ ≠ 0) (ha₁₃ : a₁₃ ≠ 0) :
    let F₀ : R[X] :=
      Polynomial.C a₀₃ * (Polynomial.X - Polynomial.C α₁) *
        (Polynomial.X - Polynomial.C α₂) * (Polynomial.X - Polynomial.C α₃)
    let F₁ : R[X] :=
      Polynomial.C a₁₃ * Polynomial.X ^ 3 + Polynomial.C a₁₂ * Polynomial.X ^ 2 +
        Polynomial.C a₁₁ * Polynomial.X + Polynomial.C a₁₀
    let F₂ : R[X] := Polynomial.C a₂₁ * Polynomial.X + Polynomial.C a₂₀
    let F : Fin 3 → R[X] := ![F₀, F₁, F₂]
    have hdeg₀ : (F 0).natDegree = 3 := by
      have : Nontrivial R := ⟨⟨a₀₃, 0, ha₀₃⟩⟩
      have hm1 := Polynomial.monic_X_sub_C α₁
      have hm2 := Polynomial.monic_X_sub_C α₂
      have hm3 := Polynomial.monic_X_sub_C α₃
      have hF₀_eq : F 0 = Polynomial.C a₀₃ * ((Polynomial.X - Polynomial.C α₁) *
          (Polynomial.X - Polynomial.C α₂) * (Polynomial.X - Polynomial.C α₃)) := by
        simp only [F, Matrix.cons_val_zero, F₀]; ring
      have hlc_ne : (Polynomial.C a₀₃ : R[X]).leadingCoeff *
          ((Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
            (Polynomial.X - Polynomial.C α₃) : R[X]).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_C, (hm1.mul hm2).mul hm3, mul_one]; exact ha₀₃
      rw [hF₀_eq, Polynomial.natDegree_mul' hlc_ne, Polynomial.natDegree_C, zero_add,
        (hm1.mul hm2).natDegree_mul hm3, hm1.natDegree_mul hm2, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
    subresultantPolyOfRoots F ![1, 1] (![α₁, α₂, α₃] ∘ Fin.cast hdeg₀) =
      -Polynomial.C a₀₃ *
        Polynomial.C (a₁₂ + a₁₃ * α₁ + a₁₃ * α₂ + a₁₃ * α₃) *
        (Polynomial.C a₂₁ * Polynomial.X + Polynomial.C a₂₀) := by
  intro F₀ F₁ F₂ F hdeg₀
  have : Nontrivial R := ⟨⟨a₀₃, 0, ha₀₃⟩⟩
  let δ : Fin 2 → ℕ := ![1, 1]
  have hlc₀ : (F 0).leadingCoeff = a₀₃ := by
    have hprod_monic := ((Polynomial.monic_X_sub_C α₁).mul (Polynomial.monic_X_sub_C α₂)).mul
      (Polynomial.monic_X_sub_C α₃)
    have hF₀_eq : F 0 = Polynomial.C a₀₃ * ((Polynomial.X - Polynomial.C α₁) *
        (Polynomial.X - Polynomial.C α₂) * (Polynomial.X - Polynomial.C α₃)) := by
      simp only [F, Matrix.cons_val_zero, F₀]; ring
    have hlc_ne : (Polynomial.C a₀₃ : R[X]).leadingCoeff *
        ((Polynomial.X - Polynomial.C α₁) * (Polynomial.X - Polynomial.C α₂) *
          (Polynomial.X - Polynomial.C α₃) : R[X]).leadingCoeff ≠ 0 := by
      rw [Polynomial.leadingCoeff_C, hprod_monic, mul_one]; exact ha₀₃
    rw [hF₀_eq, Polynomial.leadingCoeff_mul' hlc_ne, Polynomial.leadingCoeff_C,
      hprod_monic, mul_one]
  have hdeg₁ : (F 1).natDegree = 3 := by
    change F₁.natDegree = 3
    let lead : R[X] := Polynomial.C a₁₃ * Polynomial.X ^ 3
    let tail : R[X] :=
      Polynomial.C a₁₂ * Polynomial.X ^ 2 + Polynomial.C a₁₁ * Polynomial.X + Polynomial.C a₁₀
    have hlead : lead.natDegree = 3 := by
      dsimp [lead]
      have hlc_ne :
          (Polynomial.C a₁₃ : R[X]).leadingCoeff * (Polynomial.X ^ 3 : R[X]).leadingCoeff ≠ 0 := by
        rw [Polynomial.leadingCoeff_C, Polynomial.monic_X_pow 3, mul_one]; exact ha₁₃
      rw [Polynomial.natDegree_mul' hlc_ne, Polynomial.natDegree_C, zero_add,
        Polynomial.natDegree_X_pow]
    have htail : tail.natDegree < 3 := by
      dsimp [tail]
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [max_lt_iff]
      refine ⟨?_, by simp⟩
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) ?_
      rw [max_lt_iff]
      exact ⟨lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le a₁₂ 2) (by decide),
        lt_of_le_of_lt
          ((Polynomial.natDegree_C_mul_le a₁₁ Polynomial.X).trans Polynomial.natDegree_X_le)
          (by decide)⟩
    have hF₁_eq : F₁ = tail + lead := by dsimp [F₁, tail, lead]; ring
    rw [hF₁_eq, Polynomial.natDegree_add_eq_right_of_natDegree_lt (hlead ▸ htail), hlead]
  have hdeg₂ : (F 2).natDegree ≤ 1 := by
    change F₂.natDegree ≤ 1
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le
      ((Polynomial.natDegree_C_mul_le a₂₁ Polynomial.X).trans Polynomial.natDegree_X_le) (by simp))
  have hsum : ∑ i : Fin 2, δ i = 2 := by simp [δ, Fin.sum_univ_two]
  have hsum_int : ∑ i : Fin 2, (δ i : ℤ) = 2 := by simp [δ, Fin.sum_univ_two]
  have hδ : ∑ i : Fin 2, δ i ≤ (F 0).natDegree := by omega
  have hdeltaZero : deltaZero F δ = 1 := by
    apply le_antisymm
    · rw [deltaZero_le_iff, hsum_int, Fin.forall_fin_two]
      refine ⟨by omega, ?_, ?_⟩
      · change (1 : ℤ) + ((F 1).natDegree : ℤ) - ((F 0).natDegree : ℤ) ≤ 1; omega
      · change (1 : ℤ) + ((F 2).natDegree : ℤ) - ((F 0).natDegree : ℤ) ≤ 1; omega
    · have hle := le_deltaZero_succ F δ 0
      have h0 : δ 0 = 1 := rfl
      have hF1 : (F (0 : Fin 2).succ).natDegree = 3 := hdeg₁
      omega
  let e₃ : Fin (F 0).natDegree ≃o Fin 3 :=
    { toEquiv := finCongr hdeg₀
      map_rel_iff' := Iff.rfl }
  let Q₃ : MvPolynomial (Fin 3) R[X] :=
    MvPolynomial.rename e₃.toEquiv (subresVandermondeQuot F δ hδ)
  let target : MvPolynomial (Fin 3) R[X] :=
    -(MvPolynomial.C (Polynomial.C a₁₂) +
        MvPolynomial.C (Polynomial.C a₁₃) *
          (MvPolynomial.X 0 + MvPolynomial.X 1 + MvPolynomial.X 2)) *
      MvPolynomial.C (Polynomial.C a₂₁ * Polynomial.X + Polynomial.C a₂₀)
  have hQ₃ : Q₃ = target := by
    refine (Matrix.isRegular_det_vandermonde_X (B := R[X]) 3).right ?_
    dsimp only
    have hvand :
        (Matrix.vandermonde (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) R[X])).det =
          MvPolynomial.rename e₃.toEquiv
            (Matrix.vandermonde
              (MvPolynomial.X : Fin (F 0).natDegree →
                MvPolynomial (Fin (F 0).natDegree) R[X])).det := by
      symm
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde, map_prod]
      refine Finset.prod_bij (fun i _ ↦ e₃ i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ e₃.injective h) (fun j _ ↦ ⟨e₃.symm j, Finset.mem_univ _, by simp⟩)
        fun i _ ↦ ?_
      rw [map_prod]
      refine Finset.prod_bij (fun j _ ↦ e₃ j)
        (fun j hj ↦ Finset.mem_Ioi.mpr (e₃.lt_iff_lt.mpr (Finset.mem_Ioi.mp hj)))
        (fun _ _ _ _ h ↦ e₃.injective h)
        (fun k hk ↦ ⟨e₃.symm k, Finset.mem_Ioi.mpr (e₃.lt_iff_lt.mp (by simpa using hk)), by simp⟩)
        fun j _ ↦ ?_
      simp
    have hmul := congrArg (MvPolynomial.rename e₃.toEquiv)
      (subresVandermondeQuot_mul_det_vandermonde_eq_det_numMatrix F δ hδ)
    rw [map_mul, ← hvand] at hmul
    change Q₃ * (Matrix.vandermonde (MvPolynomial.X : Fin 3 → MvPolynomial (Fin 3) R[X])).det =
      MvPolynomial.rename e₃.toEquiv (subresNumMatrix F δ hδ).det at hmul
    have hmap_num :
        MvPolynomial.rename e₃.toEquiv (subresNumMatrix F δ hδ).det =
          ((subresNumMatrix F δ hδ).map (MvPolynomial.rename e₃.toEquiv)).det := by
      rw [AlgHom.map_det]; rfl
    rw [hmul, hmap_num]
    let e₄ : Fin 4 ≃ Fin ((F 0).natDegree + 1) := finCongr (by omega)
    let M₄ : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 3) R[X]) :=
      ((subresNumMatrix F δ hδ).map (MvPolynomial.rename e₃.toEquiv)).submatrix e₄ e₄
    have hM₄_det : ((subresNumMatrix F δ hδ).map (MvPolynomial.rename e₃.toEquiv)).det = M₄.det :=
      (Matrix.det_submatrix_equiv_self e₄ _).symm
    rw [hM₄_det]
    have haeval1 :
        ∀ c : Fin 3,
          MvPolynomial.rename e₃.toEquiv
              (Polynomial.aeval (MvPolynomial.X (e₃.symm c)) ((F 1).map Polynomial.C)) =
            MvPolynomial.C (Polynomial.C a₁₃) * MvPolynomial.X c ^ 3 +
              MvPolynomial.C (Polynomial.C a₁₂) * MvPolynomial.X c ^ 2 +
              MvPolynomial.C (Polynomial.C a₁₁) * MvPolynomial.X c +
              MvPolynomial.C (Polynomial.C a₁₀) := by
      intro c; have hF1_val : F 1 = F₁ := rfl; rw [hF1_val]; dsimp [F₁]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, map_add, map_mul, map_pow]
    have haeval2 :
        ∀ c : Fin 3,
          MvPolynomial.rename e₃.toEquiv
              (Polynomial.aeval (MvPolynomial.X (e₃.symm c)) ((F 2).map Polynomial.C)) =
            MvPolynomial.C (Polynomial.C a₂₁) * MvPolynomial.X c +
              MvPolynomial.C (Polynomial.C a₂₀) := by
      intro c; have hF2_val : F 2 = F₂ := rfl; rw [hF2_val]; dsimp [F₂]
      simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
        map_add, map_mul]
    have hrow0 : (subresNumRowEquiv δ hδ).symm (e₄ 0) = Sum.inl ⟨0, ⟨0, by decide⟩⟩ := by
      rw [Equiv.symm_apply_eq, subresNumRowEquiv_inl, finSigmaEquiv_zero_index]
      apply Fin.ext; simp [e₄]
    have hrow1 : (subresNumRowEquiv δ hδ).symm (e₄ 1) = Sum.inl ⟨1, ⟨0, by decide⟩⟩ := by
      change (subresNumRowEquiv δ hδ).symm (e₄ 1) =
        Sum.inl ⟨(0 : Fin 1).succ, ⟨0, by decide⟩⟩
      rw [Equiv.symm_apply_eq, subresNumRowEquiv_inl, finSigmaEquiv_succ_index,
        finSigmaEquiv_zero_index]
      apply Fin.ext; rfl
    have hrow2 : (subresNumRowEquiv δ hδ).symm (e₄ 2) = Sum.inr ⟨0, by omega⟩ := by
      rw [Equiv.symm_apply_eq, subresNumRowEquiv_inr]; apply Fin.ext; simp [e₄, hsum]
    have hrow3 : (subresNumRowEquiv δ hδ).symm (e₄ 3) = Sum.inr ⟨1, by omega⟩ := by
      rw [Equiv.symm_apply_eq, subresNumRowEquiv_inr]; apply Fin.ext; simp [e₄, hsum]
    have hcol : ∀ c : Fin 3, e₄ c.castSucc = (e₃.symm c).castSucc := by
      intro c; apply Fin.ext; simp [e₄, e₃]
    have hcol3 : e₄ (Fin.last 3) = Fin.last (F 0).natDegree := by
      apply Fin.ext; simp [e₄, hdeg₀]
    have hmin_entry :
        ∀ (r₀ : Fin 4) (i j : Fin 3),
          M₄ (r₀.succAbove i) ((Fin.last 3).succAbove j) =
            ![MvPolynomial.C (Polynomial.C a₁₃) * MvPolynomial.X j ^ 3 +
                MvPolynomial.C (Polynomial.C a₁₂) * MvPolynomial.X j ^ 2 +
                MvPolynomial.C (Polynomial.C a₁₁) * MvPolynomial.X j +
                MvPolynomial.C (Polynomial.C a₁₀),
              MvPolynomial.C (Polynomial.C a₂₁) * MvPolynomial.X j +
                MvPolynomial.C (Polynomial.C a₂₀),
              1,
              MvPolynomial.X j] (r₀.succAbove i) := by
      intro r₀ i j
      rw [Fin.succAbove_last]
      generalize r₀.succAbove i = r
      fin_cases r
      · simpa [M₄, subresNumMatrix_apply, hrow0, hcol] using haeval1 j
      · simpa [M₄, subresNumMatrix_apply, hrow1, hcol] using haeval2 j
      · simp [M₄, subresNumMatrix_apply, hrow2, hcol]
      · simp [M₄, subresNumMatrix_apply, hrow3, hcol]
    have hlast_col :
        ∀ r : Fin 4, M₄ r (Fin.last 3) = ![0, 0, 1, MvPolynomial.C Polynomial.X] r := by
      intro r
      have hr : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by
        rcases r with ⟨_ | _ | _ | _ | n, hn⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
        · omega
      dsimp only [M₄]
      rw [Matrix.submatrix_apply, Matrix.map_apply, subresNumMatrix_apply, hcol3]
      rcases hr with rfl | rfl | rfl | rfl <;>
        [rw [hrow0]; rw [hrow1]; rw [hrow2]; rw [hrow3]] <;>
        · dsimp only; rw [Fin.lastCases_last]; simp
    have hvec : ∀ x₀ x₁ x₂ x₃ : MvPolynomial (Fin 3) R[X],
        ![x₀, x₁, x₂, x₃] 0 = x₀ ∧ ![x₀, x₁, x₂, x₃] 1 = x₁ ∧
        ![x₀, x₁, x₂, x₃] 2 = x₂ ∧ ![x₀, x₁, x₂, x₃] 3 = x₃ := fun _ _ _ _ ↦ ⟨rfl, rfl, rfl, rfl⟩
    rw [Matrix.det_succ_column M₄ (Fin.last 3), Fin.sum_univ_four]
    simp only [hlast_col, hvec, zero_mul, mul_zero, add_zero, zero_add, Fin.val_two, Fin.val_last]
    have hsa2 : (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧
        (2 : Fin 4).succAbove 2 = 3 := ⟨rfl, rfl, rfl⟩
    have hsa3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
        (3 : Fin 4).succAbove 2 = 2 := ⟨rfl, rfl, rfl⟩
    rw [Matrix.det_fin_three, Matrix.det_fin_three, Matrix.det_fin_three]
    simp only [Matrix.submatrix_apply, hmin_entry]
    dsimp [target]
    simp only [hsa2, hsa3, hvec, pow_zero, pow_one, map_add, map_mul]
    ring
  have hδ_lit : ∑ i : Fin 2, (![1, 1] : Fin 2 → ℕ) i ≤ (F 0).natDegree := hδ
  have hdeltaZero' : deltaZero F ![1, 1] = 1 := hdeltaZero
  rw [subresultantPolyOfRoots_of_le F ![1, 1] _ hδ_lit, ite_eq_left (by omega)]
  have hpow : (F 0).leadingCoeff ^ (deltaZero F ![1, 1]).toNat = a₀₃ := by
    rw [hlc₀, hdeltaZero']; simp
  have heval_rel :
      MvPolynomial.eval (fun c ↦ Polynomial.C ((![α₁, α₂, α₃] ∘ Fin.cast hdeg₀) c))
          (subresVandermondeQuot F ![1, 1] hδ_lit) =
        MvPolynomial.eval (fun c : Fin 3 ↦ Polynomial.C (![α₁, α₂, α₃] c)) Q₃ := by
    dsimp [Q₃]; rw [MvPolynomial.eval_rename]; rfl
  rw [hpow, heval_rel, hQ₃]
  dsimp [target]
  simp only [map_mul, map_neg, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-! ### Graded lexicographic order -/

/-- Strict graded lexicographic order on $t$-tuples in $\mathbb{N}^t$: $\gamma \prec_{\mathrm{glex}}
\delta$ iff $|\gamma| < |\delta|$, or $|\gamma| = |\delta|$ and $\gamma_i < \delta_i$ at the
first index $i$ where $\gamma_i \ne \delta_i$. -/
def glexLT {t : ℕ} (γ δ : Fin t → ℕ) : Prop :=
  (∑ i : Fin t, γ i < ∑ i : Fin t, δ i) ∨
    (∑ i : Fin t, γ i = ∑ i : Fin t, δ i ∧
      ∃ i : Fin t, (∀ j : Fin t, j < i → γ j = δ j) ∧ γ i < δ i)

/-- Weak graded lexicographic order on $t$-tuples in $\mathbb{N}^t$: $\gamma \preceq_{\mathrm{glex}}
\delta$ iff $\gamma = \delta$ or $\gamma \prec_{\mathrm{glex}} \delta$. -/
def glexLE {t : ℕ} (γ δ : Fin t → ℕ) : Prop := γ = δ ∨ glexLT γ δ

/-- Type synonym for `Fin t → ℕ` equipped with the graded lexicographic linear order. -/
def GlexTuple (t : ℕ) := Fin t → ℕ

/-- Embedding a tuple `Fin t → ℕ` into `GlexTuple t`. -/
def toGlex {t : ℕ} : (Fin t → ℕ) ≃ GlexTuple t := Equiv.refl _

/-- Projecting a `GlexTuple t` back to `Fin t → ℕ`. -/
def ofGlex {t : ℕ} : GlexTuple t ≃ (Fin t → ℕ) := Equiv.refl _

/-- Round-trip identity `toGlex (ofGlex x) = x`. -/
@[simp] theorem toGlex_ofGlex {t : ℕ} (x : GlexTuple t) : toGlex (ofGlex x) = x := rfl

/-- Round-trip identity `ofGlex (toGlex x) = x`. -/
@[simp] theorem ofGlex_toGlex {t : ℕ} (x : Fin t → ℕ) : ofGlex (toGlex x) = x := rfl

/-- Graded lexicographic `LinearOrder` on `GlexTuple t` induced from `ℕ ×ₗ Lex (Fin t → ℕ)`. -/
noncomputable instance instLinearOrderGlexTuple (t : ℕ) : LinearOrder (GlexTuple t) :=
  LinearOrder.lift'
    (fun x : GlexTuple t ↦ toLex (∑ i : Fin t, ofGlex x i, toLex (ofGlex x)))
    fun _ _ h ↦ ofGlex.injective (toLex.injective (Prod.ext_iff.mp (toLex.injective h)).2)

/-- Characterization of strict inequality on `GlexTuple t` in terms of `glexLT`. -/
theorem glexLT_iff {t : ℕ} (γ δ : Fin t → ℕ) : toGlex γ < toGlex δ ↔ glexLT γ δ := by
  change toLex (∑ i : Fin t, γ i, toLex γ) < toLex (∑ i : Fin t, δ i, toLex δ) ↔ glexLT γ δ
  rw [Prod.Lex.toLex_lt_toLex]; rfl

/-- Characterization of weak inequality on `GlexTuple t` in terms of `glexLE`. -/
theorem glexLE_iff {t : ℕ} (γ δ : Fin t → ℕ) : toGlex γ ≤ toGlex δ ↔ glexLE γ δ := by
  rw [le_iff_eq_or_lt, glexLT_iff, glexLE, toGlex.injective.eq_iff]

/-- If $\theta \prec_{\mathrm{glex}} \delta$, there exists an index $l$ where the prefix sum of
$\theta$ up to $l$ is strictly smaller than that of $\delta$. -/
theorem exists_prefix_sum_gt_of_glexLT {t : ℕ} {θ δ : Fin t → ℕ} (h : glexLT θ δ) :
    ∃ l : Fin t,
      ∑ j ∈ Finset.univ.filter (· ≤ l), θ j < ∑ j ∈ Finset.univ.filter (· ≤ l), δ j := by
  rcases h with hsum | ⟨_, i, hprev, hi⟩
  · cases t with
    | zero => simp at hsum
    | succ n =>
      refine ⟨Fin.last n, ?_⟩
      have huniv : Finset.univ.filter (· ≤ Fin.last n) = Finset.univ := by
        ext j; simp [Fin.le_last]
      rw [huniv]; exact hsum
  · refine ⟨i, ?_⟩
    have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
    have hprev_sum :
        ∑ j ∈ Finset.univ.filter (· < i), θ j = ∑ j ∈ Finset.univ.filter (· < i), δ j :=
      Finset.sum_congr rfl fun j hj ↦ hprev j (Finset.mem_filter.mp hj).2
    rw [hsplit, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem, hprev_sum]
    omega

end Papers.arxiv_2112_15370

end
