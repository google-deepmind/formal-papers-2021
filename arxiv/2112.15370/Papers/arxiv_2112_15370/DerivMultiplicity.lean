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

public import Papers.arxiv_2112_15370.ConjugatePartition
public import Papers.arxiv_2112_15370.ParametricGcd
public import Papers.arxiv_2112_15370.SylvesterFormula

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Derivative Tuples, Incremental GCD Chain, and Conjugate Cofactor Degrees

This module formalizes the derivative-tuple machinery underlying the parametric multiplicity
theorem in Hoon Hong and Jing Yang, *Subresultant of several univariate polynomials*
(`arXiv:2112.15370v4`), under standard Lean axioms:

- **Derivative tuple and root multiplicities**: `derivTuple` ($F = (H^{(0)}, \dots, H^{(t)})$),
  nonvanishing and exact degrees `derivTuple_ne_zero` and `derivTuple_natDegree`, iterated
  derivative multiplicity `rootMultiplicity_iterate_derivative`, and incremental GCD multiplicity
  `rootMultiplicity_incrementalGcd_derivTuple`.
- **Existence of the lexicographic maximum**: `subresultant_ones_derivTuple_ne_zero`, proving
  $s_{(1, \dots, 1)}(F) \ne 0$ via the extended Sylvester determinant.
- **Explicit incremental GCD/cofactor factorization and conjugate identity**:
  `incrementalGcd_derivTuple_eq_prod`, `incrementalCofactor_derivTuple_eq_prod`,
  `icdeg_derivTuple_apply`, `lem_icdeg` ($\mathrm{mult}(H) = \overline{\mathrm{icdeg}(F)}$), and
  the worked particular case `example_icdeg_particular_case` for
  $H = a(x - r_1)^2(x - r_2)^2(x - r_3)$.

## Source correspondence

- Specification file: `paper.tex` (`arXiv:2112.15370v4`)
- : derivative tuple,
  $s_{(1, \dots, 1)}(F) \ne 0$ remark, , , and worked
  particular case.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2112_15370

/-! ### Derivative tuple, degrees, and root multiplicities -/

/-- The tuple $F = (H^{(0)}, H^{(1)}, \dots, H^{(t)})$ of iterated derivatives of a polynomial
$H$ up to order $t = \deg H$. -/
noncomputable def derivTuple {K : Type*} [Semiring K] (H : K[X]) : Fin (H.natDegree + 1) → K[X] :=
  fun i ↦ Polynomial.derivative^[i.1] H

/-- Definitional unfolding of `derivTuple`. -/
theorem derivTuple_def {K : Type*} [Semiring K] (H : K[X]) :
    derivTuple H = fun i ↦ Polynomial.derivative^[i.1] H := by
  rfl

/-- Pointwise evaluation of `derivTuple`. -/
@[simp]
theorem derivTuple_apply {K : Type*} [Semiring K] (H : K[X]) (i : Fin (H.natDegree + 1)) :
    derivTuple H i = Polynomial.derivative^[i.1] H := by
  rfl

/-- Initial entry of `derivTuple H`. -/
theorem derivTuple_zero {K : Type*} [Semiring K] (H : K[X]) :
    derivTuple H 0 = H := by
  rw [derivTuple_apply, Fin.val_zero, Function.iterate_zero, id_eq]

private lemma derivTuple_coeff_sub_ne_zero {K : Type*} [Field K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (i : Fin (H.natDegree + 1)) :
    (derivTuple H i).coeff (H.natDegree - i.1) ≠ 0 := by
  have hi : i.1 ≤ H.natDegree := Nat.lt_succ_iff.mp i.2
  rw [derivTuple_apply, Polynomial.coeff_iterate_derivative, Nat.sub_add_cancel hi, nsmul_eq_mul]
  have hdesc : H.natDegree.descFactorial i.1 ≠ 0 := (Nat.descFactorial_pos.mpr hi).ne'
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hdesc) (Polynomial.leadingCoeff_ne_zero.mpr hH)

/-- In characteristic zero, every entry of `derivTuple H` is nonzero whenever $H \ne 0$. -/
theorem derivTuple_ne_zero {K : Type*} [Field K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (i : Fin (H.natDegree + 1)) :
    derivTuple H i ≠ 0 := by
  intro h0
  have hcoeff := derivTuple_coeff_sub_ne_zero H hH i
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact hcoeff rfl

/-- In characteristic zero, the $i$-th entry of `derivTuple H` has degree $\deg H - i$ whenever
$H \ne 0$. -/
theorem derivTuple_natDegree {K : Type*} [Field K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (i : Fin (H.natDegree + 1)) :
    (derivTuple H i).natDegree = H.natDegree - i.1 := by
  refine le_antisymm ?_ ?_
  · rw [derivTuple_apply]
    exact Polynomial.natDegree_iterate_derivative H i.1
  · exact Polynomial.le_natDegree_of_ne_zero (derivTuple_coeff_sub_ne_zero H hH i)

/-- In characteristic zero, differentiating $m \le \mathrm{mult}(r, H)$ times lowers the root
multiplicity of $r$ by $m$. -/
theorem rootMultiplicity_iterate_derivative {K : Type*} [Field K] [CharZero K]
    (H : K[X]) (r : K) {m : ℕ} (hm : m ≤ H.rootMultiplicity r) :
    (Polynomial.derivative^[m] H).rootMultiplicity r = H.rootMultiplicity r - m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hlt : k < H.rootMultiplicity r := Nat.lt_of_succ_le hm
    have hrt : (Polynomial.derivative^[k] H).IsRoot r :=
      Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity hlt
    rw [Function.iterate_succ_apply', Polynomial.derivative_rootMultiplicity_of_root hrt,
      ih (Nat.le_of_lt hlt)]
    omega

private lemma rootMultiplicity_gcdMonoid_gcd {K : Type*} [Field K] [DecidableEq K]
    (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0) (x : K) :
    (GCDMonoid.gcd p q).rootMultiplicity x =
      min (p.rootMultiplicity x) (q.rootMultiplicity x) := by
  have hassoc : Associated (GCDMonoid.gcd p q) (EuclideanDomain.gcd p q) :=
    associated_of_dvd_dvd
      (EuclideanDomain.dvd_gcd (GCDMonoid.gcd_dvd_left p q) (GCDMonoid.gcd_dvd_right p q))
      (GCDMonoid.dvd_gcd (EuclideanDomain.gcd_dvd_left p q) (EuclideanDomain.gcd_dvd_right p q))
  have hgcd_ne : GCDMonoid.gcd p q ≠ 0 := by
    intro h0
    rw [gcd_eq_zero_iff] at h0
    exact hp h0.1
  have hegcd_ne : EuclideanDomain.gcd p q ≠ 0 := by
    intro h0
    exact hp (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_left p q))
  have hle1 :
      (GCDMonoid.gcd p q).rootMultiplicity x ≤ (EuclideanDomain.gcd p q).rootMultiplicity x := by
    rw [Polynomial.le_rootMultiplicity_iff hegcd_ne]
    exact (Polynomial.pow_rootMultiplicity_dvd _ x).trans hassoc.dvd
  have hle2 :
      (EuclideanDomain.gcd p q).rootMultiplicity x ≤ (GCDMonoid.gcd p q).rootMultiplicity x := by
    rw [Polynomial.le_rootMultiplicity_iff hgcd_ne]
    exact (Polynomial.pow_rootMultiplicity_dvd _ x).trans hassoc.symm.dvd
  rw [le_antisymm hle1 hle2, Polynomial.rootMultiplicity_gcd p q hp hq x]

/-- For every $i \le \deg H$ and $r \in K$, the $i$-th incremental GCD of `derivTuple H` has
root multiplicity $\max(0, \mathrm{mult}(r, H) - i)$ at $r$. -/
theorem rootMultiplicity_incrementalGcd_derivTuple {K : Type*} [Field K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) (i : Fin (H.natDegree + 1)) (r : K) :
    (incrementalGcd (derivTuple H) i).rootMultiplicity r = H.rootMultiplicity r - i.1 := by
  classical
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  induction i using Fin.induction with
  | zero =>
    rw [Fin.val_zero, Nat.sub_zero, incrementalGcd_zero, derivTuple_zero,
      ← Polynomial.count_roots, Polynomial.roots_normalize, Polynomial.count_roots]
  | succ j ih =>
    rw [incrementalGcd_succ, rootMultiplicity_gcdMonoid_gcd _ _
      (incrementalGcd_ne_zero (derivTuple H) hF₀ j.castSucc)
      (derivTuple_ne_zero H hH j.succ) r, ih]
    by_cases hj : j.1 + 1 ≤ H.rootMultiplicity r
    · rw [derivTuple_apply, Fin.val_succ, rootMultiplicity_iterate_derivative H r hj]
      simp only [Fin.val_castSucc]
      omega
    · have h0 : H.rootMultiplicity r - j.1 = 0 := by omega
      rw [Fin.val_castSucc, h0, zero_min, Fin.val_succ]
      omega

/-! ### Nonvanishing of `s_{(1, ..., 1)}(derivTuple H)` -/

private lemma card_filter_lt_self {n : ℕ} (k : Fin n) :
    (Finset.univ.filter fun j : Fin n ↦ j < k).card = k.1 := by
  refine (Finset.card_bij (fun j _ ↦ j.1) (fun _ hj ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    fun m hm ↦ ?_).trans (Finset.card_range k.1)
  · rw [Finset.mem_range]
    exact (Finset.mem_filter.mp hj).2
  · rw [Finset.mem_range] at hm
    exact ⟨⟨m, lt_trans hm k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩

/-- Nonvanishing of $s_{(1, \dots, 1)}(F)$ for $F = (H^{(0)}, \dots, H^{(t)})$ whenever $H \ne 0$
over an algebraically closed field of characteristic zero. -/
theorem subresultant_ones_derivTuple_ne_zero {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    subresultant (derivTuple H) (fun _ : Fin H.natDegree ↦ 1) ≠ 0 := by
  let F := derivTuple H
  have hF₀ : F 0 ≠ 0 := by simpa [F, derivTuple_zero] using hH
  by_cases h0 : H.natDegree = 0
  · have hδ0 : (fun _ : Fin H.natDegree ↦ 1) = 0 := funext fun i ↦ Fin.elim0 (h0 ▸ i)
    rw [hδ0]
    exact subresultant_zero_ne_zero F hF₀
  · have hd_pos : 1 ≤ H.natDegree := Nat.one_le_iff_ne_zero.mpr h0
    let d₀ : ℕ := H.natDegree
    let δ : Fin d₀ → ℕ := fun _ ↦ 1
    have hd₀_eq : (F 0).natDegree = d₀ := by simp [F, d₀]
    have hδ : ∑ i : Fin d₀, δ i ≤ (F 0).natDegree := by simp [δ, hd₀_eq]
    have hδ_ne : δ ≠ 0 := by
      intro h
      have h1 := congrFun h ⟨0, hd_pos⟩
      simp [δ] at h1
    have hdelta0 : deltaZero F δ = 0 := by
      refine le_antisymm ?_ ?_
      · rw [deltaZero_le_iff]
        refine ⟨?_, fun i ↦ ?_⟩
        · have hsum : ∑ i : Fin d₀, (δ i : ℤ) = (d₀ : ℤ) := by simp [δ]
          rw [hsum]
          omega
        · have hdeg_i : (F i.succ).natDegree = d₀ - (i.1 + 1) := by
            simpa [F, d₀] using derivTuple_natDegree H hH i.succ
          rw [hd₀_eq, hdeg_i]
          have hi : i.1 + 1 ≤ d₀ := i.2
          have hdi : (δ i : ℤ) = 1 := rfl
          omega
      · have hle := le_deltaZero_succ F δ ⟨0, hd_pos⟩
        have hdeg_1 : (F (⟨0, hd_pos⟩ : Fin d₀).succ).natDegree = d₀ - 1 :=
          derivTuple_natDegree H hH _
        rw [hd₀_eq, hdeg_1] at hle
        have hdi : (δ ⟨0, hd_pos⟩ : ℤ) = 1 := rfl
        omega
    let M := sylvesterSubresMatrix F δ hδ
    have hS : subresultantPoly F δ = M.det := by
      simpa [M, hdelta0] using thm_coefficients_sylvester_of_nonneg F hF₀ δ hδ hδ_ne hdelta0.ge
    have hN : (F 0).natDegree + (deltaZero F δ).toNat = d₀ := by
      rw [hd₀_eq, hdelta0]
      simp
    let e : Fin d₀ ≃ Fin ((F 0).natDegree + (deltaZero F δ).toNat) := finCongr hN.symm
    let M₀ : Matrix (Fin d₀) (Fin d₀) K[X] := M.submatrix e e
    have hMdet : M.det = M₀.det := (Matrix.det_submatrix_equiv_self e M).symm
    have hrow_eq : ∀ k : Fin d₀,
        (sylvesterRowEquiv δ hδ (deltaZero F δ).toNat).symm (e k) =
          Sum.inr (Sum.inl ⟨k, ⟨0, by simp [δ]⟩⟩) := by
      intro k
      rw [Equiv.symm_apply_eq, sylvesterRowEquiv_inr]
      apply Fin.ext
      dsimp only [e]
      rw [finCongr_apply, Fin.val_cast, finCongr_apply, Fin.val_cast, Fin.val_natAdd, hdelta0,
        Int.toNat_zero, zero_add, subresRowEquiv_inl_val, finSigmaEquiv_val]
      simp only [δ]
      rw [Finset.sum_const, smul_eq_mul, mul_one, card_filter_lt_self k, add_zero]
    have hM₀_entry : ∀ k b : Fin d₀,
        M₀ k b = Polynomial.C ((F k.succ).coeff b.1) := by
      intro k b
      dsimp only [M₀, M]
      rw [Matrix.submatrix_apply, sylvesterSubresMatrix_apply, hrow_eq k]
      simp [e]
    let σ : Equiv.Perm (Fin d₀) :=
      { toFun := Fin.rev
        invFun := Fin.rev
        left_inv := Fin.rev_rev
        right_inv := Fin.rev_rev }
    let M₁ : Matrix (Fin d₀) (Fin d₀) K[X] := M₀.submatrix σ id
    have hlow : M₁.IsLowerTriangular := by
      intro a b hab
      dsimp only [M₁]
      rw [Matrix.submatrix_apply, id_eq, hM₀_entry]
      have hdeg_rev : (F (σ a).succ).natDegree = a.1 := by
        have hdeg := derivTuple_natDegree H hH (σ a).succ
        change (F (σ a).succ).natDegree = d₀ - ((Fin.rev a).1 + 1) at hdeg
        rw [Fin.val_rev] at hdeg
        have ha : a.1 < d₀ := a.2
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_rev.symm ▸ hab), Polynomial.C_0]
    have hM₁_det : M₁.det = Polynomial.C (∏ a : Fin d₀, (F (σ a).succ).leadingCoeff) := by
      rw [Matrix.det_of_isLowerTriangular M₁ hlow, map_prod]
      refine Finset.prod_congr rfl fun a _ ↦ ?_
      dsimp only [M₁]
      rw [Matrix.submatrix_apply, id_eq, hM₀_entry]
      have hdeg_rev : (F (σ a).succ).natDegree = a.1 := by
        have hdeg := derivTuple_natDegree H hH (σ a).succ
        change (F (σ a).succ).natDegree = d₀ - ((Fin.rev a).1 + 1) at hdeg
        rw [Fin.val_rev] at hdeg
        have ha : a.1 < d₀ := a.2
        omega
      rw [← hdeg_rev, Polynomial.coeff_natDegree]
    have hprod_ne : (∏ a : Fin d₀, (F (σ a).succ).leadingCoeff) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun a _ ↦
        Polynomial.leadingCoeff_ne_zero.mpr (derivTuple_ne_zero H hH (σ a).succ)
    have hperm : M₁.det = ↑(Equiv.Perm.sign σ : ℤ) * M₀.det := by
      simpa [M₁] using Matrix.det_permute σ M₀
    intro hzero
    have hsum_eq : (F 0).natDegree - ∑ i : Fin d₀, δ i = 0 := by
      rw [hd₀_eq]
      simp [δ]
    have hcoeff0 : M₀.det.coeff 0 = 0 := by
      change subresultant F δ = 0 at hzero
      rw [subresultant_def, subresultantOfRoots_def, ← subresultantPoly_def, hsum_eq,
        hS, hMdet] at hzero
      exact hzero
    have hM₁_coeff0 : M₁.det.coeff 0 = 0 := by
      rw [hperm]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsgn | hsgn <;>
        simp [hsgn, hcoeff0]
    rw [hM₁_det, Polynomial.coeff_C_zero] at hM₁_coeff0
    exact hprod_ne hM₁_coeff0

/-! ### Explicit factorizations of incremental GCDs and cofactors -/

private lemma rootMultiplicity_X_sub_C_pow_eq {K : Type*} [Field K] [DecidableEq K]
    (r x : K) (k : ℕ) :
    ((Polynomial.X - Polynomial.C r) ^ k).rootMultiplicity x = if x = r then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp_ne : (Polynomial.X - Polynomial.C r) ^ k ≠ 0 :=
      ((Polynomial.monic_X_sub_C r).pow k).ne_zero
    have hq_ne : Polynomial.X - Polynomial.C r ≠ 0 :=
      (Polynomial.monic_X_sub_C r).ne_zero
    rw [pow_succ, Polynomial.rootMultiplicity_mul (mul_ne_zero hp_ne hq_ne), ih,
      Polynomial.rootMultiplicity_X_sub_C]
    split_ifs <;> omega

private lemma rootMultiplicity_prod_monic {K ι : Type*} [Field K]
    (s : Finset ι) (f : ι → K[X]) (hf : ∀ a ∈ s, (f a).Monic) (x : K) :
    (∏ a ∈ s, f a).rootMultiplicity x = ∑ a ∈ s, (f a).rootMultiplicity x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : f a ≠ 0 := (hf a (Finset.mem_insert_self a s)).ne_zero
    have hps : (∏ b ∈ s, f b) ≠ 0 :=
      (Polynomial.monic_prod_of_monic s f fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)).ne_zero
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfa hps),
      ih (fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))]

/-- Explicit root-factorization of the $i$-th incremental GCD of `derivTuple H`. -/
theorem incrementalGcd_derivTuple_eq_prod {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [DecidableEq K] (H : K[X]) (hH : H ≠ 0) (i : Fin (H.natDegree + 1)) :
    incrementalGcd (derivTuple H) i =
      ∏ r ∈ H.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.1) := by
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  let G : K[X] := incrementalGcd (derivTuple H) i
  let P : K[X] :=
    ∏ r ∈ H.roots.toFinset, (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.1)
  have hG_monic : G.Monic := incrementalGcd_monic (derivTuple H) hF₀ i
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
  have hroots_eq : G.roots = P.roots := by
    refine Multiset.ext.mpr fun x ↦ ?_
    rw [Polynomial.count_roots, Polynomial.count_roots,
      rootMultiplicity_incrementalGcd_derivTuple H hH i x]
    dsimp only [P]
    rw [rootMultiplicity_prod_monic _ _ (fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)]
    simp_rw [rootMultiplicity_X_sub_C_pow_eq]
    by_cases hx : x ∈ H.roots.toFinset
    · rw [Finset.sum_eq_single x]
      · simp
      · intro r _ hrx; simp [Ne.symm hrx]
      · intro hx'; exact absurd hx hx'
    · have hrm0 : H.rootMultiplicity x = 0 :=
        Polynomial.rootMultiplicity_eq_zero fun hrt ↦
          hx (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH).mpr hrt))
      rw [hrm0, Nat.zero_sub, Finset.sum_eq_zero]
      intro r hr
      have hne : x ≠ r := fun heq ↦ hx (heq ▸ hr)
      simp [hne]
  have hG_eq := (IsAlgClosed.splits G).eq_prod_roots
  have hP_eq := (IsAlgClosed.splits P).eq_prod_roots
  rw [hG_monic.leadingCoeff, Polynomial.C_1, one_mul] at hG_eq
  rw [hP_monic.leadingCoeff, Polynomial.C_1, one_mul] at hP_eq
  exact hG_eq.trans (by rw [hroots_eq, ← hP_eq])

/-- Explicit squarefree linear-factor formula for the $i$-th incremental cofactor of
`derivTuple H`. -/
theorem incrementalCofactor_derivTuple_eq_prod {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    [DecidableEq K] (H : K[X]) (hH : H ≠ 0) (i : Fin H.natDegree) :
    incrementalCofactor (derivTuple H) i =
      ∏ r ∈ H.roots.toFinset.filter (fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r),
        (Polynomial.X - Polynomial.C r) := by
  have hF₀ : derivTuple H 0 ≠ 0 := by simpa [derivTuple_zero] using hH
  let Q : K[X] :=
    ∏ r ∈ H.roots.toFinset.filter (fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r),
      (Polynomial.X - Polynomial.C r)
  have hmul : incrementalGcd (derivTuple H) i.succ * Q =
      incrementalGcd (derivTuple H) i.castSucc := by
    rw [incrementalGcd_derivTuple_eq_prod H hH i.succ,
      incrementalGcd_derivTuple_eq_prod H hH i.castSucc]
    let p : K → Prop := fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r
    rw [← Finset.prod_filter_mul_prod_filter_not H.roots.toFinset p,
      ← Finset.prod_filter_mul_prod_filter_not H.roots.toFinset p]
    have hmul_pos :
        (∏ r ∈ H.roots.toFinset.filter p,
            (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.succ.1)) * Q =
          ∏ r ∈ H.roots.toFinset.filter p,
            (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.castSucc.1) := by
      dsimp only [Q]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hpr : i.1 + 1 ≤ H.rootMultiplicity r := (Finset.mem_filter.mp hr).2
      rw [Fin.val_succ, Fin.val_castSucc, ← pow_succ]
      congr 1
      omega
    have hmul_zero :
        (∏ r ∈ H.roots.toFinset.filter (fun r ↦ ¬p r),
            (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.succ.1)) =
          ∏ r ∈ H.roots.toFinset.filter (fun r ↦ ¬p r),
            (Polynomial.X - Polynomial.C r) ^ (H.rootMultiplicity r - i.castSucc.1) := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hnot : ¬(i.1 + 1 ≤ H.rootMultiplicity r) := (Finset.mem_filter.mp hr).2
      rw [Fin.val_succ, Fin.val_castSucc]
      have h1 : H.rootMultiplicity r - (i.1 + 1) = 0 := by omega
      have h2 : H.rootMultiplicity r - i.1 = 0 := by omega
      rw [h1, h2]
    rw [mul_right_comm, hmul_pos, hmul_zero]
  have hG_ne : incrementalGcd (derivTuple H) i.succ ≠ 0 :=
    incrementalGcd_ne_zero (derivTuple H) hF₀ i.succ
  exact mul_left_cancel₀ hG_ne
    ((incrementalGcd_mul_incrementalCofactor (derivTuple H) i).trans hmul.symm)

/-- Pointwise formula $\mathrm{icdeg}(F)_i = \#\{r \in \mathrm{roots}(H) : \mathrm{mult}(r, H)
\ge i + 1\}$ for `derivTuple H`. -/
theorem icdeg_derivTuple_apply {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] [DecidableEq K]
    (H : K[X]) (hH : H ≠ 0) (i : Fin H.natDegree) :
    icdeg (derivTuple H) i =
      (H.roots.toFinset.filter (fun r ↦ i.1 + 1 ≤ H.rootMultiplicity r)).card := by
  rw [icdeg_apply, incrementalCofactor_derivTuple_eq_prod H hH i,
    Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ Polynomial.monic_X_sub_C r)]
  simp

/-- The tuple `icdeg (derivTuple H)` is antitone. -/
theorem icdeg_derivTuple_antitone {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    Antitone (icdeg (derivTuple H)) := by
  classical
  exact (multList_eq_conjugateList_of_card_filter H rfl (icdeg (derivTuple H))
    (icdeg_derivTuple_apply H hH)).1

/-- The entries of `icdeg (derivTuple H)` sum to $\deg H$. -/
theorem sum_icdeg_derivTuple {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    ∑ i : Fin H.natDegree, icdeg (derivTuple H) i = H.natDegree := by
  classical
  exact (multList_eq_conjugateList_of_card_filter H rfl (icdeg (derivTuple H))
    (icdeg_derivTuple_apply H hH)).2.1

/-- Conjugate-multiplicity identity: `multList H = conjugateList (icdeg (derivTuple H))`. -/
theorem lem_icdeg {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (H : K[X]) (hH : H ≠ 0) :
    multList H = conjugateList (icdeg (derivTuple H)) := by
  classical
  exact (multList_eq_conjugateList_of_card_filter H rfl (icdeg (derivTuple H))
    (icdeg_derivTuple_apply H hH)).2.2.symm

/-! ### Worked particular case for `lem_icdeg` -/

/-- Worked particular case for $H = a(X - r_1)^2(X - r_2)^2(X - r_3)$ with $a \ne 0$ and
$r_1, r_2, r_3$ pairwise distinct: $\deg H = 5$, $\mathrm{mult}(H) = (2, 2, 1)$, and
$\mathrm{icdeg}(F) = (3, 2, 0, 0, 0)$. -/
theorem example_icdeg_particular_case {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    (a r₁ r₂ r₃ : K) (ha : a ≠ 0) (h₁₂ : r₁ ≠ r₂) (h₁₃ : r₁ ≠ r₃) (h₂₃ : r₂ ≠ r₃) :
    let H : K[X] :=
      Polynomial.C a * (Polynomial.X - Polynomial.C r₁) ^ 2 *
        (Polynomial.X - Polynomial.C r₂) ^ 2 * (Polynomial.X - Polynomial.C r₃)
    H ≠ 0 ∧
      ∃ ht : H.natDegree = 5,
        multList H = [2, 2, 1] ∧
          icdeg (derivTuple H) = ![3, 2, 0, 0, 0] ∘ Fin.cast ht := by
  classical
  intro H
  have h1 : (Polynomial.X - Polynomial.C r₁) ^ 2 ≠ 0 :=
    ((Polynomial.monic_X_sub_C r₁).pow 2).ne_zero
  have h2 : (Polynomial.X - Polynomial.C r₂) ^ 2 ≠ 0 :=
    ((Polynomial.monic_X_sub_C r₂).pow 2).ne_zero
  have h3 : Polynomial.X - Polynomial.C r₃ ≠ 0 := (Polynomial.monic_X_sub_C r₃).ne_zero
  have ha_ne : Polynomial.C a ≠ 0 := Polynomial.C_ne_zero.mpr ha
  have hH : H ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha_ne h1) h2) h3
  have hH_eq : H = Polynomial.C a * ((Polynomial.X - Polynomial.C r₁) ^ 2 *
      (Polynomial.X - Polynomial.C r₂) ^ 2 * (Polynomial.X - Polynomial.C r₃)) := by
    dsimp only [H]
    ring
  have hdeg : H.natDegree = 5 := by
    rw [hH_eq, Polynomial.natDegree_C_mul ha,
      (((Polynomial.monic_X_sub_C r₁).pow 2).mul
        ((Polynomial.monic_X_sub_C r₂).pow 2)).natDegree_mul (Polynomial.monic_X_sub_C r₃),
      ((Polynomial.monic_X_sub_C r₁).pow 2).natDegree_mul ((Polynomial.monic_X_sub_C r₂).pow 2),
      Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hrm : ∀ x : K, H.rootMultiplicity x =
      (if x = r₁ then 2 else 0) + (if x = r₂ then 2 else 0) + (if x = r₃ then 1 else 0) := by
    intro x
    rw [hH_eq, Polynomial.rootMultiplicity_C_mul ha,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
      Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2),
      rootMultiplicity_X_sub_C_pow_eq, rootMultiplicity_X_sub_C_pow_eq,
      Polynomial.rootMultiplicity_X_sub_C]
  have hroots : H.roots.toFinset = {r₁, r₂, r₃} := by
    ext x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hH, Polynomial.IsRoot.def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have hprod_eval :
        H.eval x = a * (x - r₁) ^ 2 * (x - r₂) ^ 2 * (x - r₃) := by
      dsimp only [H]
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    rw [hprod_eval]
    constructor
    · intro hev
      rcases mul_eq_zero.mp hev with h12 | hr3
      · rcases mul_eq_zero.mp h12 with h1' | hr2
        · rcases mul_eq_zero.mp h1' with ha0 | hr1
          · exact absurd ha0 ha
          · left; exact sub_eq_zero.mp (mul_self_eq_zero.mp (sq (x - r₁) ▸ hr1))
        · right; left; exact sub_eq_zero.mp (mul_self_eq_zero.mp (sq (x - r₂) ▸ hr2))
      · right; right; exact sub_eq_zero.mp hr3
    · rintro (rfl | rfl | rfl) <;> simp
  have hic : icdeg (derivTuple H) = ![3, 2, 0, 0, 0] ∘ Fin.cast hdeg := by
    ext i
    rw [icdeg_derivTuple_apply H hH i, hroots]
    have hlt5 : i.1 < 5 := hdeg ▸ i.2
    have hcard_split : ∀ p : K → Prop, ∀ [DecidablePred p],
        (({r₁, r₂, r₃} : Finset K).filter p).card =
          (if p r₁ then 1 else 0) + (if p r₂ then 1 else 0) + (if p r₃ then 1 else 0) := by
      intro p _
      rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
      split_ifs <;> simp_all
    rw [hcard_split, hrm r₁, hrm r₂, hrm r₃]
    simp only [↓reduceIte, h₁₂, h₁₂.symm, h₁₃, h₁₃.symm, h₂₃, h₂₃.symm, add_zero, zero_add]
    change _ = (![3, 2, 0, 0, 0] : Fin 5 → ℕ) ⟨i.1, hlt5⟩
    interval_cases hi : i.1 <;> simp
  have hmult : multList H = [2, 2, 1] := by
    rw [lem_icdeg H hH, hic]
    have hconj_cast :
        conjugateList ((![3, 2, 0, 0, 0] : Fin 5 → ℕ) ∘ Fin.cast hdeg) =
          conjugateList (![3, 2, 0, 0, 0] : Fin 5 → ℕ) := by
      have hmax : tupleMax ((![3, 2, 0, 0, 0] : Fin 5 → ℕ) ∘ Fin.cast hdeg) =
          tupleMax (![3, 2, 0, 0, 0] : Fin 5 → ℕ) := by
        refine le_antisymm ?_ ?_
        · rw [tupleMax_le_iff]; intro j; exact le_tupleMax _ (Fin.cast hdeg j)
        · rw [tupleMax_le_iff]; intro j
          simpa using le_tupleMax ((![3, 2, 0, 0, 0] : Fin 5 → ℕ) ∘ Fin.cast hdeg)
            (Fin.cast hdeg.symm j)
      apply List.ext_getElem
      · simp [conjugateList_length, hmax]
      · intro k hk₁ hk₂
        rw [conjugateList_length] at hk₁ hk₂
        rw [conjugateList_getElem _ hk₁, conjugateList_getElem _ hk₂]
        exact Finset.card_bij (fun j _ ↦ Fin.cast hdeg j)
          (fun j hj ↦ by simpa using hj)
          (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j hj ↦ ⟨Fin.cast hdeg.symm j, by simpa using hj, by simp⟩)
    rw [hconj_cast, example_conjugateTuple]
  exact ⟨hH, hdeg, hmult, hic⟩

end Papers.arxiv_2112_15370

end
