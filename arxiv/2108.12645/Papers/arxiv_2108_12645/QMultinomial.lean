module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Ekholm, Piotr Kucharski, Pietro
   Longhi, "Knot homologies and generalized quiver partition functions", arXiv:2108.12645 (v2),
   https://arxiv.org/abs/2108.12645. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_12645.Defs
public import PaperLib.Algebra.Bialgebra.SkewPairing
public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import PaperLib.Analysis.QCalculus.QBinomial
public import PaperLib.RingTheory.HabiroRing.QMultinomial
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Tactic.Ring

/-!
# Toric Brane Quantum Affine Space and Noncommutative $q$-Multinomial Theorem

Algebraic theory of $q$-multinomial coefficients, the toric brane quantum affine space, and the
inductive derivation of the noncommutative $q$-multinomial identity.

## Main declarations

- `Papers.arxiv_2108_12645.qMultinomial`, `polyQMultinomial`: finite-tuple bridges to
  `QAnalogue.qMultinom` and `QAnalogue.polyQMultinom` over arbitrary semirings, polynomiality with
  natural-number coefficients (`eval₂_nat_polyQMultinomial`, `qMultinomial_nat_pos`,
  `polyQMultinomial_ne_zero`), `q = 1` specialization, and exact $q$-Pochhammer quotient identity
  (`qMultinomial_eq_qPochhammer_div`).
- `Papers.arxiv_2108_12645.toricBraneMatrix`, `IsToricBraneFamily`, `toricBraneOp`:
  multiplicatively antisymmetric parameter matrix `q^{2 \mathrm{sgn}(j - i)}` and degree-`r` toric
  brane operator.
- `Papers.arxiv_2108_12645.sum_pow_eq_sum_qMultinomial_mul_prod`: noncommutative $q$-multinomial
  theorem `(∑ i, Z i)^r = ∑_{|d|=r} [r; d]_{q^2} • Z_0^{d_0} ⋯ Z_{m-1}^{d_{m-1}}` and degree
  recursion (`toricBraneOp_succ`).
- `Papers.arxiv_2108_12645.toricBrane_quantumAffineSpace_sum_pow`: instantiation on
  `QuantumAffineSpace (toricBraneMatrix q m)` with PBW coefficient extraction and `m = 2, r = 2`
  witnesses.

## Source correspondence

Formalizes Section 4.3.1 (`eq:Z-commutator`, `eq:Pr-sum`, `eq:q-multinomial-def`, `eq:Pr-power`),
Section 4.3.2 (`eq:Z-recursion`), Section 5.2 (positivity and `r = 2` expansion), and Appendix A
(`app:q-multinomial-proof`) of `arXiv:2108.12645v2`, under standard Lean axioms.

## Formalization Notes

None for the definitions and theorems in this module.
-/

public section

namespace Papers.arxiv_2108_12645

open QAnalogue

/-! ### $q$-Multinomial Coefficients -/

section QMultinomialCoeffs

private lemma qMultinom_append_singleton {R : Type*} [Semiring R] (q : R) (l : List ℕ) (k : ℕ) :
    QAnalogue.qMultinom q (l ++ [k]) =
      QAnalogue.qMultinom q l * QAnalogue.qBinom q (l.sum + k) k := by
  have hN : QAnalogue.polyQMultinom ℕ (l ++ [k]) =
      QAnalogue.polyQMultinom ℕ l * QAnalogue.polyQBinom ℕ (l.sum + k) k := by
    rw [QAnalogue.polyQMultinom_append, List.sum_singleton, QAnalogue.polyQMultinom_singleton,
      mul_one, mul_comm, QAnalogue.polyQBinom_def, QAnalogue.polyQBinom_def]
    congr 1
    simpa using QAnalogue.qBinom_sub_self (Polynomial.X : Polynomial ℕ) (Nat.le_add_left k l.sum)
  simpa only [map_mul, QAnalogue.aeval_polyQMultinom, QAnalogue.aeval_polyQBinom] using
    congrArg (Polynomial.aeval q) hN

private lemma qMultinom_nat_pos (q : ℕ) (l : List ℕ) : 0 < QAnalogue.qMultinom q l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [QAnalogue.qMultinom_cons, ← qBinom_eq_qAnalogueQBinom]
    exact Nat.mul_pos (Nat.qBinom_pos q (Nat.le_add_right a l.sum)) ih

section SemiringBasic
variable {R : Type*} [Semiring R]

/-- The finite-tuple Gaussian $q$-multinomial coefficient `[r; d]_q` over a semiring `R`, defined
via `QAnalogue.qMultinom q (List.ofFn d)` when `∑ i, d i = r` and `0` otherwise. -/
def qMultinomial (q : R) {m : ℕ} (r : ℕ) (d : Fin m → ℕ) : R :=
  if ∑ i : Fin m, d i = r then QAnalogue.qMultinom q (List.ofFn d) else 0

lemma qMultinomial_def (q : R) {m : ℕ} (r : ℕ) (d : Fin m → ℕ) :
    qMultinomial q r d =
      if ∑ i : Fin m, d i = r then QAnalogue.qMultinom q (List.ofFn d) else 0 := by rfl

lemma qMultinomial_of_sum_eq (q : R) {m r : ℕ} {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    qMultinomial q r d = QAnalogue.qMultinom q (List.ofFn d) := by
  rw [qMultinomial_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

/-- `qMultinomial q r d` vanishes whenever `∑ i, d i ≠ r`. -/
theorem qMultinomial_eq_zero_of_sum_ne (q : R) {m r : ℕ} {d : Fin m → ℕ}
    (h : ∑ i : Fin m, d i ≠ r) : qMultinomial q r d = 0 := by
  rw [qMultinomial_def, ite_eq_right_iff.mpr fun hd ↦ absurd hd h]

@[simp] lemma qMultinomial_zero_vars (q : R) (r : ℕ) (d : Fin 0 → ℕ) :
    qMultinomial q r d = if r = 0 then 1 else 0 := by
  rw [qMultinomial_def]
  simp [eq_comm]

/-- Nested $q$-binomial factorization of `qMultinomial` along `Fin.snoc`. -/
@[simp] lemma qMultinomial_snoc (q : R) {m : ℕ} (r : ℕ) (d' : Fin m → ℕ) (k : ℕ) :
    qMultinomial q r (Fin.snoc d' k) = qMultinomial q (r - k) d' * QAnalogue.qBinom q r k := by
  have hsum : ∑ i : Fin (m + 1), Fin.snoc d' k i = (∑ i : Fin m, d' i) + k := by
    rw [Fin.sum_univ_castSucc]; simp
  by_cases h : (∑ i : Fin m, d' i) + k = r
  · have hd' : ∑ i : Fin m, d' i = r - k := by omega
    have hofFn : List.ofFn (Fin.snoc d' k) = List.ofFn d' ++ [k] := by
      rw [List.ofFn_succ', List.concat_eq_append]; simp
    rw [qMultinomial_of_sum_eq q (hsum.trans h), qMultinomial_of_sum_eq q hd', hofFn,
      qMultinom_append_singleton, Fin.sum_ofFn, h]
  · rw [qMultinomial_eq_zero_of_sum_ne q (hsum ▸ h)]
    by_cases hk : k ≤ r
    · rw [qMultinomial_eq_zero_of_sum_ne q (show ∑ i : Fin m, d' i ≠ r - k by omega), zero_mul]
    · rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega), mul_zero]

lemma qMultinomial_succ_vars (q : R) {m : ℕ} (r : ℕ) (d : Fin (m + 1) → ℕ) :
    qMultinomial q r d =
      qMultinomial q (r - d (Fin.last m)) (Fin.init d) *
        QAnalogue.qBinom q r (d (Fin.last m)) := by
  simpa using qMultinomial_snoc q r (Fin.init d) (d (Fin.last m))

lemma qMultinomial_one_vars (q : R) (r : ℕ) (d : Fin 1 → ℕ) :
    qMultinomial q r d = if d 0 = r then 1 else 0 := by
  rw [qMultinomial_def, Fin.sum_univ_one]
  have hofFn : List.ofFn d = [d 0] := rfl
  rw [hofFn, QAnalogue.qMultinom_singleton]

lemma qMultinomial_two_vars (q : R) (r : ℕ) (d : Fin 2 → ℕ) :
    qMultinomial q r d = if d 0 + d 1 = r then QAnalogue.qBinom q r (d 1) else 0 := by
  by_cases h : d 0 + d 1 = r
  · have hofFn : List.ofFn d = [d 0, d 1] := rfl
    rw [qMultinomial_of_sum_eq q (by simpa [Fin.sum_univ_two] using h), hofFn,
      QAnalogue.qMultinom_pair, h, show d 0 = r - d 1 by omega,
      QAnalogue.qBinom_sub_self q (by omega)]
    simp
  · rw [ite_eq_right_iff.mpr fun hh ↦ absurd hh h]
    exact qMultinomial_eq_zero_of_sum_ne q (by simpa [Fin.sum_univ_two] using h)

@[simp] lemma qMultinomial_zero_right_self (q : R) {m : ℕ} :
    qMultinomial q 0 (0 : Fin m → ℕ) = 1 := by
  rw [qMultinomial_of_sum_eq q (by simp)]
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.ofFn_succ]
    exact (QAnalogue.qMultinom_zero_cons q _).trans ih

lemma map_qMultinomial {S : Type*} [Semiring S] (f : R →+* S) (q : R) {m : ℕ} (r : ℕ)
    (d : Fin m → ℕ) : f (qMultinomial q r d) = qMultinomial (f q) r d := by
  by_cases hd : ∑ i : Fin m, d i = r
  · rw [qMultinomial_of_sum_eq q hd, qMultinomial_of_sum_eq (f q) hd, QAnalogue.map_qMultinom]
  · rw [qMultinomial_eq_zero_of_sum_ne q hd, qMultinomial_eq_zero_of_sum_ne (f q) hd, map_zero]

end SemiringBasic

/-- Universal polynomial $q$-multinomial coefficient `[r; d]_X ∈ R[X]`, defined via
`QAnalogue.polyQMultinom R (List.ofFn d)` when `∑ i, d i = r` and `0` otherwise. -/
noncomputable def polyQMultinomial (R : Type*) [Semiring R] {m : ℕ} (r : ℕ)
    (d : Fin m → ℕ) : Polynomial R :=
  if ∑ i : Fin m, d i = r then QAnalogue.polyQMultinom R (List.ofFn d) else 0

lemma polyQMultinomial_def (R : Type*) [Semiring R] {m : ℕ} (r : ℕ) (d : Fin m → ℕ) :
    polyQMultinomial R r d =
      if ∑ i : Fin m, d i = r then QAnalogue.polyQMultinom R (List.ofFn d) else 0 := by rfl

lemma eval_polyQMultinomial {A : Type*} [CommSemiring A] (q : A) {m : ℕ} (r : ℕ) (d : Fin m → ℕ) :
    (polyQMultinomial A r d).eval q = qMultinomial q r d := by
  by_cases hd : ∑ i : Fin m, d i = r
  · rw [polyQMultinomial_def, qMultinomial_of_sum_eq q hd,
      ite_eq_left_iff.mpr fun h ↦ absurd hd h, QAnalogue.eval_polyQMultinom]
  · rw [polyQMultinomial_def, qMultinomial_eq_zero_of_sum_ne q hd,
      ite_eq_right_iff.mpr fun h ↦ absurd h hd, Polynomial.eval_zero]

/-- Evaluating `polyQMultinomial ℕ r d` at `q` recovers `qMultinomial q r d`, exhibiting it as a
finite polynomial in `q` with natural-number coefficients. -/
theorem eval₂_nat_polyQMultinomial {A : Type*} [CommSemiring A] (q : A) {m : ℕ} (r : ℕ)
    (d : Fin m → ℕ) :
    (polyQMultinomial ℕ r d).eval₂ (Nat.castRingHom A) q = qMultinomial q r d := by
  rw [← Polynomial.eval_map, ← eval_polyQMultinomial]
  by_cases hd : ∑ i : Fin m, d i = r
  · simp [polyQMultinomial_def, hd, QAnalogue.map_polyQMultinom]
  · simp [polyQMultinomial_def, hd]

/-- Positivity over `ℕ`: whenever `∑ i, d i = r`, `0 < qMultinomial q r d` for all `q : ℕ`. -/
theorem qMultinomial_nat_pos (q : ℕ) {m r : ℕ} {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    0 < qMultinomial q r d := by
  rw [qMultinomial_of_sum_eq q hd]
  exact qMultinom_nat_pos q (List.ofFn d)

/-- Whenever `∑ i, d i = r`, the universal polynomial `polyQMultinomial R r d` is monic. -/
theorem monic_polyQMultinomial (R : Type*) [Semiring R] {m r : ℕ} {d : Fin m → ℕ}
    (hd : ∑ i : Fin m, d i = r) : (polyQMultinomial R r d).Monic := by
  rw [polyQMultinomial_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
  exact QAnalogue.monic_polyQMultinom R (List.ofFn d)

/-- Whenever `∑ i, d i = r`, the `ℕ`-polynomial `polyQMultinomial ℕ r d` is nonzero. -/
theorem polyQMultinomial_ne_zero {m r : ℕ} {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    polyQMultinomial ℕ r d ≠ 0 :=
  (monic_polyQMultinomial ℕ hd).ne_zero

/-- Denominator-cleared $q$-factorial identity: `[r; d]_q * ∏ i, [d i]_q! = [r]_q!`. -/
theorem qMultinomial_mul_prod_qFactorial {A : Type*} [CommSemiring A] (q : A) {m r : ℕ}
    {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    qMultinomial q r d * ∏ i : Fin m, qFactorial q (d i) = qFactorial q r := by
  have h := QAnalogue.qMultinom_mul_prod_qFactorial q (List.ofFn d)
  rwa [← qMultinomial_of_sum_eq q hd, List.map_ofFn, Function.comp_def, Fin.prod_ofFn,
    Fin.sum_ofFn, hd] at h

/-- Classical `q = 1` specialization recovering `Nat.multinomial Finset.univ d`. -/
theorem qMultinomial_one_left {R : Type*} [Semiring R] {m r : ℕ} {d : Fin m → ℕ}
    (hd : ∑ i : Fin m, d i = r) :
    qMultinomial (1 : R) r d = (Nat.multinomial Finset.univ d : R) := by
  have hnat : QAnalogue.qMultinom (1 : ℕ) (List.ofFn d) = Nat.multinomial Finset.univ d := by
    have h1 := QAnalogue.qMultinom_one_left_mul_prod_factorial (A := ℕ) (List.ofFn d)
    simp only [Nat.cast_id, List.map_ofFn, Function.comp_def, Fin.prod_ofFn,
      Fin.sum_ofFn, hd] at h1
    have h2 : Nat.multinomial Finset.univ d * ∏ i : Fin m, (d i).factorial = r.factorial := by
      rw [mul_comm, ← hd]; exact Nat.multinomial_spec Finset.univ d
    exact Nat.eq_of_mul_eq_mul_right (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (d i))
      (h1.trans h2.symm)
  rw [qMultinomial_of_sum_eq (1 : R) hd, ← hnat]
  simpa using (QAnalogue.map_qMultinom (Nat.castRingHom R) (1 : ℕ) (List.ofFn d)).symm

/-- Denominator-cleared $q$-Pochhammer identity: `[r; d]_q * ∏ i, (q; q)_{d i} = (q; q)_r`. -/
theorem qMultinomial_mul_prod_qPochhammer {A : Type*} [CommRing A] (q : A) {m r : ℕ}
    {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    qMultinomial q r d * ∏ i : Fin m, qPochhammer q q (d i) = qPochhammer q q r := by
  simp only [qPochhammer_self_eq_one_sub_pow_mul_qFactorial, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hd]
  rw [← mul_left_comm, qMultinomial_mul_prod_qFactorial q hd]

/-- Exact $q$-Pochhammer fraction representation of `qMultinomial` over a field. -/
theorem qMultinomial_eq_qPochhammer_div {K : Type*} [Field K] {q : K} {m r : ℕ} {d : Fin m → ℕ}
    (hd : ∑ i : Fin m, d i = r) (hq : qPochhammer q q r ≠ 0) :
    qMultinomial q r d = qPochhammer q q r / ∏ i : Fin m, qPochhammer q q (d i) := by
  have hden : (∏ i : Fin m, qPochhammer q q (d i)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ hzero ↦ hq ?_
    have hle : d i ≤ r := hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := qPochhammer_dvd_of_le q q hle; rw [hc, hzero, zero_mul]
  exact eq_div_of_mul_eq hden (qMultinomial_mul_prod_qPochhammer q hd)

/-- Generic-`q` specialization of `qMultinomial_eq_qPochhammer_div` to base `q^2`. -/
theorem qMultinomial_sq_eq_qPochhammer_div_of_isQGeneric {K : Type*} [Field K] {q : Kˣ}
    (hq : IsQGeneric q) {m r : ℕ} {d : Fin m → ℕ} (hd : ∑ i : Fin m, d i = r) :
    qMultinomial ((q : K) ^ 2) r d =
      qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) r /
        ∏ i : Fin m, qPochhammer ((q : K) ^ 2) ((q : K) ^ 2) (d i) :=
  qMultinomial_eq_qPochhammer_div hd (qPochhammer_sq_ne_zero_of_isQGeneric hq r)

end QMultinomialCoeffs

/-! ### Degree-`r` Dimension Vectors and Ordered Monomial Products -/

section OrderedMonomials

private lemma sum_init_eq_sub {m r : ℕ} {d : Fin (m + 1) → ℕ} (hd : ∑ i : Fin (m + 1), d i = r) :
    d (Fin.last m) ≤ r ∧ ∑ i : Fin m, Fin.init d i = r - d (Fin.last m) := by
  rw [Fin.sum_univ_castSucc] at hd
  change (∑ i : Fin m, Fin.init d i) + d (Fin.last m) = r at hd; omega

/-- The finite set of dimension vectors `d : Fin m → ℕ` with total degree `∑ i, d i = r`. -/
def degVectors (m r : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (r + 1)).filter fun d ↦ ∑ i : Fin m, d i = r
lemma degVectors_def (m r : ℕ) :
    degVectors m r = (Fintype.piFinset fun _ : Fin m ↦ Finset.range (r + 1)).filter
      fun d ↦ ∑ i : Fin m, d i = r := by rfl
@[simp] lemma mem_degVectors {m r : ℕ} {d : Fin m → ℕ} :
    d ∈ degVectors m r ↔ ∑ i : Fin m, d i = r := by
  rw [degVectors_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun hd ↦ ⟨fun i ↦ ?_, hd⟩⟩
  rw [Finset.mem_range]
  have hle : d i ≤ r := hd ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- Inductive decomposition of sums over `degVectors (m + 1) r` by `k = d (Fin.last m)`. -/
theorem sum_degVectors_succ {M : Type*} [AddCommMonoid M] (m r : ℕ) (f : (Fin (m + 1) → ℕ) → M) :
    ∑ d ∈ degVectors (m + 1) r, f d =
      ∑ k ∈ Finset.range (r + 1), ∑ d' ∈ degVectors m (r - k), f (Fin.snoc d' k) := by
  rw [← Finset.sum_sigma (Finset.range (r + 1)) (fun k ↦ degVectors m (r - k))
    (fun p ↦ f (Fin.snoc p.2 p.1))]
  refine (Finset.sum_bij (fun p _ ↦ Fin.snoc p.2 p.1) ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range, mem_degVectors] at hp ⊢
    rw [Fin.sum_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; omega
  · intro p₁ _ p₂ _ h
    have h1 : p₁.1 = p₂.1 := by simpa using congrFun h (Fin.last m)
    have h2 : p₁.2 = p₂.2 := by simpa using congrArg Fin.init h
    cases p₁; cases p₂; cases h1; cases h2; rfl
  · intro d hd
    rw [mem_degVectors] at hd; obtain ⟨hle, hd'⟩ := sum_init_eq_sub hd
    refine ⟨⟨d (Fin.last m), Fin.init d⟩, ?_, Fin.snoc_init_self d⟩
    simp only [Finset.mem_sigma, Finset.mem_range, mem_degVectors]; exact ⟨by omega, hd'⟩
  · intro _ _; rfl

/-- Ordered monomial product `Z 0 ^ d 0 * ⋯ * Z (m - 1) ^ d (m - 1)` in a monoid `A`. -/
def orderedMonomial {A : Type*} [Monoid A] {m : ℕ} (Z : Fin m → A) (d : Fin m → ℕ) : A :=
  ((List.finRange m).map fun i ↦ Z i ^ d i).prod
lemma orderedMonomial_def {A : Type*} [Monoid A] {m : ℕ} (Z : Fin m → A) (d : Fin m → ℕ) :
    orderedMonomial Z d = ((List.finRange m).map fun i ↦ Z i ^ d i).prod := by rfl
@[simp] lemma orderedMonomial_zero {A : Type*} [Monoid A] (Z : Fin 0 → A) (d : Fin 0 → ℕ) :
    orderedMonomial Z d = 1 := by rfl

private lemma list_finRange_succ_last (m : ℕ) :
    List.finRange (m + 1) = (List.finRange m).map Fin.castSucc ++ [Fin.last m] := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  by_cases him : i < m
  · rw [List.getElem_append_left (by simpa)]; simp
  · have hi_eq : i = m := by simp at hi₁; omega
    subst hi_eq; rw [List.getElem_append_right (by simp)]; simp [Fin.last]

lemma orderedMonomial_succ {A : Type*} [Monoid A] {m : ℕ} (Z : Fin (m + 1) → A)
    (d : Fin (m + 1) → ℕ) :
    orderedMonomial Z d =
      orderedMonomial (Fin.init Z) (Fin.init d) * Z (Fin.last m) ^ d (Fin.last m) := by
  rw [orderedMonomial_def, orderedMonomial_def, list_finRange_succ_last, List.map_append,
    List.prod_append, List.map_map]; simp [Function.comp_def, Fin.init]
@[simp] lemma orderedMonomial_snoc {A : Type*} [Monoid A] {m : ℕ} (Z : Fin (m + 1) → A)
    (d' : Fin m → ℕ) (k : ℕ) :
    orderedMonomial Z (Fin.snoc d' k) = orderedMonomial (Fin.init Z) d' * Z (Fin.last m) ^ k := by
  simp [orderedMonomial_succ]
lemma orderedMonomial_eq_prod {A : Type*} [CommMonoid A] {m : ℕ} (Z : Fin m → A) (d : Fin m → ℕ) :
    orderedMonomial Z d = ∏ i : Fin m, Z i ^ d i := by
  induction m with
  | zero => simp
  | succ m ih => rw [orderedMonomial_succ, Fin.prod_univ_castSucc, ih]; rfl

end OrderedMonomials

/-! ### Toric Brane Matrix, $q$-Commuting Families, and Noncommutative $q$-Multinomial Theorem -/

section ToricBraneMatrix
variable {R : Type*} [Monoid R]

/-- The multiplicatively antisymmetric parameter matrix `q^{2 \mathrm{sgn}(j - i)}`. -/
def toricBraneMatrix (q : Rˣ) (m : ℕ) : Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j ↦
    if i < j then (q : R) ^ 2 else if j < i then ((q⁻¹ : Rˣ) : R) ^ 2 else 1
lemma toricBraneMatrix_def (q : Rˣ) (m : ℕ) :
    toricBraneMatrix q m = Matrix.of fun i j ↦
      if i < j then (q : R) ^ 2 else if j < i then ((q⁻¹ : Rˣ) : R) ^ 2 else 1 := by rfl
lemma toricBraneMatrix_apply (q : Rˣ) (m : ℕ) (i j : Fin m) :
    toricBraneMatrix q m i j =
      if i < j then (q : R) ^ 2 else if j < i then ((q⁻¹ : Rˣ) : R) ^ 2 else 1 := by rfl
lemma toricBraneMatrix_of_lt (q : Rˣ) {m : ℕ} {i j : Fin m} (h : i < j) :
    toricBraneMatrix q m i j = (q : R) ^ 2 := by simp [toricBraneMatrix_apply, h]
lemma toricBraneMatrix_of_gt (q : Rˣ) {m : ℕ} {i j : Fin m} (h : j < i) :
    toricBraneMatrix q m i j = ((q⁻¹ : Rˣ) : R) ^ 2 := by
  simp [toricBraneMatrix_apply, h, not_lt.mpr h.le]
@[simp] lemma toricBraneMatrix_diag (q : Rˣ) {m : ℕ} (i : Fin m) :
    toricBraneMatrix q m i i = 1 := by simp [toricBraneMatrix_apply]

/-- `toricBraneMatrix q m` is multiplicatively antisymmetric. -/
theorem toricBraneMatrix_isMultAntisymmetric (q : Rˣ) (m : ℕ) :
    (toricBraneMatrix q m).IsMultAntisymmetric := by
  refine ⟨fun i ↦ toricBraneMatrix_diag q i, fun i j ↦ ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [toricBraneMatrix_of_lt q hij, toricBraneMatrix_of_gt q hij]; simp [sq, mul_assoc]
  · simp
  · rw [toricBraneMatrix_of_gt q hji, toricBraneMatrix_of_lt q hji]; simp [sq, mul_assoc]

end ToricBraneMatrix

section ToricBraneMultinomial
variable {K A : Type*} [CommSemiring K] [Semiring A] [Algebra K A]

/-- A family `Z : Fin m → A` in a `K`-algebra `A` is a toric brane family with parameter `q : K`
if `Z j * Z i = q^2 • (Z i * Z j)` for all `i < j`. -/
def IsToricBraneFamily {m : ℕ} (q : K) (Z : Fin m → A) : Prop :=
  ∀ i j : Fin m, i < j → Z j * Z i = (q ^ 2) • (Z i * Z j)
lemma isToricBraneFamily_iff {m : ℕ} (q : K) (Z : Fin m → A) :
    IsToricBraneFamily q Z ↔ ∀ i j : Fin m, i < j → Z j * Z i = (q ^ 2) • (Z i * Z j) := Iff.rfl
lemma IsToricBraneFamily.init {m : ℕ} {q : K} {Z : Fin (m + 1) → A}
    (hZ : IsToricBraneFamily q Z) : IsToricBraneFamily q (Fin.init Z) :=
  fun i j hij ↦ hZ (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij)
lemma IsToricBraneFamily.last_mul_sum_init {m : ℕ} {q : K} {Z : Fin (m + 1) → A}
    (hZ : IsToricBraneFamily q Z) :
    Z (Fin.last m) * (∑ i : Fin m, Fin.init Z i) =
      (q ^ 2) • ((∑ i : Fin m, Fin.init Z i) * Z (Fin.last m)) := by
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ hZ (Fin.castSucc i) (Fin.last m) (Fin.castSucc_lt_last i)

/-- The degree-`r` toric brane operator
`∑_{|d| = r} [r; d]_{q^2} • Z_0^{d_0} ⋯ Z_{m-1}^{d_{m-1}}`. -/
def toricBraneOp {m : ℕ} (q : K) (Z : Fin m → A) (r : ℕ) : A :=
  ∑ d ∈ degVectors m r, qMultinomial (q ^ 2) r d • orderedMonomial Z d
lemma toricBraneOp_def {m : ℕ} (q : K) (Z : Fin m → A) (r : ℕ) :
    toricBraneOp q Z r =
      ∑ d ∈ degVectors m r, qMultinomial (q ^ 2) r d • orderedMonomial Z d := by rfl

/-- General noncommutative $q$-multinomial theorem for any `t`-commuting family `Z : Fin m → A`
(`Z j * Z i = t • (Z i * Z j)` for `i < j`), proved by induction on `m`. -/
theorem sum_pow_eq_sum_qMultinomial_of_qCommute {m : ℕ} {t : K} {Z : Fin m → A}
    (hZ : ∀ i j : Fin m, i < j → Z j * Z i = t • (Z i * Z j)) (r : ℕ) :
    (∑ i : Fin m, Z i) ^ r =
      ∑ d ∈ degVectors m r, qMultinomial t r d • orderedMonomial Z d := by
  induction m generalizing r with
  | zero =>
    cases r with
    | zero =>
      have hdeg : degVectors 0 0 = {0} := by ext d; simp [Subsingleton.elim d 0]
      simp [hdeg]
    | succ r =>
      have hdeg : degVectors 0 (r + 1) = ∅ := by ext d; simp
      simp [hdeg]
  | succ m ih =>
    let W : A := ∑ i : Fin m, Fin.init Z i
    let z : A := Z (Fin.last m)
    have hcomm : z * W = t • (W * z) := by
      dsimp only [W, z]; rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        hZ (Fin.castSucc i) (Fin.last m) (Fin.castSucc_lt_last i)
    have hinit : ∀ i j : Fin m, i < j → Fin.init Z j * Fin.init Z i =
        t • (Fin.init Z i * Fin.init Z j) :=
      fun i j hij ↦ hZ (Fin.castSucc i) (Fin.castSucc j) (Fin.castSucc_lt_castSucc_iff.mpr hij)
    rw [Fin.sum_univ_castSucc Z, show ∑ i : Fin m, Z (Fin.castSucc i) = W from rfl,
      add_pow_of_qCommute hcomm r,
      ← Finset.sum_range_reflect (fun j ↦ _root_.qBinom t r j • (W ^ j * z ^ (r - j))) (r + 1),
      sum_degVectors_succ]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    rw [show r + 1 - 1 - k = r - k by omega, show r - (r - k) = k by omega,
      qBinom_eq_qAnalogueQBinom, qBinom_sub_self t hkr, ih hinit (r - k),
      Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [smul_mul_assoc, smul_smul, mul_comm (QAnalogue.qBinom t r k),
      ← qMultinomial_snoc, ← orderedMonomial_snoc]

/-- Noncommutative $q$-multinomial theorem for a toric brane family:
`(∑ i, Z i)^r = ∑_{|d| = r} [r; d]_{q^2} • Z_0^{d_0} ⋯ Z_{m-1}^{d_{m-1}}`. -/
theorem sum_pow_eq_sum_qMultinomial_mul_prod {m : ℕ} {q : K} {Z : Fin m → A}
    (hZ : IsToricBraneFamily q Z) (r : ℕ) :
    (∑ i : Fin m, Z i) ^ r =
      ∑ d ∈ degVectors m r, qMultinomial (q ^ 2) r d • orderedMonomial Z d :=
  sum_pow_eq_sum_qMultinomial_of_qCommute hZ r

/-- Power identity `toricBraneOp q Z r = (∑ i, Z i)^r` for a toric brane family. -/
theorem toricBraneOp_eq_sum_pow {m : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z)
    (r : ℕ) : toricBraneOp q Z r = (∑ i : Fin m, Z i) ^ r :=
  (sum_pow_eq_sum_qMultinomial_mul_prod hZ r).symm

/-- Multiplicative step recursion for `toricBraneOp` on a toric brane family. -/
theorem toricBraneOp_succ {m : ℕ} {q : K} {Z : Fin m → A} (hZ : IsToricBraneFamily q Z) (r : ℕ) :
    toricBraneOp q Z (r + 1) = (∑ i : Fin m, Z i) * toricBraneOp q Z r := by
  rw [toricBraneOp_eq_sum_pow hZ (r + 1), toricBraneOp_eq_sum_pow hZ r, pow_succ']

/-- Explicit `m = 2, r = 2` expansion for any two-variable toric brane family. -/
theorem toricBrane_two_vars_sq {q : K} {Z : Fin 2 → A} (hZ : IsToricBraneFamily q Z) :
    (Z 0 + Z 1) ^ 2 = Z 0 ^ 2 + (1 + q ^ 2) • (Z 0 * Z 1) + Z 1 ^ 2 := by
  have h10 : Z 1 * Z 0 = (q ^ 2) • (Z 0 * Z 1) := hZ 0 1 (by decide)
  calc
    (Z 0 + Z 1) ^ 2 = (Z 0 + Z 1) * (Z 0 + Z 1) := sq _
    _ = Z 0 * Z 0 + (Z 0 * Z 1 + Z 1 * Z 0) + Z 1 * Z 1 := by simp only [mul_add, add_mul]; ac_rfl
    _ = Z 0 ^ 2 + (1 + q ^ 2) • (Z 0 * Z 1) + Z 1 ^ 2 := by
      rw [h10, add_smul, one_smul, ← sq (Z 0), ← sq (Z 1)]

end ToricBraneMultinomial

/-! ### Quantum Affine Space Instantiation and Non-Vacuity Witnesses -/

section QuantumAffineSpaceInstantiation
open QuantumAffineSpace
variable {R : Type*} [CommSemiring R]

/-- Generators of `QuantumAffineSpace (toricBraneMatrix q m)` form a toric brane family. -/
theorem isToricBraneFamily_quantumAffineSpace_gen (q : Rˣ) (m : ℕ) :
    IsToricBraneFamily (q : R) (gen (q := toricBraneMatrix q m)) := by
  intro i j h; rw [gen_mul_gen_of_lt h, toricBraneMatrix_of_lt q h]

lemma orderedMonomial_quantumAffineSpace_gen {m : ℕ} (Q : Matrix (Fin m) (Fin m) R)
    (d : Fin m → ℕ) : orderedMonomial (gen (q := Q)) d = basis d :=
  (basis_eq_list_prod d).symm

/-- Noncommutative $q$-multinomial expansion in `QuantumAffineSpace (toricBraneMatrix q m)`. -/
theorem toricBrane_quantumAffineSpace_sum_pow (q : Rˣ) (m r : ℕ) :
    (∑ i : Fin m, (gen i : QuantumAffineSpace (toricBraneMatrix q m))) ^ r =
      ∑ d ∈ degVectors m r, qMultinomial ((q : R) ^ 2) r d •
        (basis d : QuantumAffineSpace (toricBraneMatrix q m)) := by
  rw [sum_pow_eq_sum_qMultinomial_mul_prod (isToricBraneFamily_quantumAffineSpace_gen q m) r]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [orderedMonomial_quantumAffineSpace_gen]

/-- Exact PBW coefficient extraction: the `d`-coefficient of `(∑ i, gen i)^r` equals
`qMultinomial (q^2) r d` for every `d : Fin m → ℕ`. -/
theorem toricBrane_quantumAffineSpace_coeff_sum_pow (q : Rˣ) (m r : ℕ) (d : Fin m → ℕ) :
    coeff d ((∑ i : Fin m, (gen i : QuantumAffineSpace (toricBraneMatrix q m))) ^ r) =
      qMultinomial ((q : R) ^ 2) r d := by
  classical
  rw [toricBrane_quantumAffineSpace_sum_pow, map_sum]
  simp only [map_smul, smul_eq_mul, coeff_basis, mul_ite, mul_one, mul_zero]
  by_cases hd : d ∈ degVectors m r
  · rw [Finset.sum_eq_single d (fun b _ hbd ↦ by simp [hbd]) (fun h ↦ absurd hd h)]; simp
  · rw [Finset.sum_eq_zero fun b hb ↦ by simp [show b ≠ d from fun h ↦ hd (h ▸ hb)]]
    rw [mem_degVectors] at hd; exact (qMultinomial_eq_zero_of_sum_ne ((q : R) ^ 2) hd).symm

/-- Explicit `m = 2, r = 2` expansion on `QuantumAffineSpace (toricBraneMatrix q 2)`. -/
theorem toricBrane_quantumAffineSpace_two_vars_sq (q : Rˣ) :
    ((gen (q := toricBraneMatrix q 2) (0 : Fin 2)) + gen 1) ^ 2 =
      gen 0 ^ 2 + (1 + (q : R) ^ 2) • (gen 0 * gen 1) + gen 1 ^ 2 :=
  toricBrane_two_vars_sq (isToricBraneFamily_quantumAffineSpace_gen q 2)

/-- Non-vacuity and noncommutativity witness on `QuantumAffineSpace (toricBraneMatrix q 2)` over
`ℚ` at `q = 2`: `gen 1 * gen 0 ≠ gen 0 * gen 1` and `coeff ![1, 1] ((gen 0 + gen 1)^2) = 5`. -/
theorem toricBrane_witness_rat :
    let q : ℚˣ := Units.mk0 2 (by norm_num)
    (gen (q := toricBraneMatrix q 2) (1 : Fin 2)) * gen 0 ≠ gen 0 * gen 1 ∧
    coeff ![1, 1] (((gen (q := toricBraneMatrix q 2) (0 : Fin 2)) + gen 1) ^ 2) = 5 ∧
    qMultinomial ((q : ℚ) ^ 2) 2 ![1, 1] = 5 := by
  intro q
  have hmult : qMultinomial ((q : ℚ) ^ 2) 2 ![1, 1] = 5 := by
    rw [qMultinomial_two_vars]
    norm_num [show (q : ℚ) = 2 from rfl, QAnalogue.qBinom_one_right, QAnalogue.qInt_def]
  refine ⟨fun heq ↦ ?_, ?_, hmult⟩
  · have hc := congrArg (coeff (Pi.single (0 : Fin 2) 1 + Pi.single 1 1)) heq
    rw [coeff_gen_mul_gen_of_lt (by decide : (0 : Fin 2) < 1) (by decide : (0 : Fin 2) ≤ 1),
      coeff_gen_mul_gen_of_le (by decide : (0 : Fin 2) ≤ 1) (by decide : (0 : Fin 2) ≤ 1)] at hc
    simp only [and_self, ↓reduceIte] at hc
    rw [toricBraneMatrix_of_lt _ (by decide : (0 : Fin 2) < 1)] at hc
    norm_num [show (Units.mk0 (2 : ℚ) (by norm_num) : ℚ) = 2 from rfl] at hc
  · rw [← Fin.sum_univ_two (gen (q := toricBraneMatrix q 2)),
      toricBrane_quantumAffineSpace_coeff_sum_pow, hmult]

end QuantumAffineSpaceInstantiation

end Papers.arxiv_2108_12645
