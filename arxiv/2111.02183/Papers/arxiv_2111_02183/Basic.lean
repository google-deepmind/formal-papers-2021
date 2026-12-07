module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Rafael M. Antalan, Jerwin G. De Leon,
   Regine P. Dominguez, "On $k$-dprime Divisor Function Graph", arXiv:2111.02183,
   https://arxiv.org/abs/2111.02183. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.NumberTheory.ArithmeticFunction.UnitaryConvolution
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Data.Nat.Choose.Sum

/-!
# $k$-dprime Divisor Function Graphs: Definition, Order, and Vertex Degrees

This module formalizes (under standard Lean axioms) the foundational definitions, graph
isomorphisms, order formula, and vertex-degree formulas for the $k$-dprime divisor function graph
$G_{D(n)}$ (denoted $\Gamma_k$), following compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`)
Section 2.

## Main declarations

- `Papers.arxiv_2111_02183.divisorFunctionGraph`: the divisor function graph $G_{D(n)}$ on
  `↥n.divisors` with two distinct divisors adjacent when one divides the other.
- `Papers.arxiv_2111_02183.IsKDPrime`: predicate characterizing integers $n \ge 1$ that are
  products of $k$ distinct primes (`n ≠ 0 ∧ Squarefree n ∧ ω n = k`), together with prime-product
  equivalences and concrete witnesses for $k = 0, 1, 2, 3, 4, 5$.
- `Papers.arxiv_2111_02183.subsetComparabilityGraph`,
  `Papers.arxiv_2111_02183.divisorFunctionGraphIsoPowerset`,
  `Papers.arxiv_2111_02183.divisorFunctionGraphIsoFinPowerset`,
  `Papers.arxiv_2111_02183.divisorFunctionGraphIsoOfIsKDPrime`: graph isomorphisms identifying
  $G_{D(n)}$ for $k$-dprime $n$ with the subset comparability graph on
  $\mathcal{P}(\mathrm{Fin}\, k)$ and with $G_{D(n')}$ for any other $k$-dprime $n'$.
- `Papers.arxiv_2111_02183.card_divisors_of_isKDPrime`: order formula $|V(\Gamma_k)| = 2^k$.
- `Papers.arxiv_2111_02183.card_divisors_cardDistinctFactors_eq_choose`: layer counts
  $|\{u \in V(\Gamma_k) : \omega(u) = j\}| = \binom{k}{j}$.
- `Papers.arxiv_2111_02183.degree_divisorFunctionGraph_eq`,
  `Papers.arxiv_2111_02183.degree_divisorFunctionGraph_of_isKDPrime`: exact vertex degree
  formulas for $G_{D(n)}$ when $n$ is $k$-dprime.
- Concrete order, degree-count, and sorted degree-sequence evaluations for $k = 3, 4, 5$.

## Source correspondence

Corresponds to compiled `CLSUResearch.tex` (`arXiv:2111.02183v2`), Section 2 (lines 192–278):
- Definition (lines 196–199): `divisorFunctionGraph`, `IsKDPrime`,
  `isKDPrime_iff_exists_fin_primes`, `isKDPrime_iff_exists_finset_primes`.
- Example (``, lines 201–221) and Remarks (lines 234–236, 271–273):
  order, degree-count, and sorted degree-sequence theorems for $k = 3, 4, 5$ and witnesses
  $n = 30, 210, 2310$.
- Theorem (``, lines 225–228): `card_divisors_of_isKDPrime`,
  `card_divisors_eq_two_pow_of_isKDPrime`.
- Theorem (``, lines 238–251): `card_divisors_dvd_of_mem_divisors`,
  `card_divisors_dvd_by_and_cardDistinctFactors`, `card_divisors_dvd_by`,
  `degree_divisorFunctionGraph_eq`, `degree_divisorFunctionGraph_of_isKDPrime`.
- Remark (``, lines 275–278): `card_divisors_cardDistinctFactors_eq_choose`.

## Formalization Notes

None for the definitions, order, layer counts, and degree formulas in Section 2 (lines 192–278).
Note that the $0$-dprime case ($k = 0$, $n = 1$) is used in the source edge recurrence base case
and holds uniformly here, with $2^0 + 2^{0 - 0} - 2 = 2^0 - 1 = 0$.
-/

public section

namespace Papers.arxiv_2111_02183

open Finset
open scoped ArithmeticFunction.omega Finset

/-! ### 1. Divisor Function Graph -/

section DivisorFunctionGraph

/-- The **divisor function graph** $G_{D(n)}$ on `↥n.divisors`, in which distinct divisors
$u \neq v$ are adjacent if and only if $u \mid v$ or $v \mid u$. -/
def divisorFunctionGraph (n : ℕ) : SimpleGraph ↥n.divisors where
  Adj u v := u ≠ v ∧ (u.1 ∣ v.1 ∨ v.1 ∣ u.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolded adjacency characterization of `divisorFunctionGraph`. -/
@[simp, grind =]
theorem divisorFunctionGraph_adj (n : ℕ) (u v : ↥n.divisors) :
    (divisorFunctionGraph n).Adj u v ↔ u ≠ v ∧ (u.1 ∣ v.1 ∨ v.1 ∣ u.1) :=
  Iff.rfl

/-- Decidability of adjacency in `divisorFunctionGraph n`. -/
instance instDecidableRelDivisorFunctionGraphAdj (n : ℕ) :
    DecidableRel (divisorFunctionGraph n).Adj :=
  fun u v ↦ decidable_of_iff (u ≠ v ∧ (u.1 ∣ v.1 ∨ v.1 ∣ u.1))
    (divisorFunctionGraph_adj n u v).symm

end DivisorFunctionGraph

/-! ### 2. The $k$-dprime Predicate -/

section IsKDPrime

/-- An integer $n$ is **$k$-dprime** if $n \neq 0$, $n$ is squarefree, and $n$ has exactly $k$
distinct prime factors ($\omega(n) = k$), equivalently $n$ is a product of $k$ distinct primes. -/
def IsKDPrime (k n : ℕ) : Prop :=
  n ≠ 0 ∧ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k

/-- Unfolded characterization of `IsKDPrime`. -/
theorem isKDPrime_def (k n : ℕ) :
    IsKDPrime k n ↔ n ≠ 0 ∧ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k :=
  Iff.rfl

/-- Characterization of `IsKDPrime k n` as `simp` normal form. -/
@[simp, grind =]
theorem isKDPrime_iff (k n : ℕ) :
    IsKDPrime k n ↔ n ≠ 0 ∧ Squarefree n ∧ ArithmeticFunction.cardDistinctFactors n = k :=
  Iff.rfl

/-- A $k$-dprime integer is nonzero. -/
theorem IsKDPrime.ne_zero {k n : ℕ} (h : IsKDPrime k n) : n ≠ 0 := h.1

/-- A $k$-dprime integer is positive. -/
theorem IsKDPrime.pos {k n : ℕ} (h : IsKDPrime k n) : 0 < n := Nat.pos_of_ne_zero h.1

/-- A $k$-dprime integer is squarefree. -/
theorem IsKDPrime.squarefree {k n : ℕ} (h : IsKDPrime k n) : Squarefree n := h.2.1

/-- A $k$-dprime integer has exactly $k$ distinct prime factors. -/
theorem IsKDPrime.cardDistinctFactors_eq {k n : ℕ} (h : IsKDPrime k n) : ω n = k := h.2.2

/-- A $k$-dprime integer has exactly $k$ prime factors in `n.primeFactors`. -/
theorem IsKDPrime.card_primeFactors_eq {k n : ℕ} (h : IsKDPrime k n) :
    n.primeFactors.card = k := by
  rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, h.cardDistinctFactors_eq]

/-- A $k$-dprime integer equals the product of its prime factors. -/
theorem IsKDPrime.prod_primeFactors {k n : ℕ} (h : IsKDPrime k n) :
    ∏ p ∈ n.primeFactors, p = n :=
  Nat.prod_primeFactors_of_squarefree h.squarefree

/-- An integer $n$ is $k$-dprime iff it is the product of a finite set of $k$ primes. -/
theorem isKDPrime_iff_exists_finset_primes (k n : ℕ) :
    IsKDPrime k n ↔ ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card = k ∧ n = ∏ p ∈ P, p := by
  refine ⟨fun h ↦ ⟨n.primeFactors, fun _ hp ↦ Nat.prime_of_mem_primeFactors hp,
    h.card_primeFactors_eq, h.prod_primeFactors.symm⟩, ?_⟩
  rintro ⟨P, hP, hcard, rfl⟩
  have hne : ∏ p ∈ P, p ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp ↦ (hP p hp).ne_zero
  have hsq : Squarefree (∏ p ∈ P, p) := by
    rw [← Nat.primeFactors_prod hP]
    exact Nat.squarefree_prod_primeFactors _
  refine ⟨hne, hsq, ?_⟩
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.primeFactors_prod hP, hcard]

/-- An integer $n$ is $k$-dprime iff there exists an injective family of $k$ primes whose
product is $n$. -/
theorem isKDPrime_iff_exists_fin_primes (k n : ℕ) :
    IsKDPrime k n ↔
      ∃ p : Fin k → ℕ, Function.Injective p ∧ (∀ i, (p i).Prime) ∧ n = ∏ i, p i := by
  rw [isKDPrime_iff_exists_finset_primes]
  constructor
  · rintro ⟨P, hP, hcard, rfl⟩
    let e := (P.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (e i).1, Subtype.coe_injective.comp e.injective, fun i ↦ hP _ (e i).2, ?_⟩
    rw [← Finset.prod_attach P (fun x ↦ x)]
    exact (Fintype.prod_equiv e (fun i ↦ (e i).1) (fun x ↦ x.1) fun _ ↦ rfl).symm
  · rintro ⟨p, hinj, hp, rfl⟩
    refine ⟨Finset.univ.image p, fun q hq ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨i, _, rfl⟩
      exact hp i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.prod_image fun i _ j _ h ↦ hinj h]

/-- Multiplying a $k$-dprime $n$ by a prime $p \nmid n$ yields a $(k + 1)$-dprime integer. -/
theorem isKDPrime_mul_prime {k n p : ℕ} (h : IsKDPrime k n) (hp : p.Prime) (hndvd : ¬ p ∣ n) :
    IsKDPrime (k + 1) (n * p) := by
  have hcop : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  refine ⟨mul_ne_zero h.ne_zero hp.ne_zero,
    (Nat.squarefree_mul hcop).mpr ⟨h.squarefree, hp.squarefree⟩, ?_⟩
  rw [ArithmeticFunction.cardDistinctFactors_mul hcop, h.cardDistinctFactors_eq,
    ArithmeticFunction.cardDistinctFactors_apply_prime hp]

/-- Concrete witness: $1$ is $0$-dprime. -/
theorem isKDPrime_zero_one : IsKDPrime 0 1 :=
  ⟨one_ne_zero, squarefree_one, ArithmeticFunction.cardDistinctFactors_one⟩

/-- Concrete witness: $2$ is $1$-dprime. -/
theorem isKDPrime_one_two : IsKDPrime 1 2 := by
  simpa using isKDPrime_mul_prime isKDPrime_zero_one Nat.prime_two (by decide)

/-- Concrete witness: $6 = 2 \cdot 3$ is $2$-dprime. -/
theorem isKDPrime_two_six : IsKDPrime 2 6 := by
  simpa using isKDPrime_mul_prime isKDPrime_one_two Nat.prime_three (by decide)

/-- Concrete witness: $30 = 2 \cdot 3 \cdot 5$ is $3$-dprime. -/
theorem isKDPrime_three_thirty : IsKDPrime 3 30 := by
  simpa using isKDPrime_mul_prime isKDPrime_two_six (p := 5) (by decide) (by decide)

/-- Concrete witness: $210 = 2 \cdot 3 \cdot 5 \cdot 7$ is $4$-dprime. -/
theorem isKDPrime_four_210 : IsKDPrime 4 210 := by
  simpa using isKDPrime_mul_prime isKDPrime_three_thirty (p := 7) (by decide) (by decide)

/-- Concrete witness: $2310 = 2 \cdot 3 \cdot 5 \cdot 7 \cdot 11$ is $5$-dprime. -/
theorem isKDPrime_five_2310 : IsKDPrime 5 2310 := by
  simpa using isKDPrime_mul_prime isKDPrime_four_210 (p := 11) (by decide) (by decide)

end IsKDPrime

/-! ### 3. Boolean Subset Comparability Graph and Isomorphisms -/

section SubsetComparability

/-- The **subset comparability graph** on `↥S.powerset`, in which distinct subsets $A \neq B$ are
adjacent if and only if $A \subseteq B$ or $B \subseteq A$. -/
def subsetComparabilityGraph {α : Type*} (S : Finset α) : SimpleGraph ↥S.powerset where
  Adj A B := A ≠ B ∧ (A.1 ⊆ B.1 ∨ B.1 ⊆ A.1)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Unfolded adjacency characterization of `subsetComparabilityGraph`. -/
@[simp, grind =]
theorem subsetComparabilityGraph_adj {α : Type*} (S : Finset α) (A B : ↥S.powerset) :
    (subsetComparabilityGraph S).Adj A B ↔ A ≠ B ∧ (A.1 ⊆ B.1 ∨ B.1 ⊆ A.1) :=
  Iff.rfl

/-- Decidability of adjacency in `subsetComparabilityGraph S`. -/
instance instDecidableRelSubsetComparabilityGraphAdj {α : Type*} [DecidableEq α] (S : Finset α) :
    DecidableRel (subsetComparabilityGraph S).Adj :=
  fun A B ↦ decidable_of_iff (A ≠ B ∧ (A.1 ⊆ B.1 ∨ B.1 ⊆ A.1))
    (subsetComparabilityGraph_adj S A B).symm

/-- For divisors $u, v$ of a nonzero squarefree integer $n$, divisibility $u \mid v$ is equivalent
to prime-factor inclusion $u.\mathrm{primeFactors} \subseteq v.\mathrm{primeFactors}$. -/
theorem dvd_iff_primeFactors_subset_of_squarefree {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    {u v : ℕ} (hu : u ∈ n.divisors) (hv : v ∈ n.divisors) :
    u ∣ v ↔ u.primeFactors ⊆ v.primeFactors := by
  have hunit := (Nat.unitaryDivisors_eq_divisors_iff_squarefree hn).mpr hsq
  have hu_ex : TauCeti.Nat.IsExactDivisor u n :=
    (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp (hunit ▸ hu)
  have hv_ex : TauCeti.Nat.IsExactDivisor v n :=
    (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp (hunit ▸ hv)
  exact hu_ex.dvd_iff_primeFactors_subset hv_ex

private def divisorsEquivUnitaryDivisors {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    ↥n.divisors ≃ ↥n.unitaryDivisors :=
  Equiv.subtypeEquivRight fun _ ↦ by
    rw [(Nat.unitaryDivisors_eq_divisors_iff_squarefree hn).mpr hsq]

/-- Graph isomorphism between `divisorFunctionGraph n` (for nonzero squarefree $n$) and the
Boolean subset comparability graph `subsetComparabilityGraph n.primeFactors`, sending $u$ to
`u.primeFactors`. -/
def divisorFunctionGraphIsoPowerset {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n) :
    divisorFunctionGraph n ≃g subsetComparabilityGraph n.primeFactors where
  toEquiv := (divisorsEquivUnitaryDivisors hn hsq).trans
    (Nat.unitaryDivisorsEquivPowersetPrimeFactors hn)
  map_rel_iff' {u v} := by
    have hunit := (Nat.unitaryDivisors_eq_divisors_iff_squarefree hn).mpr hsq
    have hu_ex : TauCeti.Nat.IsExactDivisor u.1 n :=
      (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp (by rw [hunit]; exact u.2)
    have hv_ex : TauCeti.Nat.IsExactDivisor v.1 n :=
      (Nat.mem_unitaryDivisors_iff_isExactDivisor hn).mp (by rw [hunit]; exact v.2)
    have he_inj : Function.Injective
        ((divisorsEquivUnitaryDivisors hn hsq).trans
          (Nat.unitaryDivisorsEquivPowersetPrimeFactors hn)) :=
      Equiv.injective _
    have hcoe_u :
        (((Nat.unitaryDivisorsEquivPowersetPrimeFactors hn)
          (divisorsEquivUnitaryDivisors hn hsq u) : ↥n.primeFactors.powerset) : Finset ℕ) =
          u.1.primeFactors := by
      simp [divisorsEquivUnitaryDivisors]
    have hcoe_v :
        (((Nat.unitaryDivisorsEquivPowersetPrimeFactors hn)
          (divisorsEquivUnitaryDivisors hn hsq v) : ↥n.primeFactors.powerset) : Finset ℕ) =
          v.1.primeFactors := by
      simp [divisorsEquivUnitaryDivisors]
    rw [subsetComparabilityGraph_adj, divisorFunctionGraph_adj, he_inj.ne_iff,
      Equiv.trans_apply, Equiv.trans_apply, hcoe_u, hcoe_v,
      hu_ex.dvd_iff_primeFactors_subset hv_ex, hv_ex.dvd_iff_primeFactors_subset hu_ex]

/-- Forward map of `divisorFunctionGraphIsoPowerset` sends a divisor $u$ to `u.1.primeFactors`. -/
@[simp, grind =]
theorem coe_divisorFunctionGraphIsoPowerset_apply {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    (u : ↥n.divisors) :
    ((divisorFunctionGraphIsoPowerset hn hsq u : ↥n.primeFactors.powerset) : Finset ℕ) =
      u.1.primeFactors := by
  change (((Nat.unitaryDivisorsEquivPowersetPrimeFactors hn)
    (divisorsEquivUnitaryDivisors hn hsq u) : ↥n.primeFactors.powerset) : Finset ℕ) =
      u.1.primeFactors
  simp [divisorsEquivUnitaryDivisors]

/-- Inverse map of `divisorFunctionGraphIsoPowerset` sends a subset $S$ of `n.primeFactors` to the
product `∏ p ∈ S.1, p`. -/
@[simp, grind =]
theorem coe_divisorFunctionGraphIsoPowerset_symm_apply {n : ℕ} (hn : n ≠ 0) (hsq : Squarefree n)
    (S : ↥n.primeFactors.powerset) :
    ((divisorFunctionGraphIsoPowerset hn hsq).symm S : ℕ) = ∏ p ∈ S.1, p := by
  change (((Nat.unitaryDivisorsEquivPowersetPrimeFactors hn).symm S : ↥n.unitaryDivisors) : ℕ) =
    ∏ p ∈ S.1, p
  rw [Nat.coe_unitaryDivisorsEquivPowersetPrimeFactors_symm]
  have hsq_prod : Squarefree (TauCeti.Nat.prodPrimePow n S.1) :=
    hsq.squarefree_of_dvd (TauCeti.Nat.isExactDivisor_prodPrimePow.dvd)
  have hpf : (TauCeti.Nat.prodPrimePow n S.1).primeFactors = S.1 := by
    rw [TauCeti.Nat.primeFactors_prodPrimePow,
      Finset.inter_eq_left.mpr (Finset.mem_powerset.mp S.2)]
  rw [← Nat.prod_primeFactors_of_squarefree hsq_prod, hpf]

/-- `divisorFunctionGraphIsoPowerset` sends $\omega(u)$ to the subset cardinality. -/
theorem cardDistinctFactors_eq_card_divisorFunctionGraphIsoPowerset {n : ℕ} (hn : n ≠ 0)
    (hsq : Squarefree n) (u : ↥n.divisors) :
    ω u.1 = (divisorFunctionGraphIsoPowerset hn hsq u).1.card := by
  rw [coe_divisorFunctionGraphIsoPowerset_apply,
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

private def powersetSubsetMap {α β : Type*} {S : Finset α} {T : Finset β}
    (φ : ↥S → ↥T) (hφ : Function.Injective φ) (A : ↥S.powerset) : ↥T.powerset :=
  ⟨A.1.attach.map
    { toFun := fun (x : ↥A.1) ↦ (φ ⟨x.1, (Finset.mem_powerset.mp A.2) x.2⟩).1
      inj' := fun x y hxy ↦ Subtype.ext <|
        congrArg (Subtype.val : ↥S → α) <| hφ (Subtype.ext hxy) },
    Finset.mem_powerset.mpr fun y hy ↦ by
      rcases Finset.mem_map.mp hy with ⟨x, _, rfl⟩
      exact (φ _).2⟩

private lemma mem_powersetSubsetMap {α β : Type*} {S : Finset α} {T : Finset β}
    {φ : ↥S → ↥T} (hφ : Function.Injective φ) {A : ↥S.powerset} {y : β} :
    y ∈ (powersetSubsetMap φ hφ A).1 ↔
      ∃ x : ↥S, x.1 ∈ A.1 ∧ (φ x).1 = y := by
  simp only [powersetSubsetMap, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, (Finset.mem_powerset.mp A.2) ha, ha, h⟩,
    fun ⟨a, _, ha, h⟩ ↦ ⟨a, ha, h⟩⟩

private lemma card_powersetSubsetMap {α β : Type*} {S : Finset α} {T : Finset β}
    {φ : ↥S → ↥T} (hφ : Function.Injective φ) (A : ↥S.powerset) :
    (powersetSubsetMap φ hφ A).1.card = A.1.card := by
  simp [powersetSubsetMap]

private def subsetComparabilityGraphIsoOfEquiv {α β : Type*} {S : Finset α} {T : Finset β}
    (φ : ↥S ≃ ↥T) : subsetComparabilityGraph S ≃g subsetComparabilityGraph T where
  toFun := powersetSubsetMap φ φ.injective
  invFun := powersetSubsetMap φ.symm φ.symm.injective
  left_inv A := by
    apply Subtype.ext; ext a
    simp only [mem_powersetSubsetMap]
    constructor
    · rintro ⟨y, ⟨x, hxA, hxy⟩, hya⟩
      have hxy' : x = φ.symm y := (φ.symm_apply_eq.mpr (Subtype.ext hxy.symm)).symm
      rw [← hya, ← hxy']; exact hxA
    · intro ha
      refine ⟨φ ⟨a, (Finset.mem_powerset.mp A.2) ha⟩,
        ⟨⟨a, (Finset.mem_powerset.mp A.2) ha⟩, ha, rfl⟩, ?_⟩
      exact congrArg Subtype.val (φ.symm_apply_apply _)
  right_inv B := by
    apply Subtype.ext; ext b
    simp only [mem_powersetSubsetMap]
    constructor
    · rintro ⟨x, ⟨y, hyB, hyx⟩, hxb⟩
      have hyx' : y = φ x := (φ.symm_apply_eq.mp (Subtype.ext hyx))
      rw [← hxb, ← hyx']; exact hyB
    · intro hb
      refine ⟨φ.symm ⟨b, (Finset.mem_powerset.mp B.2) hb⟩,
        ⟨⟨b, (Finset.mem_powerset.mp B.2) hb⟩, hb, rfl⟩, ?_⟩
      exact congrArg Subtype.val (φ.apply_symm_apply _)
  map_rel_iff' {A B} := by
    have hsub : ∀ {X Y : ↥S.powerset},
        (powersetSubsetMap φ φ.injective X).1 ⊆ (powersetSubsetMap φ φ.injective Y).1 ↔
          X.1 ⊆ Y.1 := by
      intro X Y
      constructor
      · intro h x hx
        have hmem : (φ ⟨x, (Finset.mem_powerset.mp X.2) hx⟩).1 ∈
            (powersetSubsetMap φ φ.injective Y).1 :=
          h ((mem_powersetSubsetMap φ.injective).mpr ⟨⟨x, _⟩, hx, rfl⟩)
        rcases (mem_powersetSubsetMap φ.injective).mp hmem with ⟨x', hx', hxx'⟩
        have hxeq : x' = ⟨x, (Finset.mem_powerset.mp X.2) hx⟩ := φ.injective (Subtype.ext hxx')
        have hval : x = x'.1 := congrArg Subtype.val hxeq.symm
        rw [hval]; exact hx'
      · intro h y hy
        rcases (mem_powersetSubsetMap φ.injective).mp hy with ⟨x, hx, rfl⟩
        exact (mem_powersetSubsetMap φ.injective).mpr ⟨x, h hx, rfl⟩
    have hinj : Function.Injective (powersetSubsetMap φ φ.injective) := by
      intro X Y hXY
      apply Subtype.ext
      have h1 : (powersetSubsetMap φ φ.injective X).1 =
          (powersetSubsetMap φ φ.injective Y).1 := congrArg Subtype.val hXY
      exact Finset.Subset.antisymm (hsub.mp h1.le) (hsub.mp h1.symm.le)
    simp only [subsetComparabilityGraph_adj, Equiv.coe_fn_mk, hinj.ne_iff, hsub]

private lemma card_subsetComparabilityGraphIsoOfEquiv {α β : Type*} {S : Finset α}
    {T : Finset β} (φ : ↥S ≃ ↥T) (A : ↥S.powerset) :
    (subsetComparabilityGraphIsoOfEquiv φ A).1.card = A.1.card :=
  card_powersetSubsetMap φ.injective A

/-- Noncomputable graph isomorphism identifying `divisorFunctionGraph n` for any $k$-dprime
$n$ with the canonical subset comparability graph on `(Finset.univ : Finset (Fin k))`. -/
noncomputable def divisorFunctionGraphIsoFinPowerset {k n : ℕ} (h : IsKDPrime k n) :
    divisorFunctionGraph n ≃g subsetComparabilityGraph (Finset.univ : Finset (Fin k)) :=
  (divisorFunctionGraphIsoPowerset h.ne_zero h.squarefree).trans
    (subsetComparabilityGraphIsoOfEquiv
      ((n.primeFactors.equivFinOfCardEq h.card_primeFactors_eq).trans
        (Equiv.subtypeUnivEquiv Finset.mem_univ).symm))

/-- `divisorFunctionGraphIsoFinPowerset` sends $\omega(u)$ to subset cardinality. -/
theorem cardDistinctFactors_eq_card_divisorFunctionGraphIsoFinPowerset {k n : ℕ}
    (h : IsKDPrime k n) (u : ↥n.divisors) :
    ω u.1 = (divisorFunctionGraphIsoFinPowerset h u).1.card := by
  rw [divisorFunctionGraphIsoFinPowerset, RelIso.trans_apply,
    card_subsetComparabilityGraphIsoOfEquiv,
    cardDistinctFactors_eq_card_divisorFunctionGraphIsoPowerset]

/-- Any two $k$-dprime integers have isomorphic divisor function graphs. -/
noncomputable def divisorFunctionGraphIsoOfIsKDPrime {k n₁ n₂ : ℕ} (h₁ : IsKDPrime k n₁)
    (h₂ : IsKDPrime k n₂) :
    divisorFunctionGraph n₁ ≃g divisorFunctionGraph n₂ :=
  (divisorFunctionGraphIsoFinPowerset h₁).trans (divisorFunctionGraphIsoFinPowerset h₂).symm

end SubsetComparability

/-! ### 4. Order and Layer Counts of $\Gamma_k$ -/

section OrderAndLayers

/-- If $n$ is $k$-dprime, then `n.divisors` has cardinality $2^k$. -/
theorem card_divisors_eq_two_pow_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n) :
    n.divisors.card = 2 ^ k := by
  rw [Nat.card_divisors h.ne_zero]
  have hprod : ∏ p ∈ n.primeFactors, (n.factorization p + 1) = ∏ _p ∈ n.primeFactors, 2 := by
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    rw [Nat.factorization_eq_one_of_squarefree h.squarefree (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)]
  rw [hprod, Finset.prod_const, h.card_primeFactors_eq]

/-- The order of the $k$-dprime divisor function graph $G_{D(n)}$ is $2^k$. -/
theorem card_divisors_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n) :
    Fintype.card ↥n.divisors = 2 ^ k := by
  rw [Fintype.card_coe, card_divisors_eq_two_pow_of_isKDPrime h]

/-- In a $k$-dprime divisor function graph, the number of vertices with $j$ distinct prime
divisors is $\binom{k}{j}$. -/
theorem card_divisors_cardDistinctFactors_eq_choose {k n : ℕ} (h : IsKDPrime k n) (j : ℕ) :
    #(Finset.univ.filter fun u : ↥n.divisors ↦
        ArithmeticFunction.cardDistinctFactors u.1 = j) = k.choose j := by
  classical
  let e := divisorFunctionGraphIsoPowerset h.ne_zero h.squarefree
  rw [← h.card_primeFactors_eq, ← Finset.card_powersetCard j n.primeFactors]
  refine Finset.card_bij (fun u _ ↦ (e u).1) ?_ ?_ ?_
  · intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_powersetCard, coe_divisorFunctionGraphIsoPowerset_apply,
      ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hu.2]
    exact ⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors u.2) h.ne_zero, rfl⟩
  · intro u₁ _ u₂ _ h12
    exact e.injective (Subtype.ext h12)
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    refine ⟨e.symm ⟨S, Finset.mem_powerset.mpr hS.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · rw [cardDistinctFactors_eq_card_divisorFunctionGraphIsoPowerset h.ne_zero h.squarefree,
        e.apply_symm_apply]
      exact hS.2
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨S, Finset.mem_powerset.mpr hS.1⟩)

end OrderAndLayers

/-! ### 5. Vertex Degrees in $\Gamma_k$ -/

section Degrees

private lemma squarefree_of_mem_divisors {n : ℕ} (hsq : Squarefree n) {u : ℕ}
    (hu : u ∈ n.divisors) : Squarefree u :=
  hsq.squarefree_of_dvd (Nat.dvd_of_mem_divisors hu)

/-- For a nonzero squarefree integer $n$ and a divisor $u \in \mathcal{D}(n)$, the number of
divisors $v \in \mathcal{D}(n)$ dividing $u$ is $2^{\omega(u)}$. -/
theorem card_divisors_dvd_of_mem_divisors {n : ℕ} (hsq : Squarefree n) (u : ↥n.divisors) :
    #{v : ↥n.divisors | v.1 ∣ u.1} = 2 ^ ω u.1 := by
  have hu_sq : Squarefree u.1 := squarefree_of_mem_divisors hsq u.2
  have hu_kd : IsKDPrime (ω u.1) u.1 := ⟨hu_sq.ne_zero, hu_sq, rfl⟩
  rw [← card_divisors_eq_two_pow_of_isKDPrime hu_kd]
  refine Finset.card_bij (fun v _ ↦ v.1) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact Nat.mem_divisors.mpr ⟨hv.2, hu_sq.ne_zero⟩
  · intro v₁ _ v₂ _ h12
    exact Subtype.ext h12
  · intro d hd
    have hdu : d ∣ u.1 := Nat.dvd_of_mem_divisors hd
    exact ⟨⟨d, Nat.mem_divisors.mpr ⟨hdu.trans (Nat.dvd_of_mem_divisors u.2), hsq.ne_zero⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdu⟩, rfl⟩

/-- For a $k$-dprime integer $n$ and a divisor $u \in \mathcal{D}(n)$, the number of divisors
$v \in \mathcal{D}(n)$ divisible by $u$ with $\omega(v) = \omega(u) + j$ is
$\binom{k - \omega(u)}{j}$. -/
theorem card_divisors_dvd_by_and_cardDistinctFactors {k n : ℕ} (h : IsKDPrime k n)
    (u : ↥n.divisors) (j : ℕ) :
    #{v : ↥n.divisors | u.1 ∣ v.1 ∧ ω v.1 = ω u.1 + j} = (k - ω u.1).choose j := by
  classical
  have hsub : u.1.primeFactors ⊆ n.primeFactors :=
    Nat.primeFactors_mono (Nat.dvd_of_mem_divisors u.2) h.ne_zero
  have hle : u.1.primeFactors.card ≤ ω u.1 + j := by
    rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    exact Nat.le_add_right _ _
  have hcard := Finset.card_filter_powersetCard_subset u.1.primeFactors n.primeFactors
    (ω u.1 + j) hsub hle
  rw [h.card_primeFactors_eq, ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    Nat.add_sub_cancel_left] at hcard
  rw [← hcard]
  let e := divisorFunctionGraphIsoPowerset h.ne_zero h.squarefree
  refine Finset.card_bij (fun v _ ↦ (e v).1) ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter] at hv
    rw [Finset.mem_filter, Finset.mem_powersetCard, coe_divisorFunctionGraphIsoPowerset_apply,
      ← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
    refine ⟨⟨Nat.primeFactors_mono (Nat.dvd_of_mem_divisors v.2) h.ne_zero, hv.2.2⟩, ?_⟩
    exact (dvd_iff_primeFactors_subset_of_squarefree h.ne_zero h.squarefree u.2 v.2).mp hv.2.1
  · intro v₁ _ v₂ _ h12
    exact e.injective (Subtype.ext h12)
  · intro S hS
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
    refine ⟨e.symm ⟨S, Finset.mem_powerset.mpr hS.1.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hv_mem : (e.symm ⟨S, Finset.mem_powerset.mpr hS.1.1⟩).1.primeFactors = S := by
        rw [← coe_divisorFunctionGraphIsoPowerset_apply h.ne_zero h.squarefree,
          RelIso.apply_symm_apply]
      have hdvd : u.1 ∣ (e.symm ⟨S, Finset.mem_powerset.mpr hS.1.1⟩).1 :=
        (dvd_iff_primeFactors_subset_of_squarefree h.ne_zero h.squarefree u.2
          (e.symm ⟨S, Finset.mem_powerset.mpr hS.1.1⟩).2).mpr (by rw [hv_mem]; exact hS.2)
      have homega : ω (e.symm ⟨S, Finset.mem_powerset.mpr hS.1.1⟩).1 = ω u.1 + j := by
        rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, hv_mem, hS.1.2]
      exact ⟨hdvd, homega⟩
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨S, Finset.mem_powerset.mpr hS.1.1⟩)

private lemma cardDistinctFactors_le_of_mem_divisors {k n : ℕ} (h : IsKDPrime k n)
    (v : ↥n.divisors) : ω v.1 ≤ k := by
  rw [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, ← h.card_primeFactors_eq]
  exact Finset.card_le_card (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors v.2) h.ne_zero)

private lemma cardDistinctFactors_le_of_dvd {n u v : ℕ} (hv : v ∈ n.divisors) (huv : u ∣ v) :
    ω u ≤ ω v := by
  simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]
  exact Finset.card_le_card (Nat.primeFactors_mono huv (Nat.pos_of_mem_divisors hv).ne')

/-- For a $k$-dprime integer $n$ and a divisor $u \in \mathcal{D}(n)$, the number of divisors
$v \in \mathcal{D}(n)$ divisible by $u$ is $2^{k - \omega(u)}$. -/
theorem card_divisors_dvd_by {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    #{v : ↥n.divisors | u.1 ∣ v.1} = 2 ^ (k - ω u.1) := by
  classical
  let S : Finset ↥n.divisors := Finset.univ.filter fun v : ↥n.divisors ↦ u.1 ∣ v.1
  have hmaps : ∀ v ∈ S, ω v.1 - ω u.1 ∈ Finset.range (k - ω u.1 + 1) := by
    intro v _
    rw [Finset.mem_range]
    have hv_le := cardDistinctFactors_le_of_mem_divisors h v
    omega
  have hfib := Finset.card_eq_sum_card_fiberwise (f := fun v : ↥n.divisors ↦ ω v.1 - ω u.1)
    (s := S) (t := Finset.range (k - ω u.1 + 1)) hmaps
  rw [hfib]
  have hterm : ∀ j ∈ Finset.range (k - ω u.1 + 1),
      #{v ∈ S | ω v.1 - ω u.1 = j} = (k - ω u.1).choose j := by
    intro j _
    rw [← card_divisors_dvd_by_and_cardDistinctFactors h u j]
    congr 1
    ext v
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huv, hj⟩
      have hle := cardDistinctFactors_le_of_dvd v.2 huv
      exact ⟨huv, by omega⟩
    · rintro ⟨huv, hj⟩
      exact ⟨huv, by omega⟩
  rw [Finset.sum_congr rfl hterm, Nat.sum_range_choose]

/-- Every vertex $u$ of a $k$-dprime divisor function graph $G_{D(n)}$ has degree
$2^{\omega(u)} + 2^{k - \omega(u)} - 2$. -/
theorem degree_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    (divisorFunctionGraph n).degree u = 2 ^ (ω u.1) + 2 ^ (k - ω u.1) - 2 := by
  classical
  let A : Finset ↥n.divisors := Finset.univ.filter fun v : ↥n.divisors ↦ v.1 ∣ u.1
  let B : Finset ↥n.divisors := Finset.univ.filter fun v : ↥n.divisors ↦ u.1 ∣ v.1
  have hA : #A = 2 ^ ω u.1 := card_divisors_dvd_of_mem_divisors h.squarefree u
  have hB : #B = 2 ^ (k - ω u.1) := card_divisors_dvd_by h u
  have hAB : A ∩ B = {u} := by
    ext v
    simp only [A, B, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨hvu, huv⟩ ↦ Subtype.ext (Nat.dvd_antisymm hvu huv),
      fun hv ↦ hv ▸ ⟨dvd_rfl, dvd_rfl⟩⟩
  have hnbr : (divisorFunctionGraph n).neighborFinset u = (A ∪ B).erase u := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, divisorFunctionGraph_adj, Finset.mem_erase,
      Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [ne_comm, or_comm]
  have huAB : u ∈ A ∪ B :=
    Finset.mem_union_left B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, dvd_rfl⟩)
  have hcard_union : #(A ∪ B) + 1 = 2 ^ ω u.1 + 2 ^ (k - ω u.1) := by
    have := Finset.card_union_add_card_inter A B
    rwa [hAB, Finset.card_singleton, hA, hB] at this
  have hA_pos : 1 ≤ 2 ^ ω u.1 := Nat.one_le_two_pow
  have hB_pos : 1 ≤ 2 ^ (k - ω u.1) := Nat.one_le_two_pow
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hnbr, Finset.card_erase_of_mem huAB]
  omega

/-- Piecewise vertex degree formula for a $k$-dprime divisor function graph $G_{D(n)}$:
$\deg(u) = 2^k - 1$ if $u = 1$ or $u = n$, and $2^{\omega(u)} + 2^{k - \omega(u)} - 2$
otherwise. -/
theorem degree_divisorFunctionGraph_of_isKDPrime {k n : ℕ} (h : IsKDPrime k n) (u : ↥n.divisors) :
    (divisorFunctionGraph n).degree u =
      if u.1 = 1 ∨ u.1 = n then 2 ^ k - 1 else 2 ^ (ω u.1) + 2 ^ (k - ω u.1) - 2 := by
  rw [degree_divisorFunctionGraph_eq h u]
  split_ifs with hu
  · rcases hu with h1 | hn
    · rw [h1, ArithmeticFunction.cardDistinctFactors_one, pow_zero, Nat.sub_zero]
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    · rw [hn, h.cardDistinctFactors_eq, Nat.sub_self, pow_zero]
      have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  · rfl

end Degrees

/-! ### 6. Degree Counts, Degree Multisets, and Low-Order Examples ($k = 3, 4, 5$) -/

section ExamplesAndRemarks

/-- In a $k$-dprime divisor function graph $G_{D(n)}$, the number of vertices of degree $d$ equals
$\sum_{j=0}^{k} \mathbf{1}_{2^j + 2^{k-j} - 2 = d} \binom{k}{j}$. -/
theorem card_degree_eq_divisorFunctionGraph {k n : ℕ} (h : IsKDPrime k n) (d : ℕ) :
    #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = d) =
      ∑ j ∈ Finset.range (k + 1), if 2 ^ j + 2 ^ (k - j) - 2 = d then k.choose j else 0 := by
  classical
  let S : Finset ↥n.divisors :=
    Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = d
  have hmaps : ∀ u ∈ S, ω u.1 ∈ Finset.range (k + 1) := fun u _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (cardDistinctFactors_le_of_mem_divisors h u))
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hd : 2 ^ j + 2 ^ (k - j) - 2 = d
  · simp only [hd, ↓reduceIte]
    rw [← card_divisors_cardDistinctFactors_eq_choose h j]
    congr 1
    ext u
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hu ↦ hu.2, fun hu ↦ ⟨by rw [degree_divisorFunctionGraph_eq h u, hu, hd], hu⟩⟩
  · simp only [hd, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu hω
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [degree_divisorFunctionGraph_eq h u, hω] at hu
    exact hd hu

/-- The degree multiset of a $k$-dprime divisor function graph $G_{D(n)}$ decomposes by
prime-factor count as $\sum_{j=0}^k \binom{k}{j} \cdot \{2^j + 2^{k-j} - 2\}$. -/
theorem degreeMultiset_divisorFunctionGraph_eq {k n : ℕ} (h : IsKDPrime k n) :
    (Finset.univ : Finset ↥n.divisors).val.map (fun u ↦ (divisorFunctionGraph n).degree u) =
      ∑ j ∈ Finset.range (k + 1),
        Multiset.replicate (k.choose j) (2 ^ j + 2 ^ (k - j) - 2) := by
  classical
  ext d
  rw [Multiset.count_map]
  have hfilter :
      ((Finset.univ : Finset ↥n.divisors).val.filter
        fun u : ↥n.divisors ↦ d = (divisorFunctionGraph n).degree u).card =
      #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = d) := by
    rw [← Finset.filter_val]
    congr 1
    ext u
    simp [eq_comm]
  change ((Finset.univ : Finset ↥n.divisors).val.filter
    fun u : ↥n.divisors ↦ d = (divisorFunctionGraph n).degree u).card = _
  rw [hfilter, card_degree_eq_divisorFunctionGraph h d, Multiset.count_sum']
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Multiset.count_replicate]

/-- Any $3$-dprime divisor function graph has order $8$. -/
theorem card_divisors_of_isKDPrime_three {n : ℕ} (h : IsKDPrime 3 n) :
    Fintype.card ↥n.divisors = 8 := by
  simpa using card_divisors_of_isKDPrime h

/-- Any $3$-dprime divisor function graph has $2$ vertices of degree $7$ and $6$ of degree $4$. -/
theorem degree_counts_of_isKDPrime_three {n : ℕ} (h : IsKDPrime 3 n) :
    #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 7) = 2 ∧
      #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 4) = 6 := by
  rw [card_degree_eq_divisorFunctionGraph h 7, card_degree_eq_divisorFunctionGraph h 4]
  decide

/-- Sorted degree sequence of any $3$-dprime divisor function graph. -/
theorem sorted_degrees_of_isKDPrime_three {n : ℕ} (h : IsKDPrime 3 n) :
    ((Finset.univ : Finset ↥n.divisors).val.map
        fun u ↦ (divisorFunctionGraph n).degree u).sort (· ≤ ·) =
      [4, 4, 4, 4, 4, 4, 7, 7] := by
  have hm : (Finset.univ : Finset ↥n.divisors).val.map
      (fun u ↦ (divisorFunctionGraph n).degree u) =
      ↑([4, 4, 4, 4, 4, 4, 7, 7] : List ℕ) := by
    rw [degreeMultiset_divisorFunctionGraph_eq h]
    decide
  rw [hm]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Multiset.pairwise_sort _ _) (by decide)

/-- Any $4$-dprime divisor function graph has order $16$. -/
theorem card_divisors_of_isKDPrime_four {n : ℕ} (h : IsKDPrime 4 n) :
    Fintype.card ↥n.divisors = 16 := by
  simpa using card_divisors_of_isKDPrime h

/-- Any $4$-dprime divisor function graph has $2$ vertices of degree $15$, $8$ of degree $8$, and
$6$ of degree $6$. -/
theorem degree_counts_of_isKDPrime_four {n : ℕ} (h : IsKDPrime 4 n) :
    #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 15) = 2 ∧
      #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 8) = 8 ∧
      #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 6) = 6 := by
  rw [card_degree_eq_divisorFunctionGraph h 15, card_degree_eq_divisorFunctionGraph h 8,
    card_degree_eq_divisorFunctionGraph h 6]
  decide

/-- Sorted degree sequence of any $4$-dprime divisor function graph. -/
theorem sorted_degrees_of_isKDPrime_four {n : ℕ} (h : IsKDPrime 4 n) :
    ((Finset.univ : Finset ↥n.divisors).val.map
        fun u ↦ (divisorFunctionGraph n).degree u).sort (· ≤ ·) =
      [6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15] := by
  have hm : (Finset.univ : Finset ↥n.divisors).val.map
      (fun u ↦ (divisorFunctionGraph n).degree u) =
      ↑([6, 6, 6, 6, 6, 6, 8, 8, 8, 8, 8, 8, 8, 8, 15, 15] : List ℕ) := by
    rw [degreeMultiset_divisorFunctionGraph_eq h]
    decide
  rw [hm]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Multiset.pairwise_sort _ _) (by decide)

/-- Any $5$-dprime divisor function graph has order $32$. -/
theorem card_divisors_of_isKDPrime_five {n : ℕ} (h : IsKDPrime 5 n) :
    Fintype.card ↥n.divisors = 32 := by
  simpa using card_divisors_of_isKDPrime h

/-- Any $5$-dprime divisor function graph has $2$ vertices of degree $31$, $10$ of degree $16$,
and $20$ of degree $10$. -/
theorem degree_counts_of_isKDPrime_five {n : ℕ} (h : IsKDPrime 5 n) :
    #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 31) = 2 ∧
      #(Finset.univ.filter fun u : ↥n.divisors ↦ (divisorFunctionGraph n).degree u = 16) = 10 ∧
      #(Finset.univ.filter fun u : ↥n.divisors ↦
        (divisorFunctionGraph n).degree u = 10) = 20 := by
  rw [card_degree_eq_divisorFunctionGraph h 31, card_degree_eq_divisorFunctionGraph h 16,
    card_degree_eq_divisorFunctionGraph h 10]
  decide

/-- Sorted degree sequence of any $5$-dprime divisor function graph. -/
theorem sorted_degrees_of_isKDPrime_five {n : ℕ} (h : IsKDPrime 5 n) :
    ((Finset.univ : Finset ↥n.divisors).val.map
        fun u ↦ (divisorFunctionGraph n).degree u).sort (· ≤ ·) =
      List.replicate 20 10 ++ List.replicate 10 16 ++ List.replicate 2 31 := by
  have hm : (Finset.univ : Finset ↥n.divisors).val.map
      (fun u ↦ (divisorFunctionGraph n).degree u) =
      ↑(List.replicate 20 10 ++ List.replicate 10 16 ++ List.replicate 2 31 : List ℕ) := by
    rw [degreeMultiset_divisorFunctionGraph_eq h]
    decide
  rw [hm]
  exact (Multiset.coe_eq_coe.mp (Multiset.sort_eq _ (· ≤ ·))).eq_of_pairwise
    (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) (Multiset.pairwise_sort _ _) (by decide)

/-- Concrete $3$-dprime example $G_{D(30)}$: order $8$ and degree counts ($2$ of degree $7$,
$6$ of degree $4$). -/
theorem divisorFunctionGraph_thirty_example :
    Fintype.card ↥(30 : ℕ).divisors = 8 ∧
      #(Finset.univ.filter fun u : ↥(30 : ℕ).divisors ↦
        (divisorFunctionGraph 30).degree u = 7) = 2 ∧
      #(Finset.univ.filter fun u : ↥(30 : ℕ).divisors ↦
        (divisorFunctionGraph 30).degree u = 4) = 6 :=
  ⟨card_divisors_of_isKDPrime_three isKDPrime_three_thirty,
    degree_counts_of_isKDPrime_three isKDPrime_three_thirty⟩

/-- Concrete $4$-dprime example $G_{D(210)}$: order $16$ and degree counts ($2$ of degree $15$,
$8$ of degree $8$, $6$ of degree $6$). -/
theorem divisorFunctionGraph_210_example :
    Fintype.card ↥(210 : ℕ).divisors = 16 ∧
      #(Finset.univ.filter fun u : ↥(210 : ℕ).divisors ↦
        (divisorFunctionGraph 210).degree u = 15) = 2 ∧
      #(Finset.univ.filter fun u : ↥(210 : ℕ).divisors ↦
        (divisorFunctionGraph 210).degree u = 8) = 8 ∧
      #(Finset.univ.filter fun u : ↥(210 : ℕ).divisors ↦
        (divisorFunctionGraph 210).degree u = 6) = 6 :=
  ⟨card_divisors_of_isKDPrime_four isKDPrime_four_210,
    degree_counts_of_isKDPrime_four isKDPrime_four_210⟩

/-- Concrete $5$-dprime example $G_{D(2310)}$: order $32$ and degree counts ($2$ of degree $31$,
$10$ of degree $16$, $20$ of degree $10$). -/
theorem divisorFunctionGraph_2310_example :
    Fintype.card ↥(2310 : ℕ).divisors = 32 ∧
      #(Finset.univ.filter fun u : ↥(2310 : ℕ).divisors ↦
        (divisorFunctionGraph 2310).degree u = 31) = 2 ∧
      #(Finset.univ.filter fun u : ↥(2310 : ℕ).divisors ↦
        (divisorFunctionGraph 2310).degree u = 16) = 10 ∧
      #(Finset.univ.filter fun u : ↥(2310 : ℕ).divisors ↦
        (divisorFunctionGraph 2310).degree u = 10) = 20 :=
  ⟨card_divisors_of_isKDPrime_five isKDPrime_five_2310,
    degree_counts_of_isKDPrime_five isKDPrime_five_2310⟩

end ExamplesAndRemarks

end Papers.arxiv_2111_02183
