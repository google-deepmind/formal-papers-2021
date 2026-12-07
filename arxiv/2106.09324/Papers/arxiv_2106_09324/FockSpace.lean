module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Sowa, J. Fransson, "Solving the
   Bose-Hubbard model in new ways", arXiv:2106.09324 (v3), https://arxiv.org/abs/2106.09324,
   DOI: https://doi.org/10.22331/q-2022-06-02-728. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Nth
public import Mathlib.Data.PNat.Prime
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Number-Theoretic Fock Space and Creation/Annihilation Operators

This module formalizes the number-theoretic bosonic Fock space framework of Sowa and Fransson,
*Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`).

## Main declarations

* `ArithmeticHilbert`, `delta`, `delta_orthonormal`, `delta_hilbertBasis`, `hasSum_delta_repr`:
  the square-summable arithmetic Hilbert space $\ell_2(\mathbb{N}_+)$, point-measure basis
  $\delta_n$, and basis expansion.
* `ArithmeticCore`, `coreToHilbert`, `inner_coreToHilbert`, `coreToHilbert_single`:
  finitely supported arithmetic states and their isometric embedding into $\ell_2(\mathbb{N}_+)$.
* `nthPrime`, `primeMult`, `totalOmega`, `sqOmega`, `distinctOmega`:
  prime enumeration and arithmetic multiplicity functions $a_p(n)$, $\Omega(n)$, $Q(n)$,
  $\omega(n)$.
* `SingleParticleCore`, `BosonicFockCore`, `BosonicFockHilbert`, `pnatEquivPrimeFinsupp`,
  `fockAlgebraEquivCore`, `fockHilbertEquiv`: unitary equivalence between the symmetric-algebra
  bosonic Fock space $\mathbb{H}^\odot$ and $\ell_2(\mathbb{N}_+)$.
* `annihilFun`, `createFun`, `annihilCore`, `createCore`, `inner_coreToHilbert_annihilCore`:
  number-theoretic annihilation and creation operators, their basis/function equivalence, and
  their formal adjoint relation.
* `annihilCore_createCore_comm`, `annihilCore_comm`, `createCore_comm`:
  bosonic canonical commutation relations.
* `numberCore`, `totalNumberCore`, `sum_sq_numberCore_single`, `kParticleSpace`, `kParticleCore`,
  `kParticleCore_eq_eigenspace`: mode/total number operators and $k$-particle subspaces.
* `twoSiteKet`, `annihilCore_two_twoSiteKet`, `createCore_two_twoSiteKet`,
  `annihilCore_three_twoSiteKet`, `createCore_three_twoSiteKet`: two-site specialization.

## Source correspondence

Corresponds to Section 2 preamble and Subsection 2.1 (`Section_NT`, `subsec_a_ahat`, `f_in_basis`,
`on_arithmetic`, `bCCR`, `Omega`, `Q`, `the_Ns`, `k-space`, and the two-site example) of
`Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`).

## Formalization Notes

None for the Section 2 preamble and Subsection 2.1 declarations formalized here.
-/

public section

namespace Papers.arxiv_2106_09324

open scoped BigOperators InnerProductSpace ENNReal

/-! ### Arithmetic Hilbert Space and Point-Measure Basis -/

/-- The Hilbert space $\ell_2(\mathbb{N}_+)$ of square-summable arithmetic functions
`ℕ+ → ℂ`. -/
abbrev ArithmeticHilbert : Type := lp (fun _ : ℕ+ ↦ ℂ) 2

/-- The $n$-th point-measure basis vector $\delta_n \in \ell_2(\mathbb{N}_+)$. -/
noncomputable def delta (n : ℕ+) : ArithmeticHilbert :=
  lp.single 2 n (1 : ℂ)

theorem delta_def (n : ℕ+) : delta n = lp.single 2 n (1 : ℂ) := by rfl

@[simp]
theorem delta_apply (n m : ℕ+) : delta n m = if m = n then (1 : ℂ) else 0 := by
  classical
  rw [delta_def, lp.single_apply, Pi.single_apply]

@[simp]
theorem inner_delta_left (n : ℕ+) (f : ArithmeticHilbert) : ⟪delta n, f⟫_ℂ = f n := by
  classical
  rw [delta_def, lp.inner_single_left]
  simp

@[simp]
theorem inner_delta_right (f : ArithmeticHilbert) (n : ℕ+) :
    ⟪f, delta n⟫_ℂ = starRingEnd ℂ (f n) := by
  classical
  rw [delta_def, lp.inner_single_right]
  simp

/-- The point-measure family $\{\delta_n : n \in \mathbb{N}_+\}$ is orthonormal in
$\ell_2(\mathbb{N}_+)$. -/
theorem delta_orthonormal : Orthonormal ℂ delta := by
  classical
  rw [orthonormal_iff_ite]
  intro n m
  rw [inner_delta_left, delta_apply]

/-- The Hilbert basis of $\ell_2(\mathbb{N}_+)$ formed by the point measures $\delta_n$. -/
noncomputable def delta_hilbertBasis : HilbertBasis ℕ+ ℂ ArithmeticHilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ ArithmeticHilbert)

@[simp]
theorem delta_hilbertBasis_apply (n : ℕ+) : delta_hilbertBasis n = delta n := by
  classical
  rw [← delta_hilbertBasis.repr_symm_single n, delta_def]
  rfl

@[simp]
theorem delta_hilbertBasis_repr (f : ArithmeticHilbert) (n : ℕ+) :
    delta_hilbertBasis.repr f n = f n := by rfl

/-- Every square-summable arithmetic function expands unconditionally in the point-measure
basis as $f = \sum_{n \in \mathbb{N}_+} f(n) \delta_n$. -/
theorem hasSum_delta_repr (f : ArithmeticHilbert) :
    HasSum (fun n : ℕ+ ↦ f n • delta n) f := by
  simpa using delta_hilbertBasis.hasSum_repr f

/-- The dense core of finitely supported arithmetic functions `ℕ+ →₀ ℂ`. -/
abbrev ArithmeticCore : Type := ℕ+ →₀ ℂ

private lemma finsupp_memℓp_two (f : ArithmeticCore) : Memℓp (fun n : ℕ+ ↦ f n) 2 := by
  have hfin : Set.Finite {n : ℕ+ | f n ≠ 0} :=
    f.support.finite_toSet.subset (fun n hn ↦ by simpa using hn)
  exact (memℓp_zero hfin).of_exponent_ge zero_le_two

/-- The canonical isometric embedding of finitely supported arithmetic functions into
$\ell_2(\mathbb{N}_+)$. -/
noncomputable def coreToHilbert : ArithmeticCore →ₗ[ℂ] ArithmeticHilbert where
  toFun f := ⟨fun n ↦ f n, finsupp_memℓp_two f⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coreToHilbert_apply (f : ArithmeticCore) (n : ℕ+) : coreToHilbert f n = f n := by rfl

@[simp]
theorem coreToHilbert_single (n : ℕ+) (c : ℂ) :
    coreToHilbert (Finsupp.single n c) = c • delta n := by
  ext m
  classical
  simp only [coreToHilbert_apply, Finsupp.single_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, delta_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 h1.symm)
  · exact False.elim (h1 h2.symm)
  · simp

theorem coreToHilbert_single_one (n : ℕ+) :
    coreToHilbert (Finsupp.single n 1) = delta n := by simp

/-- The inner product of two finitely supported states in $\ell_2(\mathbb{N}_+)$ is the finite
sum $\sum_{n} f(n)^* g(n)$. -/
theorem inner_coreToHilbert (f g : ArithmeticCore) :
    ⟪coreToHilbert f, coreToHilbert g⟫_ℂ = f.sum fun n c ↦ starRingEnd ℂ c * g n := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := f.support) (fun n hn ↦ by
    have hfn : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
    simp [hfn]), Finsupp.sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [mul_comm]

theorem coreToHilbert_injective : Function.Injective coreToHilbert := by
  intro f g h
  ext n
  simpa using congr_arg (fun v : ArithmeticHilbert ↦ v n) h

/-- The image of `ArithmeticCore` is dense in `ArithmeticHilbert`. -/
theorem topologicalClosure_range_coreToHilbert :
    (LinearMap.range coreToHilbert).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  refine delta_hilbertBasis.dense_span.ge.trans
    (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨n, rfl⟩
  exact ⟨Finsupp.single n 1, by simp⟩

/-! ### Prime Enumeration and Arithmetic Multiplicity Functions -/

/-- The $n$-th prime $p_n$ for $n \in \mathbb{N}_+$ ($p_1 = 2$, $p_2 = 3$, ...). -/
noncomputable def nthPrime (n : ℕ+) : Nat.Primes :=
  ⟨Nat.nth Nat.Prime ((n : ℕ) - 1),
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩

theorem nthPrime_coe_def (n : ℕ+) :
    (nthPrime n : ℕ) = Nat.nth Nat.Prime ((n : ℕ) - 1) := by rfl

@[simp]
theorem nthPrime_one : (nthPrime 1 : ℕ) = 2 := by
  simp [nthPrime_coe_def, Nat.nth_prime_zero_eq_two]

@[simp]
theorem nthPrime_two : (nthPrime 2 : ℕ) = 3 := by
  simp [nthPrime_coe_def, Nat.nth_prime_one_eq_three]

/-- The prime enumeration `n ↦ (nthPrime n : ℕ)` is strictly increasing. -/
theorem nthPrime_strictMono : StrictMono (fun n : ℕ+ ↦ (nthPrime n : ℕ)) := by
  intro m n hmn
  refine Nat.nth_strictMono Nat.infinite_setOfPred_prime ?_
  have hm : 1 ≤ (m : ℕ) := m.pos
  have hlt : (m : ℕ) < (n : ℕ) := hmn
  omega

/-- Every prime appears in the enumeration `nthPrime`. -/
theorem nthPrime_surjective : Function.Surjective nthPrime := by
  intro p
  refine ⟨⟨Nat.count Nat.Prime p + 1, Nat.succ_pos _⟩, Nat.Primes.coe_nat_injective ?_⟩
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (p : ℕ) + 1 - 1) = (p : ℕ)
  simpa using Nat.nth_count p.prop

/-- The multiplicity $a_p(n)$ of prime $p$ in the prime factorization of $n \in \mathbb{N}_+$. -/
def primeMult (p : Nat.Primes) (n : ℕ+) : ℕ :=
  (n : ℕ).factorization p

theorem primeMult_def (p : Nat.Primes) (n : ℕ+) :
    primeMult p n = (n : ℕ).factorization p := by rfl

@[simp]
theorem primeMult_one (p : Nat.Primes) : primeMult p 1 = 0 := by simp [primeMult_def]

@[simp]
theorem primeMult_mul (p : Nat.Primes) (m n : ℕ+) :
    primeMult p (m * n) = primeMult p m + primeMult p n := by
  simp [primeMult_def, Nat.factorization_mul m.ne_zero n.ne_zero]

@[simp]
theorem primeMult_prime_self (p : Nat.Primes) : primeMult p (p : ℕ+) = 1 := by
  simp [primeMult_def, Nat.Primes.coe_pnat_nat, p.prop.factorization_self]

theorem primeMult_prime_of_ne {p q : Nat.Primes} (hpq : p ≠ q) :
    primeMult p (q : ℕ+) = 0 := by
  have hne : (p : ℕ) ≠ (q : ℕ) := fun h ↦ hpq (Nat.Primes.coe_nat_injective h)
  rw [primeMult_def, Nat.Primes.coe_pnat_nat, q.prop.factorization, Finsupp.single_apply]
  simp [hne.symm]

theorem primeMult_eq_zero_of_not_dvd {p : Nat.Primes} {n : ℕ+} (h : ¬ (p : ℕ) ∣ (n : ℕ)) :
    primeMult p n = 0 := by
  rw [primeMult_def]
  exact Nat.factorization_eq_zero_of_not_dvd h

theorem primeMult_pos_of_dvd {p : Nat.Primes} {n : ℕ+} (h : (p : ℕ) ∣ (n : ℕ)) :
    0 < primeMult p n := by
  rw [primeMult_def]
  exact p.prop.factorization_pos_of_dvd n.ne_zero h

/-- Exact positive quotient $n / p$ when prime $p$ divides $n \in \mathbb{N}_+$. -/
def divPrime (n : ℕ+) (p : Nat.Primes) (h : (p : ℕ) ∣ (n : ℕ)) : ℕ+ :=
  ⟨(n : ℕ) / (p : ℕ), Nat.div_pos (Nat.le_of_dvd n.pos h) p.prop.pos⟩

@[simp]
theorem divPrime_mul {n : ℕ+} {p : Nat.Primes} (h : (p : ℕ) ∣ (n : ℕ)) :
    divPrime n p h * (p : ℕ+) = n := by
  apply PNat.coe_injective
  rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat]
  exact Nat.div_mul_cancel h

private lemma pnat_mul_right_cancel {a b c : ℕ+} (h : a * c = b * c) : a = b :=
  PNat.coe_injective (Nat.eq_of_mul_eq_mul_right c.pos (congr_arg PNat.val h))

private lemma primeMult_divPrime {n : ℕ+} {p : Nat.Primes} (h : (p : ℕ) ∣ (n : ℕ)) :
    primeMult p (divPrime n p h) + 1 = primeMult p n := by
  have hmul := congr_arg (primeMult p) (divPrime_mul h)
  rw [primeMult_mul, primeMult_prime_self] at hmul
  exact hmul

private lemma primeMult_divPrime_real {n : ℕ+} {p : Nat.Primes} (h : (p : ℕ) ∣ (n : ℕ)) :
    (primeMult p (divPrime n p h) : ℝ) + 1 = primeMult p n := by
  exact_mod_cast primeMult_divPrime h

private lemma primeMult_divPrime_of_ne {n : ℕ+} {p q : Nat.Primes}
    (hpq : p ≠ q) (h : (p : ℕ) ∣ (n : ℕ)) :
    primeMult q (divPrime n p h) = primeMult q n := by
  have hmul := congr_arg (primeMult q) (divPrime_mul h)
  simp only [primeMult_mul, primeMult_prime_of_ne hpq.symm, add_zero] at hmul
  exact hmul

/-- Total number of prime factors counted with multiplicity, $\Omega(n) = \sum_p a_p(n)$. -/
def totalOmega (n : ℕ+) : ℕ :=
  ArithmeticFunction.cardFactors n

theorem totalOmega_def (n : ℕ+) : totalOmega n = ArithmeticFunction.cardFactors n := by rfl

@[simp]
theorem totalOmega_one : totalOmega 1 = 0 := by simp [totalOmega_def]

@[simp]
theorem totalOmega_mul (m n : ℕ+) : totalOmega (m * n) = totalOmega m + totalOmega n := by
  simp [totalOmega_def, ArithmeticFunction.cardFactors_mul m.ne_zero n.ne_zero]

@[simp]
theorem totalOmega_prime (p : Nat.Primes) : totalOmega (p : ℕ+) = 1 := by
  rw [totalOmega_def, Nat.Primes.coe_pnat_nat]
  exact ArithmeticFunction.cardFactors_apply_prime p.prop

/-- Sum of squares of prime multiplicities, $Q(n) = \sum_p a_p(n)^2$. -/
def sqOmega (n : ℕ+) : ℕ :=
  ∑ p ∈ (n : ℕ).primeFactors, ((n : ℕ).factorization p) ^ 2

theorem sqOmega_def (n : ℕ+) :
    sqOmega n = ∑ p ∈ (n : ℕ).primeFactors, ((n : ℕ).factorization p) ^ 2 := by rfl

@[simp]
theorem sqOmega_one : sqOmega 1 = 0 := by simp [sqOmega_def]

/-- Number of distinct prime factors $\omega(n)$. -/
def distinctOmega (n : ℕ+) : ℕ :=
  ArithmeticFunction.cardDistinctFactors n

theorem distinctOmega_def (n : ℕ+) :
    distinctOmega n = ArithmeticFunction.cardDistinctFactors n := by rfl

@[simp]
theorem distinctOmega_one : distinctOmega 1 = 0 := by simp [distinctOmega_def]

private lemma totalOmega_eq_sum_primeFactors (n : ℕ+) :
    totalOmega n = ∑ p ∈ (n : ℕ).primeFactors, (n : ℕ).factorization p := by
  rw [totalOmega_def, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization]

private def mkPrime (p : ℕ) (hp : p.Prime) : Nat.Primes := ⟨p, hp⟩

private noncomputable def primeFactorsPrimes (n : ℕ+) : Finset Nat.Primes :=
  (n : ℕ).primeFactors.attach.image fun p ↦ mkPrime p.1 (Nat.prime_of_mem_primeFactors p.2)

private lemma mem_primeFactorsPrimes_iff (n : ℕ+) (p : Nat.Primes) :
    p ∈ primeFactorsPrimes n ↔ primeMult p n ≠ 0 := by
  rw [primeFactorsPrimes, Finset.mem_image]
  constructor
  · rintro ⟨⟨q, hq⟩, _, hqp⟩
    have hval : q = (p : ℕ) := congr_arg (fun r : Nat.Primes ↦ (r : ℕ)) hqp
    rw [primeMult_def, ← Finsupp.mem_support_iff, Nat.support_factorization, ← hval]
    exact hq
  · intro hp
    have hmem : (p : ℕ) ∈ (n : ℕ).primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact hp
    exact ⟨⟨(p : ℕ), hmem⟩, Finset.mem_attach _ _, Nat.Primes.coe_nat_injective rfl⟩

/-- $\Omega(n)$ equals the finite sum of prime multiplicities $\sum_p a_p(n)$. -/
theorem totalOmega_eq_sum_primeMult (n : ℕ+) :
    totalOmega n = ∑ᶠ p : Nat.Primes, primeMult p n := by
  classical
  rw [finsum_eq_sum_of_support_subset (fun p : Nat.Primes ↦ primeMult p n)
    (fun p hp ↦ (mem_primeFactorsPrimes_iff n p).mpr hp), totalOmega_eq_sum_primeFactors]
  symm
  refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) (fun p hp ↦ ?_)
    (fun a _ b _ hab ↦ Nat.Primes.coe_nat_injective hab)
    (fun q hq ↦ ⟨mkPrime q (Nat.prime_of_mem_primeFactors hq), ?_, rfl⟩)
    (fun _ _ ↦ rfl)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (mem_primeFactorsPrimes_iff n p).mp hp
  · rw [mem_primeFactorsPrimes_iff, primeMult_def, ← Finsupp.mem_support_iff,
      Nat.support_factorization]
    exact hq

/-- $Q(n) \le \Omega(n)^2$ for every $n \in \mathbb{N}_+$. -/
theorem sqOmega_le_totalOmega_sq (n : ℕ+) : sqOmega n ≤ totalOmega n ^ 2 := by
  rw [sqOmega_def, totalOmega_eq_sum_primeFactors]
  exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ Nat.zero_le _)

/-- Every prime multiplicity satisfies $a_p(n) \le \Omega(n)$. -/
theorem primeMult_le_totalOmega (p : Nat.Primes) (n : ℕ+) : primeMult p n ≤ totalOmega n := by
  rw [totalOmega_eq_sum_primeFactors]
  by_cases hp : (p : ℕ) ∈ (n : ℕ).primeFactors
  · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hp
  · have hz : primeMult p n = 0 := by
      rw [primeMult_def, ← Finsupp.notMem_support_iff, Nat.support_factorization]
      exact hp
    rw [hz]
    exact Nat.zero_le _

/-- Exponential lower bound $2^{\Omega(n)} \le n$ for every $n \in \mathbb{N}_+$. -/
theorem two_pow_totalOmega_le (n : ℕ+) : 2 ^ totalOmega n ≤ (n : ℕ) := by
  rw [totalOmega_eq_sum_primeFactors]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self n.ne_zero]
  rw [Finsupp.prod, Nat.support_factorization, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun p hp ↦
    Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _

/-! ### Bosonic Fock Space and Unitary Equivalence with $\ell_2(\mathbb{N}_+)$ -/

/-- The single-particle algebraic core spanned by prime basis kets $|p\rangle$. -/
abbrev SingleParticleCore : Type := Nat.Primes →₀ ℂ

/-- The symmetric-algebra bosonic Fock core
$\bigoplus_{k=0}^\infty \mathbb{H}_{\mathrm{SP}}^{\odot k}$. -/
abbrev BosonicFockCore : Type := SymmetricAlgebra ℂ SingleParticleCore

/-- The $\ell_2$ Hilbert completion of the Fock occupation-number basis. -/
abbrev BosonicFockHilbert : Type := lp (fun _ : Nat.Primes →₀ ℕ ↦ ℂ) 2

private def primeValEmb : Nat.Primes ↪ ℕ :=
  ⟨fun p ↦ (p : ℕ), Nat.Primes.coe_nat_injective⟩

private noncomputable def primeFinsuppEquiv :
    {f : ℕ →₀ ℕ // ∀ p ∈ f.support, p.Prime} ≃ (Nat.Primes →₀ ℕ) where
  toFun f := Finsupp.comapDomain primeValEmb f.1 primeValEmb.injective.injOn
  invFun g :=
    ⟨g.embDomain primeValEmb, by
      intro p hp
      by_contra hnp
      have hnot : p ∉ Set.range primeValEmb := by
        rintro ⟨q, rfl⟩
        exact hnp q.prop
      exact (Finsupp.mem_support_iff.mp hp) (Finsupp.embDomain_of_notMem_range _ _ _ hnot)⟩
  left_inv f := by
    ext p
    dsimp only
    by_cases hp : p.Prime
    · let q : Nat.Primes := mkPrime p hp
      rw [show p = primeValEmb q from rfl, Finsupp.embDomain_apply_self,
        Finsupp.comapDomain_apply]
    · have hnot : p ∉ Set.range primeValEmb := by
        rintro ⟨q, rfl⟩
        exact hp q.prop
      rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
      exact (Finsupp.notMem_support_iff.mp (fun h ↦ hp (f.2 p h))).symm
  right_inv g := by
    ext p
    dsimp only
    rw [Finsupp.comapDomain_apply, Finsupp.embDomain_apply_self]

/-- Fundamental theorem of arithmetic as an equivalence between $\mathbb{N}_+$ and finitely
supported prime-exponent functions `Nat.Primes →₀ ℕ`. -/
noncomputable def pnatEquivPrimeFinsupp : ℕ+ ≃ (Nat.Primes →₀ ℕ) :=
  Nat.factorizationEquiv.trans primeFinsuppEquiv

@[simp]
theorem pnatEquivPrimeFinsupp_apply (n : ℕ+) (p : Nat.Primes) :
    pnatEquivPrimeFinsupp n p = primeMult p n := by rfl

@[simp]
theorem pnatEquivPrimeFinsupp_one : pnatEquivPrimeFinsupp 1 = 0 := by ext p; simp

@[simp]
theorem pnatEquivPrimeFinsupp_mul (m n : ℕ+) :
    pnatEquivPrimeFinsupp (m * n) = pnatEquivPrimeFinsupp m + pnatEquivPrimeFinsupp n := by
  ext p; simp

@[simp]
theorem pnatEquivPrimeFinsupp_prime (p : Nat.Primes) :
    pnatEquivPrimeFinsupp (p : ℕ+) = Finsupp.single p 1 := by
  classical
  ext q
  simp only [pnatEquivPrimeFinsupp_apply, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [primeMult_prime_of_ne (Ne.symm h), h]

@[simp]
theorem pnatEquivPrimeFinsupp_symm_zero : pnatEquivPrimeFinsupp.symm 0 = 1 :=
  pnatEquivPrimeFinsupp.injective (by simp)

@[simp]
theorem pnatEquivPrimeFinsupp_symm_add (d₁ d₂ : Nat.Primes →₀ ℕ) :
    pnatEquivPrimeFinsupp.symm (d₁ + d₂) =
      pnatEquivPrimeFinsupp.symm d₁ * pnatEquivPrimeFinsupp.symm d₂ :=
  pnatEquivPrimeFinsupp.injective (by simp)

@[simp]
theorem pnatEquivPrimeFinsupp_symm_single_one (p : Nat.Primes) :
    pnatEquivPrimeFinsupp.symm (Finsupp.single p 1) = (p : ℕ+) :=
  pnatEquivPrimeFinsupp.injective (by simp)

theorem degree_pnatEquivPrimeFinsupp (n : ℕ+) :
    (pnatEquivPrimeFinsupp n).degree = totalOmega n := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, totalOmega_eq_sum_primeMult, Finsupp.sum]
  simp only [smul_eq_mul, mul_one, pnatEquivPrimeFinsupp_apply]
  symm
  exact finsum_eq_sum_of_support_subset (fun p : Nat.Primes ↦ primeMult p n)
    (s := (pnatEquivPrimeFinsupp n).support) (fun p hp ↦ by
      simpa [Finsupp.mem_support_iff] using hp)

/-- Linear equivalence identifying the symmetric-algebra bosonic Fock core $\mathbb{H}^\odot$
with the arithmetic core $\mathbb{N}_+ \to_0 \mathbb{C}$, sending $1 \mapsto \delta_1$ and
$|p_1\rangle \odot \dots \odot |p_k\rangle \mapsto \delta_{p_1 \cdots p_k}$. -/
noncomputable def fockAlgebraEquivCore : BosonicFockCore ≃ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra.equiv
    (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)) pnatEquivPrimeFinsupp.symm

theorem fockAlgebraEquivCore_symmetricAlgebra (d : Nat.Primes →₀ ℕ) :
    fockAlgebraEquivCore
        ((Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra d) =
      Finsupp.single (pnatEquivPrimeFinsupp.symm d) 1 := by
  simp [fockAlgebraEquivCore]

private lemma symmetricAlgebra_basis_zero :
    (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra 0 =
      (1 : BosonicFockCore) := by
  apply (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ))).injective
  simp

private lemma symmetricAlgebra_basis_single_one (p : Nat.Primes) :
    (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra (Finsupp.single p 1) =
      SymmetricAlgebra.ι ℂ SingleParticleCore (Finsupp.single p 1) := by
  apply (SymmetricAlgebra.equivMvPolynomial
    (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ))).injective
  rw [Module.Basis.equivMvPolynomial_symmetricAlgebra_apply]
  have hsingle : Finsupp.single p (1 : ℂ) =
      (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)) p := rfl
  rw [hsingle, SymmetricAlgebra.equivMvPolynomial_ι_apply]
  rfl

@[simp]
theorem fockAlgebraEquivCore_one :
    fockAlgebraEquivCore (1 : BosonicFockCore) = Finsupp.single 1 1 := by
  rw [← symmetricAlgebra_basis_zero, fockAlgebraEquivCore_symmetricAlgebra,
    pnatEquivPrimeFinsupp_symm_zero]

@[simp]
theorem fockAlgebraEquivCore_ι_single (p : Nat.Primes) :
    fockAlgebraEquivCore
        (SymmetricAlgebra.ι ℂ SingleParticleCore (Finsupp.single p 1)) =
      Finsupp.single (p : ℕ+) 1 := by
  rw [← symmetricAlgebra_basis_single_one, fockAlgebraEquivCore_symmetricAlgebra,
    pnatEquivPrimeFinsupp_symm_single_one]

private lemma prod_ι_single_eq_symmetricAlgebra (l : List Nat.Primes) :
    (l.map fun p ↦ SymmetricAlgebra.ι ℂ SingleParticleCore (Finsupp.single p 1)).prod =
      (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra
        (l.map fun p ↦ Finsupp.single p 1).sum := by
  induction l with
  | nil => simpa using symmetricAlgebra_basis_zero.symm
  | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      rw [ih, ← symmetricAlgebra_basis_single_one, ← Module.Basis.symmetricAlgebra_add]

theorem fockAlgebraEquivCore_prod_ι (l : List Nat.Primes) :
    fockAlgebraEquivCore
        (l.map fun p ↦ SymmetricAlgebra.ι ℂ SingleParticleCore (Finsupp.single p 1)).prod =
      Finsupp.single (l.map (fun p : Nat.Primes ↦ (p : ℕ+))).prod 1 := by
  rw [prod_ι_single_eq_symmetricAlgebra, fockAlgebraEquivCore_symmetricAlgebra]
  congr 1
  apply pnatEquivPrimeFinsupp.injective
  induction l with
  | nil => simp
  | cons p ps ih => simp [ih]

theorem fockAlgebraEquivCore_symm_single (n : ℕ+) :
    fockAlgebraEquivCore.symm (Finsupp.single n 1) =
      (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra
        (pnatEquivPrimeFinsupp n) := by
  apply fockAlgebraEquivCore.injective
  rw [fockAlgebraEquivCore.apply_symm_apply, fockAlgebraEquivCore_symmetricAlgebra,
    pnatEquivPrimeFinsupp.symm_apply_apply]

/-- Linear isometric equivalence between the bosonic Fock Hilbert space and
$\ell_2(\mathbb{N}_+)$, identifying occupation-number kets with $\delta_n$. -/
noncomputable def fockHilbertEquiv : BosonicFockHilbert ≃ₗᵢ[ℂ] ArithmeticHilbert where
  toFun f :=
    ⟨fun n ↦ f (pnatEquivPrimeFinsupp n),
      memℓp_gen (pnatEquivPrimeFinsupp.summable_iff.mpr
        ((lp.memℓp f).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)))⟩
  invFun g :=
    ⟨fun d ↦ g (pnatEquivPrimeFinsupp.symm d),
      memℓp_gen (pnatEquivPrimeFinsupp.symm.summable_iff.mpr
        ((lp.memℓp g).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)))⟩
  left_inv f := by ext d; simp
  right_inv g := by ext n; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    rw [← Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hpos.ne']
    change ‖(⟨fun n ↦ f (pnatEquivPrimeFinsupp n),
      memℓp_gen (pnatEquivPrimeFinsupp.summable_iff.mpr
        ((lp.memℓp f).summable hpos))⟩ : ArithmeticHilbert)‖ ^ (2 : ℝ≥0∞).toReal =
      ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    exact pnatEquivPrimeFinsupp.tsum_eq (fun d ↦ ‖f d‖ ^ (2 : ℝ≥0∞).toReal)

@[simp]
theorem fockHilbertEquiv_apply (f : BosonicFockHilbert) (n : ℕ+) :
    fockHilbertEquiv f n = f (pnatEquivPrimeFinsupp n) := by rfl

@[simp]
theorem fockHilbertEquiv_symm_apply (g : ArithmeticHilbert) (d : Nat.Primes →₀ ℕ) :
    fockHilbertEquiv.symm g d = g (pnatEquivPrimeFinsupp.symm d) := by
  calc fockHilbertEquiv.symm g d
      = fockHilbertEquiv.symm g (pnatEquivPrimeFinsupp (pnatEquivPrimeFinsupp.symm d)) := by
          rw [pnatEquivPrimeFinsupp.apply_symm_apply]
    _ = fockHilbertEquiv (fockHilbertEquiv.symm g) (pnatEquivPrimeFinsupp.symm d) :=
          (fockHilbertEquiv_apply _ _).symm
    _ = g (pnatEquivPrimeFinsupp.symm d) := by
          rw [fockHilbertEquiv.apply_symm_apply]

@[simp]
theorem fockHilbertEquiv_single (d : Nat.Primes →₀ ℕ) (c : ℂ) :
    fockHilbertEquiv (lp.single 2 d c) = c • delta (pnatEquivPrimeFinsupp.symm d) := by
  ext n
  classical
  simp only [fockHilbertEquiv_apply, lp.single_apply, Pi.single_apply, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, delta_apply]
  split_ifs with h1 h2 h2
  · simp
  · exact False.elim (h2 (by rw [← h1, pnatEquivPrimeFinsupp.symm_apply_apply]))
  · exact False.elim (h1 (by rw [h2, pnatEquivPrimeFinsupp.apply_symm_apply]))
  · simp

theorem coreToHilbert_fockAlgebraEquivCore_symmetricAlgebra (d : Nat.Primes →₀ ℕ) :
    coreToHilbert (fockAlgebraEquivCore
        ((Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).symmetricAlgebra d)) =
      fockHilbertEquiv (lp.single 2 d 1) := by
  rw [fockAlgebraEquivCore_symmetricAlgebra, coreToHilbert_single_one, fockHilbertEquiv_single,
    one_smul]

/-! ### Creation and Annihilation Operators -/

/-- Pointwise annihilation operator $\hat{a}_p[f](x) = \sqrt{a_p(x) + 1}\, f(x p)$ on
arithmetic functions `ℕ+ → ℂ`. -/
noncomputable def annihilFun (p : Nat.Primes) (f : ℕ+ → ℂ) (x : ℕ+) : ℂ :=
  (Real.sqrt (primeMult p x + 1) : ℂ) * f (x * (p : ℕ+))

theorem annihilFun_def (p : Nat.Primes) :
    annihilFun p = fun f x ↦ (Real.sqrt (primeMult p x + 1) : ℂ) * f (x * (p : ℕ+)) := by rfl

@[simp]
theorem annihilFun_apply (p : Nat.Primes) (f : ℕ+ → ℂ) (x : ℕ+) :
    annihilFun p f x = (Real.sqrt (primeMult p x + 1) : ℂ) * f (x * (p : ℕ+)) := by rfl

/-- Pointwise creation operator $\hat{a}_p^\dagger[f](x) = \sqrt{a_p(x)}\, f(x / p)$ (zero when
$p \nmid x$) on arithmetic functions `ℕ+ → ℂ`. -/
noncomputable def createFun (p : Nat.Primes) (f : ℕ+ → ℂ) (x : ℕ+) : ℂ :=
  if h : (p : ℕ) ∣ (x : ℕ) then
    (Real.sqrt (primeMult p x) : ℂ) * f (divPrime x p h)
  else 0

theorem createFun_def (p : Nat.Primes) :
    createFun p = fun (f : ℕ+ → ℂ) (x : ℕ+) ↦
      if h : (p : ℕ) ∣ (x : ℕ) then
        (Real.sqrt (primeMult p x) : ℂ) * f (divPrime x p h)
      else 0 := by rfl

@[simp]
theorem createFun_apply (p : Nat.Primes) (f : ℕ+ → ℂ) (x : ℕ+) :
    createFun p f x =
      if h : (p : ℕ) ∣ (x : ℕ) then
        (Real.sqrt (primeMult p x) : ℂ) * f (divPrime x p h)
      else 0 := by rfl

/-- Number-theoretic annihilation operator $\hat{a}_p$ on `ArithmeticCore`, sending
$\delta_n \mapsto \sqrt{a_p(n)}\, \delta_{n/p}$ (or $0$ if $p \nmid n$). -/
noncomputable def annihilCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    if h : (p : ℕ) ∣ (n : ℕ) then
      (Real.sqrt (primeMult p n) : ℂ) • Finsupp.single (divPrime n p h) 1
    else 0

/-- Number-theoretic creation operator $\hat{a}_p^\dagger$ on `ArithmeticCore`, sending
$\delta_n \mapsto \sqrt{a_p(n) + 1}\, \delta_{np}$. -/
noncomputable def createCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    (Real.sqrt (primeMult p n + 1) : ℂ) • Finsupp.single (n * (p : ℕ+)) 1

@[simp]
theorem annihilCore_single_of_dvd (p : Nat.Primes) {n : ℕ+} (h : (p : ℕ) ∣ (n : ℕ)) :
    annihilCore p (Finsupp.single n 1) =
      (Real.sqrt (primeMult p n) : ℂ) • Finsupp.single (divPrime n p h) 1 := by
  change annihilCore p (Finsupp.basisSingleOne n) = _
  rw [annihilCore, Module.Basis.constr_basis]
  split_ifs
  rfl

@[simp]
theorem annihilCore_single_of_not_dvd (p : Nat.Primes) {n : ℕ+} (h : ¬ (p : ℕ) ∣ (n : ℕ)) :
    annihilCore p (Finsupp.single n 1) = 0 := by
  change annihilCore p (Finsupp.basisSingleOne n) = _
  rw [annihilCore, Module.Basis.constr_basis]
  split_ifs
  rfl

@[simp]
theorem annihilCore_single_mul (p : Nat.Primes) (m : ℕ+) :
    annihilCore p (Finsupp.single (m * (p : ℕ+)) 1) =
      (Real.sqrt (primeMult p m + 1) : ℂ) • Finsupp.single m 1 := by
  have h : (p : ℕ) ∣ ((m * (p : ℕ+) : ℕ+) : ℕ) := by
    rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat]
    exact dvd_mul_left _ _
  rw [annihilCore_single_of_dvd p h, primeMult_mul, primeMult_prime_self]
  have hdiv : divPrime (m * (p : ℕ+)) p h = m := pnat_mul_right_cancel (divPrime_mul h)
  rw [hdiv]
  simp

@[simp]
theorem createCore_single (p : Nat.Primes) (n : ℕ+) :
    createCore p (Finsupp.single n 1) =
      (Real.sqrt (primeMult p n + 1) : ℂ) • Finsupp.single (n * (p : ℕ+)) 1 := by
  change createCore p (Finsupp.basisSingleOne n) = _
  rw [createCore, Module.Basis.constr_basis]

private lemma basis_ext {f g : ArithmeticCore →ₗ[ℂ] ArithmeticCore}
    (h : ∀ n : ℕ+, f (Finsupp.single n 1) = g (Finsupp.single n 1)) : f = g :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).ext fun n ↦ by
    simpa [Finsupp.coe_basisSingleOne] using h n

/-- Equivalence between the basis and function definitions of $\hat{a}_p$. -/
@[simp]
theorem annihilCore_apply (p : Nat.Primes) (f : ArithmeticCore) (x : ℕ+) :
    annihilCore p f x = annihilFun p f x := by
  classical
  have hrepr : (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).repr f = f := by ext n; rfl
  rw [annihilCore, Module.Basis.constr_apply, hrepr, Finsupp.sum, Finset.sum_apply']
  have hterm :
      (∑ n ∈ f.support,
        (f n • (if h : (p : ℕ) ∣ (n : ℕ) then
          (Real.sqrt (primeMult p n) : ℂ) • Finsupp.single (divPrime n p h) 1 else 0)) x) =
        ∑ n ∈ f.support,
          if n = x * (p : ℕ+) then (Real.sqrt (primeMult p x + 1) : ℂ) * f (x * (p : ℕ+))
          else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs with h1 h2 h2
    · subst h2
      have hdiv : divPrime (x * (p : ℕ+)) p h1 = x := pnat_mul_right_cancel (divPrime_mul h1)
      simp [hdiv, primeMult_mul, primeMult_prime_self, mul_comm]
    · have hne : divPrime n p h1 ≠ x := fun h' ↦ h2 (by rw [← divPrime_mul h1, h'])
      simp [hne]
    · exfalso; apply h1; rw [h2, PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _
    · simp
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hx
  · rfl
  · have hz : f (x * (p : ℕ+)) = 0 := by simpa [Finsupp.mem_support_iff] using hx
    simp [hz]

/-- Equivalence between the basis and function definitions of $\hat{a}_p^\dagger$. -/
@[simp]
theorem createCore_apply (p : Nat.Primes) (f : ArithmeticCore) (x : ℕ+) :
    createCore p f x = createFun p f x := by
  classical
  have hrepr : (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).repr f = f := by ext n; rfl
  rw [createCore, Module.Basis.constr_apply, hrepr, Finsupp.sum, Finset.sum_apply', createFun_apply]
  split_ifs with hx
  · have hterm :
        (∑ n ∈ f.support,
          (f n • ((Real.sqrt (primeMult p n + 1) : ℂ) • Finsupp.single (n * (p : ℕ+)) 1)) x) =
          ∑ n ∈ f.support, if n = divPrime x p hx then
            (Real.sqrt (primeMult p x) : ℂ) * f (divPrime x p hx) else 0 := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have heq : n * (p : ℕ+) = x ↔ n = divPrime x p hx :=
        ⟨fun h ↦ pnat_mul_right_cancel (h.trans (divPrime_mul hx).symm),
          fun h ↦ by rw [h, divPrime_mul hx]⟩
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply, heq]
      split_ifs with hn
      · subst hn; rw [primeMult_divPrime_real hx]; ring
      · simp
    rw [hterm, Finset.sum_ite_eq']
    split_ifs with hs
    · rfl
    · have hz : f (divPrime x p hx) = 0 := by simpa [Finsupp.mem_support_iff] using hs
      simp [hz]
  · refine Finset.sum_eq_zero fun n _ ↦ ?_
    have hne : n * (p : ℕ+) ≠ x := fun h ↦ hx (by
      rw [← h, PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _)
    simp [hne.symm]

/-- Formal adjointness:
$\langle \hat{a}_p f \mid g \rangle = \langle f \mid \hat{a}_p^\dagger g \rangle$
for all $f, g \in \mathrm{ArithmeticCore}$. -/
theorem inner_coreToHilbert_annihilCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (annihilCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (createCore p g)⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      simp only [map_add, inner_add_left, ih]
      congr 1
      have ha : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by
        simp [Finsupp.smul_single]
      rw [ha, map_smul, map_smul, map_smul, inner_smul_left, inner_smul_left,
        coreToHilbert_single_one, inner_delta_left, coreToHilbert_apply, createCore_apply,
        createFun_apply]
      congr 1
      by_cases hm : (p : ℕ) ∣ (m : ℕ)
      · rw [annihilCore_single_of_dvd p hm, map_smul, coreToHilbert_single_one, inner_smul_left,
          inner_delta_left, coreToHilbert_apply]
        simp [hm, Complex.conj_ofReal]
      · rw [annihilCore_single_of_not_dvd p hm, map_zero, inner_zero_left]
        split_ifs
        rfl

/-! ### Bosonic Canonical Commutation Relations -/

private lemma mul_ofReal_sqrt_eq (k : ℕ) :
    (Real.sqrt (k : ℝ) : ℂ) * (Real.sqrt (k : ℝ) : ℂ) = (k : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg k), Complex.ofReal_natCast]

private lemma mul_ofReal_sqrt_succ_eq (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) = ((k : ℂ) + 1) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]

/-- Diagonal bosonic canonical commutation relation $[\hat{a}_p, \hat{a}_p^\dagger] = I$. -/
theorem annihilCore_createCore_comm_self (p : Nat.Primes) :
    annihilCore p ∘ₗ createCore p - createCore p ∘ₗ annihilCore p = LinearMap.id := by
  refine basis_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, createCore_single,
    map_smul, annihilCore_single_mul, smul_smul, mul_ofReal_sqrt_succ_eq]
  by_cases h : (p : ℕ) ∣ (n : ℕ)
  · rw [annihilCore_single_of_dvd p h, map_smul, createCore_single, smul_smul,
      primeMult_divPrime_real h, divPrime_mul h, mul_ofReal_sqrt_eq, ← sub_smul]
    simp
  · rw [annihilCore_single_of_not_dvd p h, map_zero, sub_zero, primeMult_eq_zero_of_not_dvd h]
    simp

/-- Off-diagonal bosonic canonical commutation relation $[\hat{a}_p, \hat{a}_q^\dagger] = 0$ for
distinct primes $p \ne q$. -/
theorem annihilCore_createCore_comm_ne {p q : Nat.Primes} (hpq : p ≠ q) :
    annihilCore p ∘ₗ createCore q - createCore q ∘ₗ annihilCore p = 0 := by
  refine basis_ext fun n ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.zero_apply,
    sub_eq_zero, createCore_single, map_smul]
  by_cases h : (p : ℕ) ∣ (n : ℕ)
  · have hmul : (p : ℕ) ∣ ((n * (q : ℕ+) : ℕ+) : ℕ) := by
      rw [PNat.mul_coe]; exact dvd_mul_of_dvd_left h _
    have hdiv : divPrime (n * (q : ℕ+)) p hmul = divPrime n p h * (q : ℕ+) :=
      pnat_mul_right_cancel (by rw [divPrime_mul hmul, mul_right_comm, divPrime_mul h])
    rw [annihilCore_single_of_dvd p hmul, annihilCore_single_of_dvd p h, map_smul,
      createCore_single, smul_smul, smul_smul, hdiv, primeMult_mul,
      primeMult_prime_of_ne hpq, add_zero, primeMult_divPrime_of_ne hpq h, mul_comm]
  · have hnmul : ¬ (p : ℕ) ∣ ((n * (q : ℕ+) : ℕ+) : ℕ) := by
      intro hdvd
      rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat, p.prop.dvd_mul] at hdvd
      rcases hdvd with hp | hq
      · exact h hp
      · exact hpq (Nat.Primes.coe_nat_injective
          ((Nat.dvd_prime q.prop).mp hq |>.resolve_left p.prop.ne_one))
    rw [annihilCore_single_of_not_dvd p hnmul, annihilCore_single_of_not_dvd p h, smul_zero,
      map_zero]

/-- Full bosonic canonical commutation relation
$[\hat{a}_p, \hat{a}_q^\dagger] = \delta_{p,q} I$. -/
theorem annihilCore_createCore_comm (p q : Nat.Primes) :
    annihilCore p ∘ₗ createCore q - createCore q ∘ₗ annihilCore p =
      if p = q then LinearMap.id else 0 := by
  split_ifs with h
  · subst h; exact annihilCore_createCore_comm_self p
  · exact annihilCore_createCore_comm_ne h

private lemma dvd_divPrime_of_ne {p q : Nat.Primes} (hpq : p ≠ q) {n : ℕ+}
    (hp : (p : ℕ) ∣ (n : ℕ)) (hq : (q : ℕ) ∣ (n : ℕ)) :
    (p : ℕ) ∣ ((divPrime n q hq : ℕ+) : ℕ) := by
  have hdvd : (p : ℕ) ∣ ((divPrime n q hq : ℕ+) : ℕ) * (q : ℕ) := by
    rw [← Nat.Primes.coe_pnat_nat q, ← PNat.mul_coe, divPrime_mul hq]
    exact hp
  rcases p.prop.dvd_mul.mp hdvd with h1 | h2
  · exact h1
  · exact False.elim (hpq (Nat.Primes.coe_nat_injective
      ((Nat.dvd_prime q.prop).mp h2 |>.resolve_left p.prop.ne_one)))

/-- Annihilation operators pairwise commute: $[\hat{a}_p, \hat{a}_q] = 0$. -/
theorem annihilCore_comm (p q : Nat.Primes) :
    annihilCore p ∘ₗ annihilCore q = annihilCore q ∘ₗ annihilCore p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  refine basis_ext fun n ↦ ?_
  simp only [LinearMap.comp_apply]
  by_cases hp : (p : ℕ) ∣ (n : ℕ) <;> by_cases hq : (q : ℕ) ∣ (n : ℕ)
  · have hp_div := dvd_divPrime_of_ne hpq hp hq
    have hq_div := dvd_divPrime_of_ne (Ne.symm hpq) hq hp
    have hsame : divPrime (divPrime n q hq) p hp_div =
        divPrime (divPrime n p hp) q hq_div := by
      apply pnat_mul_right_cancel (c := (p : ℕ+) * (q : ℕ+))
      calc divPrime (divPrime n q hq) p hp_div * ((p : ℕ+) * (q : ℕ+))
          = (divPrime (divPrime n q hq) p hp_div * (p : ℕ+)) * (q : ℕ+) := by ring
        _ = n := by rw [divPrime_mul, divPrime_mul]
        _ = (divPrime (divPrime n p hp) q hq_div * (q : ℕ+)) * (p : ℕ+) := by
            rw [divPrime_mul, divPrime_mul]
        _ = divPrime (divPrime n p hp) q hq_div * ((p : ℕ+) * (q : ℕ+)) := by ring
    rw [annihilCore_single_of_dvd q hq, map_smul, annihilCore_single_of_dvd p hp_div,
      annihilCore_single_of_dvd p hp, map_smul, annihilCore_single_of_dvd q hq_div,
      smul_smul, smul_smul, hsame, primeMult_divPrime_of_ne (Ne.symm hpq) hq,
      primeMult_divPrime_of_ne hpq hp, mul_comm]
  · have hq' : ¬ (q : ℕ) ∣ ((divPrime n p hp : ℕ+) : ℕ) := fun hdvd ↦ hq (by
      rw [← divPrime_mul hp, PNat.mul_coe]; exact dvd_mul_of_dvd_left hdvd _)
    rw [annihilCore_single_of_not_dvd q hq, map_zero, annihilCore_single_of_dvd p hp, map_smul,
      annihilCore_single_of_not_dvd q hq', smul_zero]
  · have hp' : ¬ (p : ℕ) ∣ ((divPrime n q hq : ℕ+) : ℕ) := fun hdvd ↦ hp (by
      rw [← divPrime_mul hq, PNat.mul_coe]; exact dvd_mul_of_dvd_left hdvd _)
    rw [annihilCore_single_of_dvd q hq, map_smul, annihilCore_single_of_not_dvd p hp', smul_zero,
      annihilCore_single_of_not_dvd p hp, map_zero]
  · rw [annihilCore_single_of_not_dvd q hq, annihilCore_single_of_not_dvd p hp, map_zero,
      map_zero]

/-- Creation operators pairwise commute: $[\hat{a}_p^\dagger, \hat{a}_q^\dagger] = 0$. -/
theorem createCore_comm (p q : Nat.Primes) :
    createCore p ∘ₗ createCore q = createCore q ∘ₗ createCore p := by
  by_cases hpq : p = q
  · subst hpq; rfl
  refine basis_ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, createCore_single, map_smul, smul_smul,
    mul_right_comm n (q : ℕ+) (p : ℕ+)]
  rw [primeMult_mul, primeMult_mul, primeMult_prime_of_ne hpq,
    primeMult_prime_of_ne (Ne.symm hpq), add_zero, add_zero, mul_comm]

/-! ### Number Operators and $k$-Particle Subspaces -/

/-- The mode number operator $\hat{N}_p = \hat{a}_p^\dagger \hat{a}_p$ on `ArithmeticCore`. -/
noncomputable def numberCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  createCore p ∘ₗ annihilCore p

theorem numberCore_def (p : Nat.Primes) :
    numberCore p = createCore p ∘ₗ annihilCore p := by rfl

@[simp]
theorem numberCore_single (p : Nat.Primes) (n : ℕ+) :
    numberCore p (Finsupp.single n 1) = (primeMult p n : ℂ) • Finsupp.single n 1 := by
  rw [numberCore_def, LinearMap.comp_apply]
  by_cases h : (p : ℕ) ∣ (n : ℕ)
  · rw [annihilCore_single_of_dvd p h, map_smul, createCore_single, smul_smul,
      primeMult_divPrime_real h, divPrime_mul h, mul_ofReal_sqrt_eq]
  · rw [annihilCore_single_of_not_dvd p h, map_zero, primeMult_eq_zero_of_not_dvd h,
      Nat.cast_zero, zero_smul]

@[simp]
theorem numberCore_apply (p : Nat.Primes) (f : ArithmeticCore) (n : ℕ+) :
    numberCore p f n = (primeMult p n : ℂ) * f n := by
  rw [numberCore_def, LinearMap.comp_apply, createCore_apply, createFun_apply]
  split_ifs with h
  · rw [annihilCore_apply, annihilFun_apply, divPrime_mul h, primeMult_divPrime_real h,
      ← mul_assoc, mul_ofReal_sqrt_eq]
  · simp [primeMult_eq_zero_of_not_dvd h]

/-- The total particle number operator $\hat{N} = \sum_{p} \hat{N}_p$ on `ArithmeticCore`. -/
noncomputable def totalNumberCore : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    (totalOmega n : ℂ) • Finsupp.single n 1

theorem totalNumberCore_def :
    totalNumberCore =
      (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
        (totalOmega n : ℂ) • Finsupp.single n 1 := by rfl

@[simp]
theorem totalNumberCore_single (n : ℕ+) :
    totalNumberCore (Finsupp.single n 1) = (totalOmega n : ℂ) • Finsupp.single n 1 := by
  change totalNumberCore (Finsupp.basisSingleOne n) = _
  rw [totalNumberCore_def, Module.Basis.constr_basis]

@[simp]
theorem totalNumberCore_apply (f : ArithmeticCore) (n : ℕ+) :
    totalNumberCore f n = (totalOmega n : ℂ) * f n := by
  classical
  have hrepr : (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).repr f = f := by ext m; rfl
  rw [totalNumberCore_def, Module.Basis.constr_apply, hrepr, Finsupp.sum, Finset.sum_apply']
  have hterm :
      (∑ m ∈ f.support, (f m • ((totalOmega m : ℂ) • Finsupp.single m (1 : ℂ))) n) =
        ∑ m ∈ f.support, if m = n then (totalOmega n : ℂ) * f n else 0 := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · have hz : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
    simp [hz]

/-- On `ArithmeticCore`, the finite-support sum $\sum_p \hat{N}_p f$ equals $\hat{N} f$. -/
theorem finsum_numberCore_eq_totalNumberCore (f : ArithmeticCore) :
    (∑ᶠ p : Nat.Primes, numberCore p f) = totalNumberCore f := by
  classical
  let s : Finset Nat.Primes := f.support.biUnion primeFactorsPrimes
  have hsupp : Function.support (fun p : Nat.Primes ↦ numberCore p f) ⊆ s := by
    intro p hp
    have hex : ∃ n ∈ f.support, p ∈ primeFactorsPrimes n := by
      by_contra hnone
      apply hp
      ext n
      simp only [numberCore_apply, Finsupp.coe_zero, Pi.zero_apply, mul_eq_zero]
      by_cases hn : n ∈ f.support
      · left
        have hnp : p ∉ primeFactorsPrimes n := fun hmem ↦ hnone ⟨n, hn, hmem⟩
        rw [mem_primeFactorsPrimes_iff, not_not] at hnp
        simp [hnp]
      · right; simpa [Finsupp.mem_support_iff] using hn
    rcases hex with ⟨n, hn, hmem⟩
    exact Finset.mem_biUnion.mpr ⟨n, hn, hmem⟩
  rw [finsum_eq_sum_of_support_subset (fun p : Nat.Primes ↦ numberCore p f) hsupp]
  ext n
  rw [Finset.sum_apply']
  simp only [numberCore_apply, totalNumberCore_apply, ← Finset.sum_mul, ← Nat.cast_sum]
  by_cases hn : n ∈ f.support
  · congr 2
    rw [totalOmega_eq_sum_primeMult]
    symm
    exact finsum_eq_sum_of_support_subset (fun p : Nat.Primes ↦ primeMult p n) fun p hp ↦
      Finset.mem_biUnion.mpr ⟨n, hn, (mem_primeFactorsPrimes_iff n p).mpr hp⟩
  · have hfz : f n = 0 := by simpa [Finsupp.mem_support_iff] using hn
    simp [hfz]

/-- $\hat{N} \delta_n = \Omega(n) \delta_n$ via $\sum_p \hat{N}_p$. -/
theorem totalNumberCore_single_eq_finsum (n : ℕ+) :
    (∑ᶠ p : Nat.Primes, numberCore p (Finsupp.single n 1)) =
      (totalOmega n : ℂ) • Finsupp.single n 1 := by
  rw [finsum_numberCore_eq_totalNumberCore, totalNumberCore_single]

/-- Sum of squared mode number operators: $\sum_p \hat{N}_p^2 \delta_n = Q(n) \delta_n$. -/
theorem sum_sq_numberCore_single (n : ℕ+) :
    (∑ᶠ p : Nat.Primes, (numberCore p ∘ₗ numberCore p) (Finsupp.single n 1)) =
      (sqOmega n : ℂ) • Finsupp.single n 1 := by
  classical
  have hsupp : Function.support
      (fun p : Nat.Primes ↦ (numberCore p ∘ₗ numberCore p) (Finsupp.single n 1)) ⊆
      primeFactorsPrimes n := by
    intro p hp
    simp only [Finset.mem_coe, mem_primeFactorsPrimes_iff]
    intro h0
    apply hp
    simp [LinearMap.comp_apply, numberCore_single, h0]
  rw [finsum_eq_sum_of_support_subset
    (fun p : Nat.Primes ↦ (numberCore p ∘ₗ numberCore p) (Finsupp.single n 1)) hsupp]
  simp only [LinearMap.comp_apply, numberCore_single, map_smul, smul_smul,
    ← Finset.sum_smul, ← sq, ← Nat.cast_pow, ← Nat.cast_sum]
  congr 2
  rw [sqOmega_def]
  refine Finset.sum_bij (fun p _ ↦ (p : ℕ)) (fun p hp ↦ ?_)
    (fun a _ b _ hab ↦ Nat.Primes.coe_nat_injective hab)
    (fun q hq ↦ ⟨mkPrime q (Nat.prime_of_mem_primeFactors hq), ?_, rfl⟩)
    (fun _ _ ↦ rfl)
  · rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (mem_primeFactorsPrimes_iff n p).mp (Finset.mem_coe.mp hp)
  · rw [mem_primeFactorsPrimes_iff, primeMult_def, ← Finsupp.mem_support_iff,
      Nat.support_factorization]
    exact hq

/-- The $k$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot k}$ inside
$\ell_2(\mathbb{N}_+)$, consisting of functions supported on integers with $\Omega(n) = k$. -/
def kParticleSpace (k : ℕ) : Submodule ℂ ArithmeticHilbert where
  carrier := {f : ArithmeticHilbert | ∀ n : ℕ+, totalOmega n ≠ k → f n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx n hn := by simp [hx n hn]

@[simp]
theorem mem_kParticleSpace_iff (k : ℕ) (f : ArithmeticHilbert) :
    f ∈ kParticleSpace k ↔ ∀ n : ℕ+, totalOmega n ≠ k → f n = 0 := by rfl

/-- The $k$-particle subspace $\mathbb{H}_{\mathrm{SP}}^{\odot k}$ is closed in
$\ell_2(\mathbb{N}_+)$. -/
theorem isClosed_kParticleSpace (k : ℕ) :
    IsClosed (kParticleSpace k : Set ArithmeticHilbert) := by
  have heq : (kParticleSpace k : Set ArithmeticHilbert) =
      ⋂ n : ℕ+, ⋂ (_ : totalOmega n ≠ k),
        (LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).toLinearMap :
          Set ArithmeticHilbert) := by
    ext f
    simp [mem_kParticleSpace_iff, lp.evalCLM]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).isClosed_ker

/-- The $k$-particle Hilbert subspace equals the closed linear span of
$\{\delta_n : \Omega(n) = k\}$. -/
theorem kParticleSpace_eq_topologicalClosure_span (k : ℕ) :
    kParticleSpace k =
      (Submodule.span ℂ (delta '' {n : ℕ+ | totalOmega n = k})).topologicalClosure := by
  apply le_antisymm
  · intro f hf
    change f ∈ closure ((Submodule.span ℂ (delta '' {n : ℕ+ | totalOmega n = k}) :
      Submodule ℂ ArithmeticHilbert) : Set ArithmeticHilbert)
    refine mem_closure_of_tendsto (hasSum_delta_repr f) (Filter.Eventually.of_forall ?_)
    intro s
    have hsplit : (∑ n ∈ s, f n • delta n) =
        ∑ n ∈ s.filter (fun n ↦ totalOmega n = k), f n • delta n := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun n ↦ totalOmega n = k)]
      have hzero : (∑ n ∈ s.filter (fun n ↦ ¬ totalOmega n = k), f n • delta n) = 0 :=
        Finset.sum_eq_zero fun n hn ↦ by
          rw [(mem_kParticleSpace_iff k f).mp hf n (Finset.mem_filter.mp hn).2, zero_smul]
      rw [hzero, add_zero]
    rw [hsplit]
    exact Submodule.sum_mem _ fun n hn ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, (Finset.mem_filter.mp hn).2, rfl⟩)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_kParticleSpace k)
    rintro _ ⟨n, hn, rfl⟩ m hm
    rw [delta_apply]
    split_ifs with h
    · subst h; exact False.elim (hm hn)
    · rfl

/-- The $k$-particle subspace inside the finitely supported core `ArithmeticCore`. -/
def kParticleCore (k : ℕ) : Submodule ℂ ArithmeticCore where
  carrier := {f : ArithmeticCore | ∀ n : ℕ+, totalOmega n ≠ k → f n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx n hn := by simp [hx n hn]

@[simp]
theorem mem_kParticleCore_iff (k : ℕ) (f : ArithmeticCore) :
    f ∈ kParticleCore k ↔ ∀ n : ℕ+, totalOmega n ≠ k → f n = 0 := by rfl

theorem kParticleCore_eq_span (k : ℕ) :
    kParticleCore k =
      Submodule.span ℂ
        ((fun n : ℕ+ ↦ Finsupp.single n (1 : ℂ)) '' {n : ℕ+ | totalOmega n = k}) := by
  apply le_antisymm
  · intro f hf
    rw [← f.sum_single]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    by_cases hn : totalOmega n = k
    · rw [show Finsupp.single n (f n) = f n • Finsupp.single n (1 : ℂ) by
        simp [Finsupp.smul_single]]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
    · rw [(mem_kParticleCore_iff k f).mp hf n hn, Finsupp.single_zero]
      exact Submodule.zero_mem _
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, hn, rfl⟩ m hm
    have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
    rw [Finsupp.single_apply]
    simp [hne.symm]

/-- The $k$-particle core equals the $k$-eigenspace of the total number operator $\hat{N}$. -/
theorem kParticleCore_eq_eigenspace (k : ℕ) :
    kParticleCore k = Module.End.eigenspace totalNumberCore (k : ℂ) := by
  ext f
  rw [mem_kParticleCore_iff, Module.End.mem_eigenspace_iff]
  constructor
  · intro hf
    ext n
    simp only [totalNumberCore_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases hn : totalOmega n = k
    · rw [hn]
    · simp [hf n hn]
  · intro hf n hn
    have hfn := congr_arg (fun v : ArithmeticCore ↦ v n) hf
    simp only [totalNumberCore_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfn
    have hsub : ((totalOmega n : ℂ) - (k : ℂ)) * f n = 0 := by linear_combination hfn
    have hne : (totalOmega n : ℂ) - (k : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Nat.cast_injective.ne hn)
    exact (mul_eq_zero.mp hsub).resolve_left hne

/-- The degree-$k$ homogeneous submodule of the symmetric algebra maps onto the $k$-particle
core under `fockAlgebraEquivCore`. -/
theorem map_homogeneousSubmodule_fockAlgebraEquivCore (k : ℕ) :
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ SingleParticleCore k).map
        fockAlgebraEquivCore.toLinearMap =
      kParticleCore k := by
  have hspan : Submodule.span ℂ (Set.range fun p : Nat.Primes ↦ Finsupp.single p (1 : ℂ)) = ⊤ :=
    (Finsupp.basisSingleOne (ι := Nat.Primes) (R := ℂ)).span_eq
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span_of_span ℂ SingleParticleCore
    (fun p : Nat.Primes ↦ Finsupp.single p (1 : ℂ)) hspan k, Submodule.map_span,
    kParticleCore_eq_span]
  congr 1
  ext v
  simp only [Set.mem_image, Set.mem_ofPred_eq, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨x, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨(l.map fun p : Nat.Primes ↦ (p : ℕ+)).prod, ?_, (fockAlgebraEquivCore_prod_ι l).symm⟩
    subst hl
    induction l with
    | nil => simp
    | cons p ps ih => simp [ih, Nat.add_comm]
  · rintro ⟨n, hn, rfl⟩
    let l : List Nat.Primes := (n : ℕ).primeFactorsList.attach.map
      fun p ↦ mkPrime p.1 (Nat.prime_of_mem_primeFactorsList p.2)
    refine ⟨(l.map fun p ↦ SymmetricAlgebra.ι ℂ SingleParticleCore (Finsupp.single p 1)).prod,
      ⟨l, ?_, rfl⟩, ?_⟩
    · simp only [l, List.length_map, List.length_attach]
      simpa [totalOmega_def, ArithmeticFunction.cardFactors_apply] using hn
    · rw [fockAlgebraEquivCore_prod_ι]
      congr 1
      apply PNat.coe_injective
      have hlist : (l.map fun p : Nat.Primes ↦ (p : ℕ)) = (n : ℕ).primeFactorsList := by
        have hcoe : ∀ (p : ℕ) (hp : p.Prime), (mkPrime p hp : ℕ) = p := fun _ _ ↦ rfl
        simp [l, hcoe]
      have hprod : ((l.map fun p : Nat.Primes ↦ (p : ℕ+)).prod : ℕ) =
          (l.map fun p : Nat.Primes ↦ (p : ℕ)).prod := by
        clear hn hlist
        induction l with
        | nil => simp
        | cons p ps ih => simp [PNat.mul_coe, Nat.Primes.coe_pnat_nat, ih]
      rw [hprod, hlist, Nat.prod_primeFactorsList n.ne_zero]

/-! ### Two-Site Specialization -/

/-- The two-site Fock basis ket $|j\rangle |k - j\rangle = \delta_{2^j 3^{k - j}}$ in
`ArithmeticCore`. -/
noncomputable def twoSiteKet (j k : ℕ) : ArithmeticCore :=
  Finsupp.single ((2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j)) 1

theorem twoSiteKet_def (j k : ℕ) :
    twoSiteKet j k = Finsupp.single ((2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j)) 1 := by rfl

theorem twoSiteKet_mem_kParticleCore {j k : ℕ} (hjk : j ≤ k) :
    twoSiteKet j k ∈ kParticleCore k := by
  rw [kParticleCore_eq_span]
  refine Submodule.subset_span ⟨(2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j), ?_, (twoSiteKet_def j k).symm⟩
  have hcoe : (((2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j) : ℕ+) : ℕ) = 2 ^ j * 3 ^ (k - j) := by
    simp [PNat.mul_coe]
  change totalOmega ((2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j)) = k
  rw [totalOmega_def, hcoe, ArithmeticFunction.cardFactors_mul (by positivity) (by positivity),
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_two,
    ArithmeticFunction.cardFactors_apply_prime_pow Nat.prime_three]
  omega

private lemma primeMult_twoSite_two (j m : ℕ) :
    primeMult (mkPrime 2 Nat.prime_two) ((2 : ℕ+) ^ j * (3 : ℕ+) ^ m) = j := by
  have hcoe : (((2 : ℕ+) ^ j * (3 : ℕ+) ^ m : ℕ+) : ℕ) = 2 ^ j * 3 ^ m := by
    simp [PNat.mul_coe]
  rw [primeMult_def, hcoe, Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp [mkPrime]

private lemma primeMult_twoSite_three (j m : ℕ) :
    primeMult (mkPrime 3 Nat.prime_three) ((2 : ℕ+) ^ j * (3 : ℕ+) ^ m) = m := by
  have hcoe : (((2 : ℕ+) ^ j * (3 : ℕ+) ^ m : ℕ+) : ℕ) = 2 ^ j * 3 ^ m := by
    simp [PNat.mul_coe]
  rw [primeMult_def, hcoe, Nat.factorization_mul (by positivity) (by positivity),
    Nat.prime_two.factorization_pow, Nat.prime_three.factorization_pow]
  simp [mkPrime]

/-- Action of $\hat{a}_2$ on the two-site ket $|j\rangle|k-j\rangle$. -/
theorem annihilCore_two_twoSiteKet {j k : ℕ} (hjk : j ≤ k) :
    annihilCore ⟨2, Nat.prime_two⟩ (twoSiteKet j k) =
      (Real.sqrt j : ℂ) • twoSiteKet (j - 1) (k - 1) := by
  change annihilCore (mkPrime 2 Nat.prime_two) (twoSiteKet j k) = _
  cases j with
  | zero =>
      have hndvd : ¬ (mkPrime 2 Nat.prime_two : ℕ) ∣
          (((2 : ℕ+) ^ 0 * (3 : ℕ+) ^ (k - 0) : ℕ+) : ℕ) := by
        simpa [mkPrime, PNat.mul_coe] using (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp
          ((by decide : Nat.Coprime 2 3).pow_right k)
      rw [twoSiteKet_def, annihilCore_single_of_not_dvd (mkPrime 2 Nat.prime_two) hndvd]
      simp
  | succ j' =>
      have hsub : (k - 1) - j' = k - (j' + 1) := by omega
      have hid : (2 : ℕ+) ^ (j' + 1) * (3 : ℕ+) ^ (k - (j' + 1)) =
          ((2 : ℕ+) ^ j' * (3 : ℕ+) ^ (k - (j' + 1))) *
            (mkPrime 2 Nat.prime_two : ℕ+) := by
        apply PNat.coe_injective
        simp only [PNat.mul_coe, Nat.Primes.coe_pnat_nat, PNat.pow_coe, PNat.val_ofNat]
        change 2 ^ (j' + 1) * 3 ^ (k - (j' + 1)) = 2 ^ j' * 3 ^ (k - (j' + 1)) * 2
        rw [pow_succ]
        ring
      rw [twoSiteKet_def, hid, annihilCore_single_mul (mkPrime 2 Nat.prime_two),
        primeMult_twoSite_two j' (k - (j' + 1))]
      simp only [Nat.add_sub_cancel, twoSiteKet_def, hsub, Nat.cast_add, Nat.cast_one]

/-- Action of $\hat{a}_2^\dagger$ on the two-site ket $|j\rangle|k-j\rangle$. -/
theorem createCore_two_twoSiteKet (j k : ℕ) :
    createCore ⟨2, Nat.prime_two⟩ (twoSiteKet j k) =
      (Real.sqrt (j + 1 : ℕ) : ℂ) • twoSiteKet (j + 1) (k + 1) := by
  change createCore (mkPrime 2 Nat.prime_two) (twoSiteKet j k) = _
  have hsub : k + 1 - (j + 1) = k - j := by omega
  rw [twoSiteKet_def, createCore_single (mkPrime 2 Nat.prime_two),
    primeMult_twoSite_two j (k - j)]
  simp only [twoSiteKet_def, hsub, Nat.cast_add, Nat.cast_one]
  congr 1
  congr 1
  apply PNat.coe_injective
  simp only [PNat.mul_coe, Nat.Primes.coe_pnat_nat, PNat.pow_coe, PNat.val_ofNat]
  change 2 ^ j * 3 ^ (k - j) * 2 = 2 ^ (j + 1) * 3 ^ (k - j)
  rw [pow_succ]
  ring

/-- Action of $\hat{a}_3$ on the two-site ket $|j\rangle|k-j\rangle$. -/
theorem annihilCore_three_twoSiteKet {j k : ℕ} (hjk : j ≤ k) :
    annihilCore ⟨3, Nat.prime_three⟩ (twoSiteKet j k) =
      (Real.sqrt (k - j) : ℂ) • twoSiteKet j (k - 1) := by
  change annihilCore (mkPrime 3 Nat.prime_three) (twoSiteKet j k) = _
  by_cases hlt : j < k
  · have hm : k - j = (k - 1 - j) + 1 := by omega
    have hid : (2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - j) =
        ((2 : ℕ+) ^ j * (3 : ℕ+) ^ (k - 1 - j)) *
          (mkPrime 3 Nat.prime_three : ℕ+) := by
      apply PNat.coe_injective
      simp only [PNat.mul_coe, Nat.Primes.coe_pnat_nat, PNat.pow_coe, PNat.val_ofNat]
      change 2 ^ j * 3 ^ (k - j) = 2 ^ j * 3 ^ (k - 1 - j) * 3
      rw [hm, pow_succ]
      ring
    rw [twoSiteKet_def, hid, annihilCore_single_mul (mkPrime 3 Nat.prime_three),
      primeMult_twoSite_three j (k - 1 - j)]
    have hcast : ((k - 1 - j : ℕ) : ℝ) + 1 = (k : ℝ) - (j : ℝ) := by
      rw [← Nat.cast_sub hjk, hm, Nat.cast_add, Nat.cast_one]
    rw [hcast, twoSiteKet_def]
  · have heq : j = k := by omega
    subst heq
    have hndvd : ¬ (mkPrime 3 Nat.prime_three : ℕ) ∣
        (((2 : ℕ+) ^ j * (3 : ℕ+) ^ (j - j) : ℕ+) : ℕ) := by
      simpa [mkPrime, PNat.mul_coe] using (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mp
        ((by decide : Nat.Coprime 3 2).pow_right j)
    rw [twoSiteKet_def, annihilCore_single_of_not_dvd (mkPrime 3 Nat.prime_three) hndvd]
    simp

/-- Action of $\hat{a}_3^\dagger$ on the two-site ket $|j\rangle|k-j\rangle$. -/
theorem createCore_three_twoSiteKet {j k : ℕ} (hjk : j ≤ k) :
    createCore ⟨3, Nat.prime_three⟩ (twoSiteKet j k) =
      (Real.sqrt (k - j + 1 : ℕ) : ℂ) • twoSiteKet j (k + 1) := by
  change createCore (mkPrime 3 Nat.prime_three) (twoSiteKet j k) = _
  have hsub : k + 1 - j = (k - j) + 1 := by omega
  rw [twoSiteKet_def, createCore_single (mkPrime 3 Nat.prime_three),
    primeMult_twoSite_three j (k - j)]
  have hcast : ((k - j : ℕ) : ℝ) + 1 = ((k - j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [hcast, twoSiteKet_def, hsub]
  congr 1
  congr 1
  apply PNat.coe_injective
  simp only [PNat.mul_coe, Nat.Primes.coe_pnat_nat, PNat.pow_coe, PNat.val_ofNat]
  change 2 ^ j * 3 ^ (k - j) * 3 = 2 ^ j * 3 ^ (k - j + 1)
  rw [pow_succ]
  ring

end Papers.arxiv_2106_09324
