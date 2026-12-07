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

public import PaperLib.Topology.Algebra.PontryaginDual.InfiniteTorusHaar
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.Rat.Encodable
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Harmonic Analysis on the Multiplicative Group of Positive Rationals

This module formalizes Subsection 4.1 of A. P. Sowa and J. Fransson,
*Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`):

1. **Positive rationals $\mathbb{Q}_+$ (`PosRat`)**: `Units.posSubgroup ℚ`, embedding of `ℕ+`
   and `Nat.Primes`, prime-exponent factorization `posRatExp : PosRat → (Nat.Primes →₀ ℤ)`,
   isomorphism `posRatEquivFinsupp : PosRat ≃* Multiplicative (Nat.Primes →₀ ℤ)`, and the
   characterization `isPnat_iff_nonneg_posRatExp` of `ℕ+` by nonnegative exponents.
2. **Dual torus $\widehat{\mathbb{Q}}_+$ and Haar measure $d\vec{\mu}$**:
   `DualTorus := Nat.Primes → Circle`, normalized product Haar probability measure
   `dVecMu := TauCeti.haarProb DualTorus` with cylinder formula `dVecMu_cylinder`,
   multiplicative characters `posRatChar` and angle parametrization `dualTorusCharOfTheta`,
   the $\theta_p$ change-of-variables normalization integral, Pontryagin dual identifications
   `posRatEquivPontryaginDualTorus` and `dualTorusEquivPontryaginDualPosRat`, and character
   orthogonality `integral_posRatChar_eq_ite`.
3. **Fourier transform
   $\ell_2(\mathbb{Q}_+) \simeq_{\mathbb{C}} L_2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$**:
   the orthonormal basis `torusCharBasis`, isometric Fourier equivalence `fourierPosRatEquiv`
   (plus conjugate convention `fourierTransformConj`), explicit finite-support and $\ell^1$ Parseval
   identities, multiplication/translation identities `fourierPosRat_mulTranslate` and
   `leftTranslateLp_fourierPosRatEquiv_symm`, and non-square-integrability of characters on
   $\mathbb{Q}_+$.

## Source correspondence

From `Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`, Section 4.1, lines 311–415):
- Eq. `(\ref{rationals})`: `posRatExp`, `posRatEquivFinsupp`, `posRat_eq_prod_posRatOfPrime`.
- Eq. `(\ref{mult_chi})` and lines 327–342: `dVecMu_cylinder`, `posRatChar`,
  `dualTorusCharOfTheta`, `integral_prime_cpow_eq_integral_mu`, `integral_prime_cpow_eq_ite`.
- Eqs. `(\ref{FT_def1})`, `(\ref{FT_Inv_def1})`, `(\ref{FT_def2})`, `(\ref{intexp})`:
  `integral_posRatChar_eq_ite`, `torusCharBasis`, `fourierPosRatEquiv`, `fourierPosRatInv_apply`,
  `fourierTransformConj`, `fourierTransformConj_symm_apply`.
- Eqs. `(\ref{mult})`, `(\ref{shift})`, `(\ref{l2_Q_+})`, lines 368 and 403–414:
  `fourierPosRat_mulTranslate`, `leftTranslateLp_fourierPosRatEquiv_symm`,
  `leftTranslateLp_fourierTransformConj_symm`, `not_memℓp_posRatChar`,
  `norm_fourierPosRatEquiv`, `integral_norm_sq_fourierPoly`, `integral_norm_sq_tsum_posRatChar`.

## Formalization Notes

Equations `(\ref{FT_def1})` and `(\ref{FT_def2})` differ by conjugation of characters
($\chi \mapsto \chi^{-1}$): `(\ref{mult})` holds verbatim under `(\ref{FT_def2})` (and acquires
$\chi(u)$ instead of $\chi(u^{-1})$ under `(\ref{FT_def1})`), while `(\ref{shift})` holds verbatim
under `(\ref{FT_def1})` (and acquires $\chi_{\vec{\nu}}(w)^*$ for $\vec{\mu} \mapsto \vec{\mu} -
\vec{\nu}$, or $\chi_{\vec{\nu}}(w)$ for $\vec{\mu} \mapsto \vec{\mu} + \vec{\nu}$, under
`(\ref{FT_def2})`). Both conventions and their exact intertwining identities are proved below.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real

namespace Papers.arxiv_2106_09324

/-! ### 1. Multiplicative Group of Positive Rationals `PosRat` -/

section PositiveRationals

/-- The multiplicative group of positive rationals $\mathbb{Q}_+$, modeled as the positive
subgroup `Units.posSubgroup ℚ` of `ℚˣ`. -/
abbrev PosRat : Type := Units.posSubgroup ℚ

/-- Underlying rational value of an element of `PosRat`. -/
def posRatVal (w : PosRat) : ℚ := ((w : ℚˣ) : ℚ)

/-- Definitional formula for `posRatVal`. -/
theorem posRatVal_def : posRatVal = fun w : PosRat ↦ ((w : ℚˣ) : ℚ) := by rfl

/-- Every element of `PosRat` has strictly positive rational value. -/
theorem posRatVal_pos (w : PosRat) : 0 < posRatVal w := w.2

/-- Every element of `PosRat` has nonzero rational value. -/
theorem posRatVal_ne_zero (w : PosRat) : posRatVal w ≠ 0 := (posRatVal_pos w).ne'

/-- Coercion to `ℚ` is injective on `PosRat`. -/
theorem posRatVal_injective : Function.Injective posRatVal := fun _ _ h ↦
  Subtype.ext (Units.ext h)

@[simp]
theorem posRatVal_one : posRatVal 1 = 1 := by rfl

@[simp]
theorem posRatVal_mul (u v : PosRat) : posRatVal (u * v) = posRatVal u * posRatVal v := by rfl

@[simp]
theorem posRatVal_inv (w : PosRat) : posRatVal w⁻¹ = (posRatVal w)⁻¹ := by
  change (((w⁻¹ : PosRat) : ℚˣ) : ℚ) = _
  rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val]
  rfl

@[simp]
theorem posRatVal_div (u v : PosRat) : posRatVal (u / v) = posRatVal u / posRatVal v := by
  rw [div_eq_mul_inv, posRatVal_mul, posRatVal_inv, div_eq_mul_inv]

@[simp]
theorem posRatVal_pow (w : PosRat) (n : ℕ) : posRatVal (w ^ n) = posRatVal w ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, posRatVal_mul, ih, pow_succ]

@[simp]
theorem posRatVal_zpow (w : PosRat) (k : ℤ) : posRatVal (w ^ k) = posRatVal w ^ k := by
  induction k using Int.negInduction with
  | nat n => simp
  | neg n => simp [zpow_neg]

/-- `PosRat` is countable. -/
theorem countable_posRat : Countable PosRat :=
  Function.Injective.countable posRatVal_injective

/-- Canonical monoid embedding `ℕ+ →* PosRat`. -/
def posRatOfPNat : ℕ+ →* PosRat where
  toFun n := ⟨Units.mk0 (n : ℚ) (Nat.cast_ne_zero.mpr n.ne_zero), by
    rw [Units.mem_posSubgroup, Units.val_mk0]
    exact Nat.cast_pos.mpr n.pos⟩
  map_one' := by apply posRatVal_injective; simp [posRatVal]
  map_mul' m n := by apply posRatVal_injective; simp [posRatVal]

/-- Evaluation of `posRatVal` on `posRatOfPNat n`. -/
@[simp]
theorem posRatVal_posRatOfPNat (n : ℕ+) : posRatVal (posRatOfPNat n) = (n : ℚ) := by rfl

/-- `posRatOfPNat` is injective. -/
theorem posRatOfPNat_injective : Function.Injective posRatOfPNat := fun m n h ↦ by
  have hq : (m : ℚ) = (n : ℚ) := by
    simpa only [posRatVal_posRatOfPNat] using congrArg posRatVal h
  exact PNat.coe_inj.mp (Nat.cast_injective hq)

/-- `PosRat` is infinite, via the embedding of `ℕ+`. -/
theorem infinite_posRat : Infinite PosRat :=
  Infinite.of_injective posRatOfPNat posRatOfPNat_injective

/-- Embed a prime `p : Nat.Primes` into `PosRat`. -/
def posRatOfPrime (p : Nat.Primes) : PosRat := posRatOfPNat (p : ℕ+)

/-- Definitional formula for `posRatOfPrime`. -/
theorem posRatOfPrime_def (p : Nat.Primes) : posRatOfPrime p = posRatOfPNat (p : ℕ+) := by rfl

/-- Evaluation of `posRatVal` on `posRatOfPrime p`. -/
@[simp]
theorem posRatVal_posRatOfPrime (p : Nat.Primes) : posRatVal (posRatOfPrime p) = ((p : ℕ) : ℚ) :=
  by rfl

/-- `posRatOfPrime` is injective. -/
theorem posRatOfPrime_injective : Function.Injective posRatOfPrime :=
  fun _ _ h ↦ Nat.Primes.coe_pnat_injective (posRatOfPNat_injective h)

/-- The finitely supported prime-exponent vector `(a_p(w))_{p ∈ 𝓟} : Nat.Primes →₀ ℤ` of a
positive rational `w : PosRat`, defined as the numerator prime factorization minus the denominator
prime factorization restricted to `Nat.Primes`. -/
def posRatExp (w : PosRat) : Nat.Primes →₀ ℤ :=
  (((posRatVal w).num.natAbs.factorization.mapRange Int.ofNat rfl).comapDomain
      Subtype.val Nat.Primes.coe_nat_injective.injOn) -
    (((posRatVal w).den.factorization.mapRange Int.ofNat rfl).comapDomain
      Subtype.val Nat.Primes.coe_nat_injective.injOn)

/-- Pointwise evaluation of `posRatExp` at a prime `p`. -/
theorem posRatExp_apply (w : PosRat) (p : Nat.Primes) :
    posRatExp w p =
      ((posRatVal w).num.natAbs.factorization (p : ℕ) : ℤ) -
        ((posRatVal w).den.factorization (p : ℕ) : ℤ) := by
  rfl

/-- Agreement of `posRatExp w p` with Mathlib's `padicValRat`. -/
theorem posRatExp_eq_padicValRat (w : PosRat) (p : Nat.Primes) :
    posRatExp w p = padicValRat (p : ℕ) (posRatVal w) := by
  have hq : 0 < posRatVal w := posRatVal_pos w
  have hnum_pos : 0 < (posRatVal w).num := Rat.num_pos.mpr hq
  have hnum_natAbs : ((posRatVal w).num.natAbs : ℤ) = (posRatVal w).num :=
    Int.natAbs_of_nonneg hnum_pos.le
  rw [posRatExp_apply, padicValRat.multiplicity_sub_multiplicity,
    Nat.factorization_def _ p.prop, Nat.factorization_def _ p.prop, ← hnum_natAbs,
    Int.natCast_multiplicity (p : ℕ) (posRatVal w).num.natAbs]
  simp only [Int.natAbs_natCast]

/-- At `w = 1`, all prime exponents vanish. -/
@[simp]
theorem posRatExp_one : posRatExp 1 = 0 := by
  ext p
  simp [posRatExp_apply]

/-- Prime exponents convert multiplication in `PosRat` into addition in `Nat.Primes →₀ ℤ`. -/
@[simp]
theorem posRatExp_mul (u v : PosRat) : posRatExp (u * v) = posRatExp u + posRatExp v := by
  ext p
  have : Fact (p : ℕ).Prime := ⟨p.prop⟩
  rw [Finsupp.add_apply, posRatExp_eq_padicValRat, posRatExp_eq_padicValRat,
    posRatExp_eq_padicValRat, posRatVal_mul,
    padicValRat.mul (posRatVal_ne_zero u) (posRatVal_ne_zero v)]

/-- Prime exponents negate under inversion in `PosRat`. -/
@[simp]
theorem posRatExp_inv (w : PosRat) : posRatExp w⁻¹ = -posRatExp w := by
  have h := posRatExp_mul w w⁻¹
  rw [mul_inv_cancel, posRatExp_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

private lemma posRatExp_pow (w : PosRat) (n : ℕ) : posRatExp (w ^ n) = (n : ℤ) • posRatExp w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, posRatExp_mul, ih, Nat.cast_succ, add_smul, one_smul]

/-- Prime exponents scale under integer powers in `PosRat`. -/
@[simp]
theorem posRatExp_zpow (w : PosRat) (k : ℤ) : posRatExp (w ^ k) = k • posRatExp w := by
  induction k using Int.negInduction with
  | nat n => exact posRatExp_pow w n
  | neg n =>
    rw [zpow_neg, posRatExp_inv, neg_smul, zpow_natCast, posRatExp_pow]

private def posRatExpHom : PosRat →* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun w := Multiplicative.ofAdd (posRatExp w)
  map_one' := by simp
  map_mul' u v := by simp

/-- Prime exponents of a positive integer `n : ℕ+` embedded in `PosRat`. -/
@[simp]
theorem posRatExp_posRatOfPNat (n : ℕ+) (p : Nat.Primes) :
    posRatExp (posRatOfPNat n) p = ((n : ℕ).factorization (p : ℕ) : ℤ) := by
  rw [posRatExp_apply, posRatVal_posRatOfPNat]
  simp

/-- The prime exponent vector of a prime `p : Nat.Primes` is the single-point vector `e_p`. -/
@[simp]
theorem posRatExp_posRatOfPrime (p : Nat.Primes) :
    posRatExp (posRatOfPrime p) = Finsupp.single p 1 := by
  ext q
  rw [posRatOfPrime_def, posRatExp_posRatOfPNat, Nat.Primes.coe_pnat_nat,
    p.prop.factorization, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h : p = q
  · subst h; simp
  · have hpq : (p : ℕ) ≠ (q : ℕ) := fun hc ↦ h (Subtype.ext hc)
    simp [h, hpq]

private lemma posRatVal_prod_posRatOfPrime_of_nat (n : ℕ) (hn : n ≠ 0) :
    let e : Nat.Primes →₀ ℤ :=
      (n.factorization.mapRange Int.ofNat rfl).comapDomain Subtype.val
        Nat.Primes.coe_nat_injective.injOn
    posRatVal (e.prod fun p k ↦ posRatOfPrime p ^ k) = (n : ℚ) := by
  intro e
  have he_apply : ∀ p : Nat.Primes, e p = (n.factorization (p : ℕ) : ℤ) := fun _ ↦ rfl
  have hval : posRatVal (e.prod fun p k ↦ posRatOfPrime p ^ k) =
      ∏ p ∈ e.support, ((p : ℕ) : ℚ) ^ e p := by
    rw [Finsupp.prod]
    induction e.support using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, posRatVal_mul, posRatVal_zpow, posRatVal_posRatOfPrime,
        Finset.prod_insert ha, ih]
  have hprod_nat : (∏ p ∈ e.support, (p : ℕ) ^ n.factorization (p : ℕ)) = n := by
    have hbij : ∏ p ∈ e.support, (p : ℕ) ^ n.factorization (p : ℕ) =
        ∏ q ∈ n.primeFactors, q ^ n.factorization q := by
      refine Finset.prod_bij (fun p _ ↦ (p : ℕ)) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
        (fun _ _ ↦ rfl)
      · intro p hp
        rw [Finsupp.mem_support_iff, he_apply, Int.natCast_ne_zero] at hp
        exact (Nat.mem_primeFactors).mpr ⟨p.prop, Nat.dvd_of_factorization_pos hp, hn⟩
      · intro q hq
        have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
        let Q : Nat.Primes := ⟨q, hqp⟩
        refine ⟨Q, ?_, rfl⟩
        rw [Finsupp.mem_support_iff, he_apply, Int.natCast_ne_zero]
        exact Finsupp.mem_support_iff.mp hq
    rw [hbij]
    exact Nat.prod_factorization_pow_eq_self hn
  have hcast : (∏ p ∈ e.support, ((p : ℕ) : ℚ) ^ e p) =
      ((∏ p ∈ e.support, (p : ℕ) ^ n.factorization (p : ℕ) : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [he_apply, zpow_natCast, Nat.cast_pow]
  rw [hval, hcast, hprod_nat]

/-- **Prime factorization isomorphism**
$\mathbb{Q}_+ \simeq \bigoplus_{p \in \mathcal{P}} \mathbb{Z}$. -/
def posRatEquivFinsupp : PosRat ≃* Multiplicative (Nat.Primes →₀ ℤ) where
  toFun w := Multiplicative.ofAdd (posRatExp w)
  invFun e := (Multiplicative.toAdd e).prod fun p k ↦ posRatOfPrime p ^ k
  left_inv w := by
    apply posRatVal_injective
    let e₁ : Nat.Primes →₀ ℤ :=
      ((posRatVal w).num.natAbs.factorization.mapRange Int.ofNat rfl).comapDomain
        Subtype.val Nat.Primes.coe_nat_injective.injOn
    let e₂ : Nat.Primes →₀ ℤ :=
      ((posRatVal w).den.factorization.mapRange Int.ofNat rfl).comapDomain
        Subtype.val Nat.Primes.coe_nat_injective.injOn
    have he : posRatExp w = e₁ + (-e₂) := by
      change e₁ - e₂ = e₁ + (-e₂)
      exact sub_eq_add_neg e₁ e₂
    have hprod_add : (posRatExp w).prod (fun p k ↦ posRatOfPrime p ^ k) =
        (e₁.prod fun p k ↦ posRatOfPrime p ^ k) * ((-e₂).prod fun p k ↦ posRatOfPrime p ^ k) := by
      rw [he]
      exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun p a b ↦ zpow_add _ a b)
    have hprod_neg : ((-e₂).prod fun p k ↦ posRatOfPrime p ^ k) =
        (e₂.prod fun p k ↦ posRatOfPrime p ^ k)⁻¹ := by
      have h0 : ((-e₂).prod fun p k ↦ posRatOfPrime p ^ k) *
          (e₂.prod fun p k ↦ posRatOfPrime p ^ k) = 1 := by
        rw [← Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun p a b ↦ zpow_add _ a b),
          neg_add_cancel, Finsupp.prod_zero_index]
      exact eq_inv_of_mul_eq_one_left h0
    have hq_pos : 0 < posRatVal w := posRatVal_pos w
    have hnum_ne : (posRatVal w).num.natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr (Rat.num_pos.mpr hq_pos).ne'
    have hden_ne : (posRatVal w).den ≠ 0 := Rat.den_nz _
    have hnum_int : ((posRatVal w).num.natAbs : ℤ) = (posRatVal w).num :=
      Int.natAbs_of_nonneg (Rat.num_pos.mpr hq_pos).le
    have hnum_eq : ((posRatVal w).num.natAbs : ℚ) = ((posRatVal w).num : ℚ) := by
      rw [← Int.cast_natCast, hnum_int]
    change posRatVal ((posRatExp w).prod fun p k ↦ posRatOfPrime p ^ k) = posRatVal w
    rw [hprod_add, hprod_neg, posRatVal_mul, posRatVal_inv,
      posRatVal_prod_posRatOfPrime_of_nat _ hnum_ne,
      posRatVal_prod_posRatOfPrime_of_nat _ hden_ne,
      hnum_eq, ← div_eq_mul_inv, Rat.num_div_den]
  right_inv e := by
    apply Multiplicative.toAdd.injective
    change posRatExp ((Multiplicative.toAdd e).prod fun p k ↦ posRatOfPrime p ^ k) =
      Multiplicative.toAdd e
    have hhom : posRatExp ((Multiplicative.toAdd e).prod fun p k ↦ posRatOfPrime p ^ k) =
        (Multiplicative.toAdd e).sum fun p k ↦ k • posRatExp (posRatOfPrime p) := by
      have heq := map_finsuppProd posRatExpHom (Multiplicative.toAdd e)
        (fun p k ↦ posRatOfPrime p ^ k)
      change Multiplicative.ofAdd (posRatExp _) =
        (Multiplicative.toAdd e).prod
          (fun p k ↦ Multiplicative.ofAdd (posRatExp (posRatOfPrime p ^ k)))
        at heq
      have heq' := congrArg Multiplicative.toAdd heq
      rw [toAdd_ofAdd] at heq'
      conv_rhs at heq' => rw [Finsupp.prod, toAdd_prod]
      simp only [toAdd_ofAdd, posRatExp_zpow] at heq'
      exact heq'
    rw [hhom]
    simp_rw [posRatExp_posRatOfPrime, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact Finsupp.sum_single (Multiplicative.toAdd e)
  map_mul' u v := by
    rw [posRatExp_mul, ofAdd_add]

/-- Forward application formula for `posRatEquivFinsupp`. -/
@[simp]
theorem posRatEquivFinsupp_apply (w : PosRat) :
    posRatEquivFinsupp w = Multiplicative.ofAdd (posRatExp w) := by rfl

/-- Explicit product formula for `posRatEquivFinsupp.symm`. -/
theorem posRatEquivFinsupp_symm_eq_prod (e : Multiplicative (Nat.Primes →₀ ℤ)) :
    posRatEquivFinsupp.symm e = (Multiplicative.toAdd e).prod fun p k ↦ posRatOfPrime p ^ k := by
  rfl

/-- Prime-power decomposition of a positive rational:
$w = \prod_{p \in \mathcal{P}} p^{a_p(w)}$. -/
theorem posRat_eq_prod_posRatOfPrime (w : PosRat) :
    w = (posRatExp w).prod fun p k ↦ posRatOfPrime p ^ k :=
  (posRatEquivFinsupp.left_inv w).symm

/-- Positive integers `ℕ+` inside `PosRat` are precisely the positive rationals with
nonnegative prime exponents at every prime. -/
theorem isPnat_iff_nonneg_posRatExp (w : PosRat) :
    w ∈ Set.range posRatOfPNat ↔ ∀ p : Nat.Primes, 0 ≤ posRatExp w p := by
  constructor
  · rintro ⟨n, rfl⟩ p
    rw [posRatExp_posRatOfPNat]
    exact Int.natCast_nonneg _
  · intro hnonneg
    have hden_eq_one : (posRatVal w).den = 1 := by
      by_contra hne1
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
      have : Fact p.Prime := ⟨hp_prime⟩
      let P : Nat.Primes := ⟨p, hp_prime⟩
      have hnum_not_dvd : ¬ p ∣ (posRatVal w).num.natAbs := fun hd ↦
        hp_prime.not_dvd_one ((posRatVal w).reduced ▸ Nat.dvd_gcd hd hp_dvd)
      have hnum_zero : (posRatVal w).num.natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_dvd hnum_not_dvd
      have hden_pos : 0 < (posRatVal w).den.factorization p := by
        rw [Nat.factorization_def _ hp_prime]
        exact one_le_multiplicity_of_dvd (Rat.den_nz _) hp_dvd
      have hneg := hnonneg P
      rw [posRatExp_apply, show (P : ℕ) = p from rfl, hnum_zero, Nat.cast_zero, zero_sub] at hneg
      omega
    have hnum_pos : 0 < (posRatVal w).num := Rat.num_pos.mpr (posRatVal_pos w)
    have hnum_nat_pos : 0 < (posRatVal w).num.natAbs := Int.natAbs_pos.mpr hnum_pos.ne'
    let m : ℕ+ := ⟨(posRatVal w).num.natAbs, hnum_nat_pos⟩
    refine ⟨m, posRatVal_injective ?_⟩
    rw [posRatVal_posRatOfPNat]
    have hnum_eq : ((posRatVal w).num.natAbs : ℤ) = (posRatVal w).num :=
      Int.natAbs_of_nonneg hnum_pos.le
    calc ((m : ℕ) : ℚ)
        = ((posRatVal w).num : ℚ) := by
          rw [← Int.cast_natCast]
          exact congrArg (Int.cast : ℤ → ℚ) hnum_eq
      _ = ((posRatVal w).num : ℚ) / (((posRatVal w).den : ℕ) : ℚ) := by
          rw [hden_eq_one, Nat.cast_one, div_one]
      _ = posRatVal w := Rat.num_div_den _

end PositiveRationals

/-! ### 2. Dual Torus `DualTorus`, Haar Measure `dVecMu`, and Multiplicative Characters -/

section DualTorusAndHaar

/-- The infinite-dimensional compact torus $\widehat{\mathbb{Q}}_+ = \prod_{p \in \mathcal{P}} U(1)$
dual to $\mathbb{Q}_+$. -/
abbrev DualTorus : Type := Nat.Primes → Circle

/-- Normalized product Haar probability measure $d\vec{\mu}$ on `DualTorus`. -/
abbrev dVecMu : Measure DualTorus := TauCeti.haarProb DualTorus

/-- Total Haar probability mass $d\vec{\mu}(\widehat{\mathbb{Q}}_+) = 1$. -/
theorem dVecMu_univ : dVecMu Set.univ = 1 := measure_univ

/-- Cylinder-box measure factorization for `dVecMu` on finitely supported product boxes. -/
theorem dVecMu_cylinder {s : Finset Nat.Primes} {t : Nat.Primes → Set Circle}
    (ht : ∀ p ∈ s, MeasurableSet (t p)) :
    dVecMu (Set.pi (s : Set Nat.Primes) t) = ∏ p ∈ s, TauCeti.haarProb Circle (t p) :=
  PontryaginDual.haarProb_pi_cylinder ht

/-- Completely multiplicative character `PosRat →* Circle` attached to a point `χ : DualTorus`
via $\chi(w) = \prod_{p \in \mathcal{P}} \chi_p^{a_p(w)}$. -/
def posRatChar (χ : DualTorus) : PosRat →* Circle where
  toFun w := (posRatExp w).prod fun p k ↦ χ p ^ k
  map_one' := by simp
  map_mul' u v := by
    simp only [posRatExp_mul]
    exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _) (fun p a b ↦ zpow_add (χ p) a b)

/-- Definitional formula for `posRatChar`. -/
theorem posRatChar_def (χ : DualTorus) (w : PosRat) :
    posRatChar χ w = (posRatExp w).prod fun p k ↦ χ p ^ k := by rfl

/-- Evaluation of `posRatChar χ` on a prime `p` recovers the coordinate `χ p`. -/
@[simp]
theorem posRatChar_posRatOfPrime (χ : DualTorus) (p : Nat.Primes) :
    posRatChar χ (posRatOfPrime p) = χ p := by
  change (posRatExp (posRatOfPrime p)).prod (fun q k ↦ χ q ^ k) = χ p
  rw [posRatExp_posRatOfPrime, Finsupp.prod_single_index (zpow_zero _), zpow_one]

/-- Identity dual character evaluates to `1` everywhere on `PosRat`. -/
@[simp]
theorem posRatChar_one_dual (w : PosRat) : posRatChar 1 w = 1 := by
  rw [posRatChar_def, Finsupp.prod]
  exact Finset.prod_eq_one fun p _ ↦ one_zpow _

/-- Pointwise multiplication in `DualTorus` multiplies the corresponding characters on `PosRat`. -/
@[simp]
theorem posRatChar_mul_dual (χ ν : DualTorus) (w : PosRat) :
    posRatChar (χ * ν) w = posRatChar χ w * posRatChar ν w := by
  simp only [posRatChar_def, Finsupp.prod, Pi.mul_apply, mul_zpow]
  exact Finset.prod_mul_distrib

/-- Inversion in `DualTorus` conjugates/inverts the corresponding characters on `PosRat`. -/
@[simp]
theorem posRatChar_inv_dual (χ : DualTorus) (w : PosRat) :
    posRatChar χ⁻¹ w = (posRatChar χ w)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← posRatChar_mul_dual, inv_mul_cancel, posRatChar_one_dual]

/-- Agreement between `posRatChar χ w` and `PontryaginDual.piCircleMonomial (posRatExp w) χ`. -/
theorem posRatChar_eq_piCircleMonomial (χ : DualTorus) (w : PosRat) :
    posRatChar χ w = PontryaginDual.piCircleMonomial (posRatExp w) χ := by
  rw [posRatChar_def, PontryaginDual.piCircleMonomial_apply]

/-- Angle parametrization `θ ↦ (p ↦ p^{i θ_p}) = Circle.exp (θ_p log p)` of `DualTorus`. -/
def dualTorusCharOfTheta (θ : Nat.Primes → ℝ) : DualTorus :=
  fun p ↦ Circle.exp (θ p * Real.log (p : ℝ))

/-- Definitional formula for `dualTorusCharOfTheta`. -/
theorem dualTorusCharOfTheta_def :
    dualTorusCharOfTheta = fun (θ : Nat.Primes → ℝ) (p : Nat.Primes) ↦
      Circle.exp (θ p * Real.log (p : ℝ)) := by
  rfl

/-- Evaluation of `dualTorusCharOfTheta` at a prime `p`. -/
@[simp]
theorem dualTorusCharOfTheta_apply (θ : Nat.Primes → ℝ) (p : Nat.Primes) :
    dualTorusCharOfTheta θ p = Circle.exp (θ p * Real.log (p : ℝ)) := by rfl

/-- Equivalence between `dualTorusCharOfTheta θ p` and the complex power $p^{i \theta_p}$. -/
theorem coe_dualTorusCharOfTheta_apply_eq_cpow (θ : Nat.Primes → ℝ) (p : Nat.Primes) :
    (dualTorusCharOfTheta θ p : ℂ) = ((p : ℕ) : ℂ) ^ (Complex.I * (θ p : ℂ)) := by
  have hp_pos : (0 : ℝ) < (p : ℕ) := Nat.cast_pos.mpr p.prop.pos
  have hpC_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  rw [dualTorusCharOfTheta_apply, Circle.coe_exp, Complex.cpow_def_of_ne_zero hpC_ne]
  have hlog : Complex.log ((p : ℕ) : ℂ) = (Real.log (p : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hp_pos.le]
  rw [hlog]
  congr 1
  push_cast
  ring

/-- Rescaled circle-coordinate form $\chi(p) = e^{2\pi i \mu_p}$ with
$\mu_p = \theta_p \log p / (2\pi)$. -/
theorem dualTorusCharOfTheta_apply_eq_exp_mu (θ : Nat.Primes → ℝ) (p : Nat.Primes) :
    dualTorusCharOfTheta θ p =
      Circle.exp (2 * Real.pi * (θ p * Real.log (p : ℝ) / (2 * Real.pi))) := by
  rw [dualTorusCharOfTheta_apply]
  congr 1
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  field_simp [h2pi]

/-- Change-of-variables identity $\frac{\log p}{2\pi} \int_0^{2\pi / \log p} p^{i k \theta}\,d\theta
= \int_0^1 e^{2\pi i k \mu}\,d\mu$. -/
theorem integral_prime_cpow_eq_integral_mu (p : Nat.Primes) (k : ℤ) :
    ((Real.log (p : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi / Real.log (p : ℝ)),
          ((p : ℕ) : ℂ) ^ (Complex.I * (k : ℂ) * (θ : ℂ)) =
      ∫ μ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (μ : ℂ)) := by
  have hp_gt1 : (1 : ℝ) < (p : ℕ) := Nat.one_lt_cast.mpr p.prop.one_lt
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos hp_gt1
  have hp_pos : (0 : ℝ) < (p : ℕ) := by linarith
  have hpC_ne : ((p : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.prop.ne_zero
  let c : ℝ := Real.log (p : ℝ) / (2 * Real.pi)
  have hc_pos : 0 < c := div_pos hlog_pos Real.two_pi_pos
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hintegrand : ∀ θ : ℝ, ((p : ℕ) : ℂ) ^ (Complex.I * (k : ℂ) * (θ : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((c * θ : ℝ) : ℂ)) := fun θ ↦ by
    rw [Complex.cpow_def_of_ne_zero hpC_ne]
    have hlogC : Complex.log ((p : ℕ) : ℂ) = (Real.log (p : ℝ) : ℂ) := by
      simp [Complex.ofReal_log hp_pos.le]
    rw [hlogC]
    congr 1
    simp only [c, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_ofNat]
    have h2piC : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [h2piC]
  simp_rw [hintegrand]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun μ : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (μ : ℂ)))
    (a := (0 : ℝ)) (b := 2 * Real.pi / Real.log (p : ℝ)) hc_ne
  rw [hcomp, mul_zero, show c * (2 * Real.pi / Real.log (p : ℝ)) = 1 by
    dsimp [c]; field_simp [hlog_pos.ne', Real.two_pi_pos.ne']]
  change (c : ℂ) * ((c⁻¹ : ℝ) • _) = _
  rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_ne,
    Complex.ofReal_one, one_mul]

/-- Orthogonality of 1D circle harmonics $\int_0^1 e^{2\pi i k \mu}\,d\mu = \delta_{k,0}$. -/
theorem integral_exp_two_pi_I_mul_int (k : ℤ) :
    ∫ μ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (μ : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · let c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hk
    have hcalc := integral_exp_mul_complex (a := (0 : ℝ)) (b := 1) hc
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.ofReal_one, mul_one]
      at hcalc
    have hexp1 : Complex.exp c = 1 := by
      have hmul : c = (k : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [c]; ring
      rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
    change (∫ μ in (0 : ℝ)..1, Complex.exp (c * (μ : ℂ))) = 0
    rw [hcalc, hexp1, sub_self, zero_div]

/-- Normalization integral for the prime-logarithm coordinate $\theta_p$. -/
theorem integral_prime_cpow_eq_ite (p : Nat.Primes) (k : ℤ) :
    ((Real.log (p : ℝ) / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi / Real.log (p : ℝ)),
          ((p : ℕ) : ℂ) ^ (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then (1 : ℂ) else 0 :=
  (integral_prime_cpow_eq_integral_mu p k).trans (integral_exp_two_pi_I_mul_int k)

/-- Multiplicative isomorphism `PosRat ≃* PontryaginDual DualTorus`, combining
`posRatEquivFinsupp` with `PontryaginDual.finsuppIntEquivPiCircle Nat.Primes`. -/
def posRatEquivPontryaginDualTorus : PosRat ≃* PontryaginDual DualTorus :=
  let _ : TopologicalSpace (Multiplicative (Nat.Primes →₀ ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Nat.Primes →₀ ℤ)) := ⟨rfl⟩
  posRatEquivFinsupp.trans (PontryaginDual.finsuppIntEquivPiCircle Nat.Primes).toMulEquiv

/-- Evaluation of `posRatEquivPontryaginDualTorus w` at `χ : DualTorus` is `posRatChar χ w`. -/
@[simp]
theorem posRatEquivPontryaginDualTorus_apply (w : PosRat) (χ : DualTorus) :
    posRatEquivPontryaginDualTorus w χ = posRatChar χ w := by
  let _ : TopologicalSpace (Multiplicative (Nat.Primes →₀ ℤ)) := ⊥
  have : DiscreteTopology (Multiplicative (Nat.Primes →₀ ℤ)) := ⟨rfl⟩
  rw [posRatEquivPontryaginDualTorus]
  change (PontryaginDual.finsuppIntEquivPiCircle Nat.Primes) (posRatEquivFinsupp w) χ =
    posRatChar χ w
  rw [posRatEquivFinsupp_apply, PontryaginDual.finsuppIntEquivPiCircle_apply, toAdd_ofAdd,
    posRatChar_def]

/-- `posRatEquivPontryaginDualTorus w` is `PontryaginDual.piCircleMonomial (posRatExp w)`. -/
theorem posRatEquivPontryaginDualTorus_eq_piCircleMonomial (w : PosRat) :
    posRatEquivPontryaginDualTorus w = PontryaginDual.piCircleMonomial (posRatExp w) :=
  PontryaginDual.ext fun χ ↦ by
    rw [posRatEquivPontryaginDualTorus_apply, posRatChar_eq_piCircleMonomial]

/-- Continuity of `χ ↦ posRatChar χ w` on `DualTorus`. -/
theorem continuous_posRatChar (w : PosRat) :
    Continuous fun χ : DualTorus ↦ posRatChar χ w := by
  simpa only [← posRatEquivPontryaginDualTorus_apply] using
    map_continuous (posRatEquivPontryaginDualTorus w)

/-- Positive rationals `PosRat` equipped with the discrete topology (`Units.posSubgroup ℚ` carries
the subspace Euclidean topology from `ℚ`). -/
@[ext]
structure DiscretePosRat where
  /-- Underlying element of `PosRat`. -/
  toPosRat : PosRat

instance instCommGroupDiscretePosRat : CommGroup DiscretePosRat where
  mul a b := ⟨a.toPosRat * b.toPosRat⟩
  one := ⟨1⟩
  inv a := ⟨a.toPosRat⁻¹⟩
  mul_assoc a b c := DiscretePosRat.ext (mul_assoc a.toPosRat b.toPosRat c.toPosRat)
  one_mul a := DiscretePosRat.ext (one_mul a.toPosRat)
  mul_one a := DiscretePosRat.ext (mul_one a.toPosRat)
  inv_mul_cancel a := DiscretePosRat.ext (inv_mul_cancel a.toPosRat)
  mul_comm a b := DiscretePosRat.ext (mul_comm a.toPosRat b.toPosRat)

@[simp]
theorem DiscretePosRat.toPosRat_one : (1 : DiscretePosRat).toPosRat = 1 := by rfl

@[simp]
theorem DiscretePosRat.toPosRat_mul (a b : DiscretePosRat) :
    (a * b).toPosRat = a.toPosRat * b.toPosRat := by rfl

@[simp]
theorem DiscretePosRat.toPosRat_inv (a : DiscretePosRat) :
    a⁻¹.toPosRat = a.toPosRat⁻¹ := by rfl

instance instTopologicalSpaceDiscretePosRat : TopologicalSpace DiscretePosRat := ⊥

instance instDiscreteTopologyDiscretePosRat : DiscreteTopology DiscretePosRat := ⟨rfl⟩

instance instIsTopologicalGroupDiscretePosRat : IsTopologicalGroup DiscretePosRat where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

instance instCountableDiscretePosRat : Countable DiscretePosRat :=
  have : Countable PosRat := countable_posRat
  Function.Injective.countable fun _ _ h ↦ DiscretePosRat.ext h

/-- Group isomorphism forgetting the discrete topology on `DiscretePosRat`. -/
def discretePosRatEquiv : DiscretePosRat ≃* PosRat where
  toFun := DiscretePosRat.toPosRat
  invFun := DiscretePosRat.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp]
theorem discretePosRatEquiv_apply (w : DiscretePosRat) :
    discretePosRatEquiv w = w.toPosRat := by
  rw [discretePosRatEquiv]; rfl

@[simp]
theorem discretePosRatEquiv_symm_apply (w : PosRat) :
    discretePosRatEquiv.symm w = ⟨w⟩ := by
  rw [discretePosRatEquiv]; rfl

/-- Topological group isomorphism `DualTorus ≃ₜ* PontryaginDual DiscretePosRat` identifying the
compact product torus $\widehat{\mathbb{Q}}_+$ with the Pontryagin dual of discrete
$\mathbb{Q}_+$. -/
def dualTorusEquivPontryaginDualPosRat : DualTorus ≃ₜ* PontryaginDual DiscretePosRat :=
  let dEquiv : DiscretePosRat ≃ₜ* PontryaginDual DualTorus :=
    { toMulEquiv := discretePosRatEquiv.trans posRatEquivPontryaginDualTorus
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let dFwd : DiscretePosRat →ₜ* PontryaginDual DualTorus :=
    ContinuousMonoidHom.toContinuousMonoidHom dEquiv
  let dInv : PontryaginDual DualTorus →ₜ* DiscretePosRat :=
    ContinuousMonoidHom.toContinuousMonoidHom dEquiv.symm
  let dualMapEquiv : PontryaginDual (PontryaginDual DualTorus) ≃ₜ* PontryaginDual DiscretePosRat :=
    { toFun := PontryaginDual.map dFwd
      invFun := PontryaginDual.map dInv
      left_inv Φ := PontryaginDual.ext fun η ↦ by
        simp only [PontryaginDual.map_apply]
        exact congrArg Φ (dEquiv.apply_symm_apply η)
      right_inv ψ := PontryaginDual.ext fun w ↦ by
        simp only [PontryaginDual.map_apply]
        exact congrArg ψ (dEquiv.symm_apply_apply w)
      map_mul' Φ₁ Φ₂ := PontryaginDual.ext fun w ↦ by
        simp [PontryaginDual.map_apply]
      continuous_toFun := (PontryaginDual.map dFwd).continuous
      continuous_invFun := (PontryaginDual.map dInv).continuous }
  (PontryaginDual.evalContinuousMulEquiv DualTorus).trans dualMapEquiv

/-- Evaluation of `dualTorusEquivPontryaginDualPosRat χ` at `w : DiscretePosRat` is
`posRatChar χ w.toPosRat`. -/
@[simp]
theorem dualTorusEquivPontryaginDualPosRat_apply (χ : DualTorus) (w : DiscretePosRat) :
    dualTorusEquivPontryaginDualPosRat χ w = posRatChar χ w.toPosRat := by
  rw [dualTorusEquivPontryaginDualPosRat]
  change (PontryaginDual.evalContinuousMulEquiv DualTorus χ)
      (posRatEquivPontryaginDualTorus (discretePosRatEquiv w)) = posRatChar χ w.toPosRat
  rw [PontryaginDual.evalContinuousMulEquiv_apply, discretePosRatEquiv_apply,
    posRatEquivPontryaginDualTorus_apply]

/-- Orthogonality of monomial characters on `DualTorus`:
$\int_{\widehat{\mathbb{Q}}_+} \chi(w)\,d\vec{\mu}(\chi) = \delta_{w,1}$. -/
theorem integral_posRatChar_eq_ite (w : PosRat) :
    ∫ χ : DualTorus, (posRatChar χ w : ℂ) ∂dVecMu = if w = 1 then 1 else 0 := by
  classical
  have hchar : (fun χ : DualTorus ↦ (posRatChar χ w : ℂ)) =
      fun χ : DualTorus ↦ (posRatEquivPontryaginDualTorus w χ : ℂ) := by
    ext χ
    rw [posRatEquivPontryaginDualTorus_apply]
  rw [hchar, PontryaginDual.integral_eq_ite]
  by_cases hw : w = 1
  · subst hw; simp
  · have hne : posRatEquivPontryaginDualTorus w ≠ 1 := by
      intro hc
      exact hw (posRatEquivPontryaginDualTorus.injective (hc.trans (map_one _).symm))
    simp [hw, hne]

/-- Orthonormality of monomial characters on `DualTorus`:
$\int_{\widehat{\mathbb{Q}}_+} \overline{\chi(u)}\,\chi(v)\,d\vec{\mu}(\chi) = \delta_{u,v}$. -/
theorem integral_conj_mul_posRatChar_eq_ite (u v : PosRat) :
    ∫ χ : DualTorus, star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ) ∂dVecMu =
      if u = v then 1 else 0 := by
  classical
  have heq : (fun χ : DualTorus ↦ star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ)) =
      fun χ : DualTorus ↦ (posRatChar χ (u⁻¹ * v) : ℂ) := by
    ext χ
    rw [map_mul, map_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]
    rfl
  rw [heq, integral_posRatChar_eq_ite]
  by_cases huv : u = v
  · subst huv; simp
  · have hne : u⁻¹ * v ≠ 1 := fun hc ↦ huv (inv_mul_eq_one.mp hc)
    simp [huv, hne]

end DualTorusAndHaar

/-! ### 3. Fourier Transform `l2PosRat ≃ₗᵢ[ℂ] L2DualTorus` -/

section FourierTransform

/-- The Hilbert space $\ell_2(\mathbb{Q}_+)$ of square-summable sequences on $\mathbb{Q}_+$. -/
abbrev l2PosRat : Type := lp (fun _ : PosRat ↦ ℂ) 2

/-- The Hilbert space $L_2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$ on the dual torus. -/
abbrev L2DualTorus : Type := Lp ℂ 2 dVecMu

private def lpCongrLeft {α β : Type*} (e : α ≃ β) :
    lp (fun _ : α ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : β ↦ ℂ) 2 where
  toFun f := ⟨fun b ↦ f (e.symm b), by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    exact (memℓp_gen_iff hpos).mpr
      ((e.symm.summable_iff (f := fun a ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp f).summable hpos))⟩
  invFun g := ⟨fun a ↦ g (e a), by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    exact (memℓp_gen_iff hpos).mpr
      ((e.summable_iff (f := fun b ↦ ‖g b‖ ^ (2 : ℝ≥0∞).toReal)).mpr
        ((lp.memℓp g).summable hpos))⟩
  left_inv f := lp.ext (funext fun a ↦ congrArg f (e.symm_apply_apply a))
  right_inv g := lp.ext (funext fun b ↦ congrArg g (e.apply_symm_apply b))
  map_add' _ _ := lp.ext rfl
  map_smul' _ _ := lp.ext rfl
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    apply Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _)
    dsimp only
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    exact e.symm.tsum_eq (fun a ↦ ‖f a‖ ^ (2 : ℝ≥0∞).toReal)

private lemma lpCongrLeft_apply {α β : Type*} (e : α ≃ β) (f : lp (fun _ : α ↦ ℂ) 2) (b : β) :
    lpCongrLeft e f b = f (e.symm b) := by
  rw [lpCongrLeft]; rfl

private lemma lpCongrLeft_single {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (a : α) (c : ℂ) :
    lpCongrLeft e (lp.single 2 a c) = lp.single 2 (e a) c := by
  ext b
  rw [lpCongrLeft_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  by_cases h : e.symm b = a
  · have hb : b = e a := e.symm_apply_eq.mp h
    simp [hb]
  · have h' : b ≠ e a := fun hc ↦ h (e.symm_apply_eq.mpr hc)
    simp [h, h']

/-- Point-mass orthonormal basis vector $\delta_w \in \ell_2(\mathbb{Q}_+)$ supported at
`w : PosRat`. -/
def deltaPosRat (w : PosRat) : l2PosRat := lp.single 2 w (1 : ℂ)

/-- Definitional formula for `deltaPosRat`. -/
theorem deltaPosRat_def (w : PosRat) :
    deltaPosRat w = lp.single 2 w (1 : ℂ) := by
  rw [deltaPosRat]

/-- Coordinate evaluation of `deltaPosRat u` at `w : PosRat`. -/
@[simp]
theorem deltaPosRat_apply (u w : PosRat) :
    deltaPosRat u w = if w = u then 1 else 0 := by
  rw [deltaPosRat_def, lp.single_apply, Pi.single_apply]

/-- Inner product with `deltaPosRat w` extracts the `w`-th coordinate in `l2PosRat`. -/
theorem inner_deltaPosRat_left (w : PosRat) (f : l2PosRat) :
    ⟪deltaPosRat w, f⟫_ℂ = f w := by
  rw [deltaPosRat_def, lp.inner_single_left]
  simp

/-- The family `deltaPosRat` is orthonormal in `l2PosRat`. -/
theorem orthonormal_deltaPosRat : Orthonormal ℂ deltaPosRat := by
  rw [orthonormal_iff_ite]
  intro u v
  rw [inner_deltaPosRat_left, deltaPosRat_apply]

/-- Unconditional `ℓ²` expansion $f = \sum_{w \in \mathbb{Q}_+} f(w)\,\delta_w$. -/
theorem hasSum_smul_deltaPosRat (f : l2PosRat) :
    HasSum (fun w : PosRat ↦ f w • deltaPosRat w) f := by
  have heq : (fun w : PosRat ↦ f w • deltaPosRat w) =
      fun w : PosRat ↦ lp.single 2 w (f w) := by
    ext w
    rw [deltaPosRat_def, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [heq]
  exact lp.hasSum_single ENNReal.ofNat_ne_top f

/-- Embed a finitely supported sequence `c : PosRat →₀ ℂ` into `l2PosRat`. -/
def l2OfFinsupp (c : PosRat →₀ ℂ) : l2PosRat := c.sum fun w a ↦ a • deltaPosRat w

/-- Definitional formula for `l2OfFinsupp`. -/
theorem l2OfFinsupp_def (c : PosRat →₀ ℂ) :
    l2OfFinsupp c = c.sum fun w a ↦ a • deltaPosRat w := by
  rw [l2OfFinsupp]

/-- Coordinate evaluation of `l2OfFinsupp c`. -/
@[simp]
theorem l2OfFinsupp_apply (c : PosRat →₀ ℂ) (w : PosRat) :
    l2OfFinsupp c w = c w := by
  rw [l2OfFinsupp_def, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ u ∈ c.support, (c u • deltaPosRat u) w = if w = u then c u else 0 := by
    intro u _
    rw [lp.coeFn_smul, Pi.smul_apply, deltaPosRat_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq]
  split_ifs with hw
  · rfl
  · exact (Finsupp.notMem_support_iff.mp hw).symm

@[simp]
theorem l2OfFinsupp_single (w : PosRat) (a : ℂ) :
    l2OfFinsupp (Finsupp.single w a) = a • deltaPosRat w := by
  ext u
  rw [l2OfFinsupp_apply, Finsupp.single_apply, lp.coeFn_smul, Pi.smul_apply,
    deltaPosRat_apply, smul_eq_mul]
  by_cases h : u = w
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Orthonormal Hilbert basis of `L2DualTorus` indexed by `PosRat`, obtained by reindexing
`PontryaginDual.hilbertBasis DualTorus` along `posRatEquivPontryaginDualTorus`. -/
def torusCharBasis : HilbertBasis PosRat ℂ L2DualTorus :=
  HilbertBasis.ofRepr
    ((PontryaginDual.hilbertBasis DualTorus).repr.trans
      (lpCongrLeft posRatEquivPontryaginDualTorus.toEquiv.symm))

private lemma torusCharBasis_repr :
    torusCharBasis.repr =
      (PontryaginDual.hilbertBasis DualTorus).repr.trans
        (lpCongrLeft posRatEquivPontryaginDualTorus.toEquiv.symm) := by
  rw [torusCharBasis]

/-- Each basis element `torusCharBasis w` is the $L^2$ class of
`posRatEquivPontryaginDualTorus w`. -/
theorem coe_torusCharBasis (w : PosRat) :
    torusCharBasis w = PontryaginDual.toLp (posRatEquivPontryaginDualTorus w) := by
  classical
  have hsymm : (lpCongrLeft posRatEquivPontryaginDualTorus.toEquiv.symm).symm
      (lp.single 2 w (1 : ℂ)) =
      lp.single 2 (posRatEquivPontryaginDualTorus w) (1 : ℂ) := by
    apply (lpCongrLeft posRatEquivPontryaginDualTorus.toEquiv.symm).injective
    rw [LinearIsometryEquiv.apply_symm_apply, lpCongrLeft_single]
    simp
  rw [← torusCharBasis.repr_symm_single, torusCharBasis_repr, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, hsymm, HilbertBasis.repr_symm_single,
    PontryaginDual.coe_hilbertBasis]

/-- Almost-everywhere representative of `torusCharBasis w` as $\chi \mapsto \chi(w)$. -/
theorem coeFn_torusCharBasis (w : PosRat) :
    (torusCharBasis w : DualTorus → ℂ) =ᵐ[dVecMu] fun χ ↦ (posRatChar χ w : ℂ) := by
  rw [coe_torusCharBasis]
  filter_upwards [PontryaginDual.coeFn_toLp (posRatEquivPontryaginDualTorus w)] with χ hχ
  rw [hχ, posRatEquivPontryaginDualTorus_apply]

/-- Coordinate extraction along `torusCharBasis`. -/
@[simp]
theorem torusCharBasis_repr_apply (F : L2DualTorus) (w : PosRat) :
    torusCharBasis.repr F w =
      ∫ χ : DualTorus, star (posRatChar χ w : ℂ) * (F : DualTorus → ℂ) χ ∂dVecMu := by
  rw [HilbertBasis.repr_apply_apply, coe_torusCharBasis,
    PontryaginDual.inner_toLp_eq_fourierCoeff, PontryaginDual.fourierCoeff_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
  exact congrArg (fun z : Circle ↦ star (z : ℂ) * (F : DualTorus → ℂ) χ)
    (posRatEquivPontryaginDualTorus_apply w χ)

/-- Unitary direct-character Fourier transform `l2PosRat ≃ₗᵢ[ℂ] L2DualTorus`, mapping
$\delta_w \mapsto (\chi \mapsto \chi(w))$. -/
def fourierPosRatEquiv : l2PosRat ≃ₗᵢ[ℂ] L2DualTorus := torusCharBasis.repr.symm

/-- Definitional formula for `fourierPosRatEquiv`. -/
theorem fourierPosRatEquiv_def :
    fourierPosRatEquiv = torusCharBasis.repr.symm := by
  rw [fourierPosRatEquiv]

/-- Image of the point-mass basis vector `deltaPosRat w` under `fourierPosRatEquiv`. -/
@[simp]
theorem fourierPosRatEquiv_deltaPosRat (w : PosRat) :
    fourierPosRatEquiv (deltaPosRat w) = torusCharBasis w := by
  classical
  rw [fourierPosRatEquiv_def, deltaPosRat_def, torusCharBasis.repr_symm_single]

/-- Unconditional $L^2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$ Fourier series expansion
$\hat{f} = \sum_{w \in \mathbb{Q}_+} f(w)\,\chi(w)$. -/
theorem hasSum_fourierPosRatEquiv (f : l2PosRat) :
    HasSum (fun w : PosRat ↦ f w • torusCharBasis w) (fourierPosRatEquiv f) := by
  rw [fourierPosRatEquiv_def]
  exact torusCharBasis.hasSum_repr_symm f

/-- Trigonometric polynomial $\sum_{w} c(w)\,\chi(w)$ on `DualTorus` for a finitely supported
coefficient vector `c : PosRat →₀ ℂ`. -/
def fourierPoly (c : PosRat →₀ ℂ) : C(DualTorus, ℂ) where
  toFun χ := c.sum fun w a ↦ a * (posRatChar χ w : ℂ)
  continuous_toFun := by
    change Continuous fun χ : DualTorus ↦ ∑ w ∈ c.support, c w * (posRatChar χ w : ℂ)
    exact continuous_finsetSum c.support fun w _ ↦
      continuous_const.mul (continuous_subtype_val.comp (continuous_posRatChar w))

/-- Pointwise evaluation of `fourierPoly c`. -/
@[simp]
theorem fourierPoly_apply (c : PosRat →₀ ℂ) (χ : DualTorus) :
    fourierPoly c χ = c.sum fun w a ↦ a * (posRatChar χ w : ℂ) := by
  rw [fourierPoly]; rfl

/-- Explicit Fourier transform of a finitely supported sequence in `l2PosRat`. -/
theorem fourierPosRatEquiv_l2OfFinsupp (c : PosRat →₀ ℂ) :
    fourierPosRatEquiv (l2OfFinsupp c) = ContinuousMap.toLp 2 dVecMu ℂ (fourierPoly c) := by
  rw [l2OfFinsupp_def, Finsupp.sum, map_sum]
  have hterm : ∀ w : PosRat, fourierPosRatEquiv (c w • deltaPosRat w) =
      ContinuousMap.toLp 2 dVecMu ℂ
        (c w • PontryaginDual.toContinuousMap (posRatEquivPontryaginDualTorus w)) := by
    intro w
    rw [map_smul, fourierPosRatEquiv_deltaPosRat, coe_torusCharBasis, PontryaginDual.toLp_def,
      map_smul]
  simp_rw [hterm, ← map_sum]
  congr 1
  ext χ
  rw [ContinuousMap.coe_sum, Finset.sum_apply, fourierPoly_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ContinuousMap.smul_apply, PontryaginDual.toContinuousMap_apply,
    posRatEquivPontryaginDualTorus_apply, smul_eq_mul]

/-- Almost-everywhere evaluation of `fourierPosRatEquiv (l2OfFinsupp c)`. -/
theorem coeFn_fourierPosRatEquiv_l2OfFinsupp (c : PosRat →₀ ℂ) :
    (fourierPosRatEquiv (l2OfFinsupp c) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ c.sum fun w a ↦ a * (posRatChar χ w : ℂ) := by
  rw [fourierPosRatEquiv_l2OfFinsupp]
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) dVecMu (fourierPoly c)] with χ hχ
  exact hχ.trans (fourierPoly_apply c χ)

/-- Inverse Fourier transform formula $f(w) = \int \hat{f}(\chi)\,\overline{\chi(w)}\,d\vec{\mu}$
for `fourierPosRatEquiv`. -/
theorem fourierPosRatInv_apply (F : L2DualTorus) (w : PosRat) :
    (fourierPosRatEquiv.symm F) w =
      ∫ χ : DualTorus, (F : DualTorus → ℂ) χ * star (posRatChar χ w : ℂ) ∂dVecMu := by
  rw [fourierPosRatEquiv_def, LinearIsometryEquiv.symm_symm, torusCharBasis_repr_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
  exact mul_comm _ _

/-- Unitary reflection $F(\chi) \mapsto F(\chi^{-1})$ on $L^2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$,
intertwining the direct-character and conjugate-character Fourier conventions. -/
def invDualLp : L2DualTorus ≃ₗᵢ[ℂ] L2DualTorus :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢEquiv ℂ
    (Measure.measurePreserving_inv dVecMu)
    (Measure.measurePreserving_inv dVecMu)
    (Filter.Eventually.of_forall fun χ ↦ inv_inv χ)

/-- Almost-everywhere evaluation of `invDualLp F`. -/
theorem coeFn_invDualLp (F : L2DualTorus) :
    (invDualLp F : DualTorus → ℂ) =ᵐ[dVecMu] fun χ ↦ (F : DualTorus → ℂ) χ⁻¹ := by
  rw [invDualLp]
  exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ _ _ _ F

/-- `invDualLp` sends `torusCharBasis w` to `torusCharBasis w⁻¹`. -/
@[simp]
theorem invDualLp_torusCharBasis (w : PosRat) :
    invDualLp (torusCharBasis w) = torusCharBasis w⁻¹ := by
  refine Lp.ext ?_
  have hcomp : (fun χ : DualTorus ↦ (torusCharBasis w : DualTorus → ℂ) χ⁻¹) =ᵐ[dVecMu]
      fun χ ↦ (posRatChar χ⁻¹ w : ℂ) :=
    (Measure.measurePreserving_inv dVecMu).quasiMeasurePreserving.ae_eq_comp
      (coeFn_torusCharBasis w)
  filter_upwards [coeFn_invDualLp (torusCharBasis w), hcomp,
    coeFn_torusCharBasis w⁻¹] with χ h₁ h₂ h₃
  rw [h₁, h₂, h₃, posRatChar_inv_dual, map_inv]

/-- Conjugate-character Fourier transform `l2PosRat ≃ₗᵢ[ℂ] L2DualTorus`, mapping
$\delta_w \mapsto (\chi \mapsto \chi(w)^*)$. -/
def fourierTransformConj : l2PosRat ≃ₗᵢ[ℂ] L2DualTorus :=
  fourierPosRatEquiv.trans invDualLp

/-- Definitional relation between `fourierTransformConj` and `fourierPosRatEquiv` via character
inversion $\chi \mapsto \chi^{-1}$. -/
theorem fourierTransformConj_def :
    fourierTransformConj = fourierPosRatEquiv.trans invDualLp := by
  rw [fourierTransformConj]

/-- Pointwise relation between `fourierTransformConj f` and `fourierPosRatEquiv f` under
$\chi \mapsto \chi^{-1}$. -/
theorem coeFn_fourierTransformConj_eq_comp_inv (f : l2PosRat) :
    (fourierTransformConj f : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ (fourierPosRatEquiv f : DualTorus → ℂ) χ⁻¹ := by
  rw [fourierTransformConj_def, LinearIsometryEquiv.trans_apply]
  exact coeFn_invDualLp (fourierPosRatEquiv f)

/-- Almost-everywhere evaluation of `fourierTransformConj (deltaPosRat w)`. -/
theorem coeFn_fourierTransformConj_deltaPosRat (w : PosRat) :
    (fourierTransformConj (deltaPosRat w) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ star (posRatChar χ w : ℂ) := by
  rw [fourierTransformConj_def, LinearIsometryEquiv.trans_apply,
    fourierPosRatEquiv_deltaPosRat, invDualLp_torusCharBasis]
  filter_upwards [coeFn_torusCharBasis w⁻¹] with χ hχ
  rw [hχ, map_inv, Circle.coe_inv_eq_conj]
  rfl

/-- Almost-everywhere evaluation of `fourierTransformConj (l2OfFinsupp c)`:
$\hat{f}_{\mathrm{conj}}(\chi) = \sum_{w} c(w)\,\chi(w)^*$. -/
theorem coeFn_fourierTransformConj_l2OfFinsupp (c : PosRat →₀ ℂ) :
    (fourierTransformConj (l2OfFinsupp c) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ c.sum fun w a ↦ a * star (posRatChar χ w : ℂ) := by
  have hcomp : (fun χ : DualTorus ↦ (fourierPosRatEquiv (l2OfFinsupp c) : DualTorus → ℂ) χ⁻¹)
      =ᵐ[dVecMu] fun χ ↦ c.sum fun w a ↦ a * (posRatChar χ⁻¹ w : ℂ) :=
    (Measure.measurePreserving_inv dVecMu).quasiMeasurePreserving.ae_eq_comp
      (coeFn_fourierPosRatEquiv_l2OfFinsupp c)
  filter_upwards [coeFn_fourierTransformConj_eq_comp_inv (l2OfFinsupp c), hcomp] with χ h₁ h₂
  rw [h₁, h₂]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  dsimp only
  exact congrArg (fun z : Circle ↦ c w * (z : ℂ)) (posRatChar_inv_dual χ w) |>.trans
    (congrArg (c w * ·) (Circle.coe_inv_eq_conj (posRatChar χ w)))

/-- Inverse Fourier formula $f(w) = \int \hat{f}_{\mathrm{conj}}(\chi)\,\chi(w)\,d\vec{\mu}(\chi)$
for `fourierTransformConj`. -/
theorem fourierTransformConj_symm_apply (F : L2DualTorus) (w : PosRat) :
    (fourierTransformConj.symm F) w =
      ∫ χ : DualTorus, (F : DualTorus → ℂ) χ * (posRatChar χ w : ℂ) ∂dVecMu := by
  rw [fourierTransformConj_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, fourierPosRatInv_apply]
  have hinv_symm : invDualLp.symm F = invDualLp F := by
    have h1 : (invDualLp.symm F : DualTorus → ℂ) =ᵐ[dVecMu] fun χ ↦ (F : DualTorus → ℂ) χ⁻¹ := by
      rw [invDualLp]
      exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ F
    exact Lp.ext (h1.trans (coeFn_invDualLp F).symm)
  rw [hinv_symm]
  have hswap := integral_inv_eq_self (μ := dVecMu)
    (fun χ : DualTorus ↦ (F : DualTorus → ℂ) χ * (posRatChar χ w : ℂ))
  refine (integral_congr_ae ?_).trans hswap
  filter_upwards [coeFn_invDualLp F] with χ hχ
  rw [hχ, Complex.star_def]
  exact congrArg ((F : DualTorus → ℂ) χ⁻¹ * ·)
    ((Circle.coe_inv_eq_conj (posRatChar χ w)).symm.trans
      (congrArg (fun z : Circle ↦ (z : ℂ)) (posRatChar_inv_dual χ w).symm))

/-- Unitary inversion $f(w) \mapsto f(w^{-1})$ on `l2PosRat`. -/
def l2Inv : l2PosRat ≃ₗᵢ[ℂ] l2PosRat :=
  lpCongrLeft (MulEquiv.inv PosRat).toEquiv

@[simp]
theorem l2Inv_apply (f : l2PosRat) (w : PosRat) :
    l2Inv f w = f w⁻¹ := by
  rw [l2Inv, lpCongrLeft_apply]
  rfl

/-- `fourierTransformConj` equals `fourierPosRatEquiv` precomposed with inversion `w ↦ w⁻¹`
on `l2PosRat`. -/
theorem fourierTransformConj_eq_fourierPosRatEquiv_l2Inv (f : l2PosRat) :
    fourierTransformConj f = fourierPosRatEquiv (l2Inv f) := by
  have heq : fourierTransformConj.toLinearIsometry.toContinuousLinearMap =
      (fourierPosRatEquiv.toLinearIsometry.toContinuousLinearMap).comp
        l2Inv.toLinearIsometry.toContinuousLinearMap := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun w ↦ ?_
    refine ContinuousLinearMap.ext_ring ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      lp.singleContinuousLinearMap_apply]
    have hl2 : l2Inv (lp.single 2 w (1 : ℂ)) = deltaPosRat w⁻¹ := by
      rw [l2Inv, lpCongrLeft_single, deltaPosRat_def]
      rfl
    change fourierTransformConj (deltaPosRat w) = fourierPosRatEquiv (l2Inv (lp.single 2 w 1))
    rw [hl2, fourierPosRatEquiv_deltaPosRat, fourierTransformConj_def,
      LinearIsometryEquiv.trans_apply, fourierPosRatEquiv_deltaPosRat, invDualLp_torusCharBasis]
  exact congrArg (fun T : l2PosRat →L[ℂ] L2DualTorus ↦ T f) heq

/-- Parseval norm identity `‖fourierPosRatEquiv f‖ = ‖f‖`. -/
theorem norm_fourierPosRatEquiv (f : l2PosRat) : ‖fourierPosRatEquiv f‖ = ‖f‖ :=
  fourierPosRatEquiv.norm_map f

/-- Parseval inner-product identity `⟪fourierPosRatEquiv f, fourierPosRatEquiv g⟫_ℂ = ⟪f, g⟫_ℂ`. -/
theorem inner_fourierPosRatEquiv (f g : l2PosRat) :
    ⟪fourierPosRatEquiv f, fourierPosRatEquiv g⟫_ℂ = ⟪f, g⟫_ℂ :=
  fourierPosRatEquiv.inner_map_map f g

/-- Parseval norm identity for the conjugate Fourier transform `fourierTransformConj`. -/
theorem norm_fourierTransformConj (f : l2PosRat) : ‖fourierTransformConj f‖ = ‖f‖ :=
  fourierTransformConj.norm_map f

/-- Explicit integral-vs-sum Parseval identity for finite-support trigonometric polynomials
`fourierPoly c`, proved directly via finite sum exchange and
`integral_conj_mul_posRatChar_eq_ite`. -/
theorem integral_norm_sq_fourierPoly (c : PosRat →₀ ℂ) :
    ∫ χ : DualTorus, ‖fourierPoly c χ‖ ^ 2 ∂dVecMu = ∑ w ∈ c.support, ‖c w‖ ^ 2 := by
  have hsum_int : ∫ χ : DualTorus, (((‖fourierPoly c χ‖ ^ 2 : ℝ) : ℂ)) ∂dVecMu =
      ((∑ w ∈ c.support, ‖c w‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ χ : DualTorus, ((‖fourierPoly c χ‖ ^ 2 : ℝ) : ℂ) =
        ∑ u ∈ c.support, ∑ v ∈ c.support,
          (star (c u) * c v) * (star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ)) := fun χ ↦ by
      calc ((‖fourierPoly c χ‖ ^ 2 : ℝ) : ℂ)
          = (‖fourierPoly c χ‖ : ℂ) ^ 2 := Complex.ofReal_pow _ 2
        _ = star (fourierPoly c χ) * fourierPoly c χ := (Complex.conj_mul' _).symm
        _ = (∑ u ∈ c.support, star (c u * (posRatChar χ u : ℂ))) *
              (∑ v ∈ c.support, c v * (posRatChar χ v : ℂ)) := by
            rw [fourierPoly_apply, Finsupp.sum, star_sum]
        _ = ∑ u ∈ c.support, ∑ v ∈ c.support,
              (star (c u) * c v) * (star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [star_mul]
            ring
    simp_rw [hpt]
    have hint_uv : ∀ u v : PosRat, Integrable (fun χ : DualTorus ↦
        (star (c u) * c v) * (star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ))) dVecMu :=
      fun u v ↦
        ((continuous_const.mul ((continuous_star.comp
          (continuous_subtype_val.comp (continuous_posRatChar u))).mul
          (continuous_subtype_val.comp (continuous_posRatChar v)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    rw [integral_finsetSum c.support fun u _ ↦
      integrable_finsetSum c.support fun v _ ↦ hint_uv u v]
    have hinner : ∀ u ∈ c.support, (∫ χ : DualTorus, ∑ v ∈ c.support,
        (star (c u) * c v) * (star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ)) ∂dVecMu) =
        ((‖c u‖ ^ 2 : ℝ) : ℂ) := fun u hu ↦ by
      rw [integral_finsetSum c.support fun v _ ↦ hint_uv u v]
      have hterm : ∀ v ∈ c.support, (∫ χ : DualTorus,
          (star (c u) * c v) * (star (posRatChar χ u : ℂ) * (posRatChar χ v : ℂ)) ∂dVecMu) =
          if u = v then ((‖c u‖ ^ 2 : ℝ) : ℂ) else 0 := fun v _ ↦ by
        rw [integral_const_mul, integral_conj_mul_posRatChar_eq_ite]
        split_ifs with huv
        · subst huv
          rw [mul_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        · rw [mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq_of_mem _ _ _ hu]
    rw [Finset.sum_congr rfl hinner, Complex.ofReal_sum]
  exact Complex.ofReal_injective (integral_ofReal.symm.trans hsum_int)

/-- Explicit Fubini Parseval identity for absolutely summable sequences in `l2PosRat`. -/
theorem integral_norm_sq_tsum_posRatChar {f : l2PosRat}
    (hf : Summable fun w : PosRat ↦ ‖f w‖) :
    ∫ χ : DualTorus, ‖∑' w : PosRat, f w * (posRatChar χ w : ℂ)‖ ^ 2 ∂dVecMu =
      ∑' w : PosRat, ‖f w‖ ^ 2 := by
  have : Countable PosRat := countable_posRat
  have hsum_pt : ∀ χ : DualTorus, Summable fun w : PosRat ↦ f w * (posRatChar χ w : ℂ) :=
    fun χ ↦ .of_norm_bounded hf fun w ↦ by
      rw [norm_mul, Circle.norm_coe, mul_one]
  have hC : ∫ χ : DualTorus, ((‖∑' w : PosRat, f w * (posRatChar χ w : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂dVecMu =
      ((∑' w : PosRat, ‖f w‖ ^ 2 : ℝ) : ℂ) := by
    let F : PosRat × PosRat → DualTorus → ℂ := fun p χ ↦
      star (f p.1 * (posRatChar χ p.1 : ℂ)) * (f p.2 * (posRatChar χ p.2 : ℂ))
    have hpt : ∀ χ : DualTorus, ((‖∑' w : PosRat, f w * (posRatChar χ w : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑' p : PosRat × PosRat, F p χ := fun χ ↦ by
      calc ((‖∑' w : PosRat, f w * (posRatChar χ w : ℂ)‖ ^ 2 : ℝ) : ℂ)
          = (‖∑' w : PosRat, f w * (posRatChar χ w : ℂ)‖ : ℂ) ^ 2 := Complex.ofReal_pow _ 2
        _ = star (∑' u : PosRat, f u * (posRatChar χ u : ℂ)) *
              (∑' v : PosRat, f v * (posRatChar χ v : ℂ)) := (Complex.conj_mul' _).symm
        _ = (∑' u : PosRat, star (f u * (posRatChar χ u : ℂ))) *
              (∑' v : PosRat, f v * (posRatChar χ v : ℂ)) := by
            rw [Complex.star_def, Complex.conj_tsum]
        _ = ∑' p : PosRat × PosRat, F p χ := by
            have hnorm1 : Summable fun w : PosRat ↦ ‖star (f w * (posRatChar χ w : ℂ))‖ := by
              simpa [norm_star] using (hsum_pt χ).norm
            have hnorm2 : Summable fun w : PosRat ↦ ‖f w * (posRatChar χ w : ℂ)‖ :=
              (hsum_pt χ).norm
            exact tsum_mul_tsum_of_summable_norm hnorm1 hnorm2
    simp_rw [hpt]
    have hF_int : ∀ p : PosRat × PosRat, Integrable (F p) dVecMu := fun p ↦
      ((continuous_star.comp (continuous_const.mul
        (continuous_subtype_val.comp (continuous_posRatChar p.1)))).mul
        (continuous_const.mul (continuous_subtype_val.comp
          (continuous_posRatChar p.2)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hF_norm : ∀ p : PosRat × PosRat,
        (∫ χ : DualTorus, ‖F p χ‖ ∂dVecMu) = ‖f p.1‖ * ‖f p.2‖ := fun p ↦ by
      have hconst : (fun χ : DualTorus ↦ ‖F p χ‖) = fun _ ↦ ‖f p.1‖ * ‖f p.2‖ := by
        ext χ
        simp [F, Circle.norm_coe]
      rw [hconst, integral_const, smul_eq_mul, MeasureTheory.probReal_univ, one_mul]
    have hF_sum : Summable fun p : PosRat × PosRat ↦ ∫ χ : DualTorus, ‖F p χ‖ ∂dVecMu := by
      simp_rw [hF_norm]
      exact hf.mul_of_nonneg hf (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    have hterm : ∀ p : PosRat × PosRat, (∫ χ : DualTorus, F p χ ∂dVecMu) =
        if p.1 = p.2 then ((‖f p.1‖ ^ 2 : ℝ) : ℂ) else 0 := fun p ↦ by
      have hfac : F p = fun χ : DualTorus ↦
          (star (f p.1) * f p.2) * (star (posRatChar χ p.1 : ℂ) * (posRatChar χ p.2 : ℂ)) := by
        ext χ
        simp only [F, star_mul]
        ring
      rw [hfac, integral_const_mul, integral_conj_mul_posRatChar_eq_ite]
      split_ifs with h12
      · rw [h12, mul_one, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      · rw [mul_zero]
    simp_rw [hterm]
    have hdiag : (∑' p : PosRat × PosRat, if p.1 = p.2 then ((‖f p.1‖ ^ 2 : ℝ) : ℂ) else 0) =
        ∑' w : PosRat, ((‖f w‖ ^ 2 : ℝ) : ℂ) := by
      have hinj : Function.Injective (fun w : PosRat ↦ (w, w)) :=
        fun _ _ h ↦ (Prod.ext_iff.mp h).1
      have hzero : Function.support
          (fun p : PosRat × PosRat ↦ if p.1 = p.2 then ((‖f p.1‖ ^ 2 : ℝ) : ℂ) else 0) ⊆
          Set.range (fun w : PosRat ↦ (w, w)) := by
        intro p hp
        by_contra hnp
        apply hp
        refine ite_eq_right_iff.mpr fun h12 ↦ ?_
        exact False.elim (hnp ⟨p.1, Prod.ext rfl h12⟩)
      simpa using (hinj.tsum_eq hzero).symm
    rw [hdiag, Complex.ofReal_tsum]
  exact Complex.ofReal_injective (integral_ofReal.symm.trans hC)

/-- Unitary translation `f ↦ (w ↦ f (u * w))` on `l2PosRat` for `u : PosRat`. -/
def mulTranslateL2 (u : PosRat) : l2PosRat ≃ₗᵢ[ℂ] l2PosRat :=
  lpCongrLeft (Equiv.mulLeft u⁻¹)

@[simp]
theorem mulTranslateL2_apply (u : PosRat) (f : l2PosRat) (w : PosRat) :
    mulTranslateL2 u f w = f (u * w) := by
  rw [mulTranslateL2, lpCongrLeft_apply]
  rfl

@[simp]
theorem mulTranslateL2_deltaPosRat (u w : PosRat) :
    mulTranslateL2 u (deltaPosRat w) = deltaPosRat (u⁻¹ * w) := by
  ext x
  rw [mulTranslateL2_apply, deltaPosRat_apply, deltaPosRat_apply]
  simp [eq_inv_mul_iff_mul_eq]

private lemma memLp_charMul (u : PosRat) (F : L2DualTorus) :
    MemLp (fun χ : DualTorus ↦ (posRatChar χ u : ℂ) * (F : DualTorus → ℂ) χ) 2 dVecMu := by
  have hmeas : AEStronglyMeasurable
      (fun χ : DualTorus ↦ (posRatChar χ u : ℂ) * (F : DualTorus → ℂ) χ) dVecMu :=
    ((continuous_subtype_val.comp (continuous_posRatChar u)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable F)
  have hnorm_eq : eLpNorm (fun χ : DualTorus ↦ (posRatChar χ u : ℂ) * (F : DualTorus → ℂ) χ)
      2 dVecMu = eLpNorm (F : DualTorus → ℂ) 2 dVecMu :=
    eLpNorm_congr_norm_ae hmeas (Lp.aestronglyMeasurable F)
      (Filter.Eventually.of_forall fun χ ↦ by simp [Circle.norm_coe])
  rw [MemLp, hnorm_eq]
  exact (Lp.memLp F).eLpNorm_lt_top

/-- Unitary multiplication operator `F ↦ (χ ↦ χ(u) * F(χ))` on `L2DualTorus`. -/
def charMulLp (u : PosRat) : L2DualTorus ≃ₗᵢ[ℂ] L2DualTorus where
  toFun F := (memLp_charMul u F).toLp _
  invFun F := (memLp_charMul u⁻¹ F).toLp _
  left_inv F := by
    refine Lp.ext ?_
    filter_upwards [(memLp_charMul u⁻¹ ((memLp_charMul u F).toLp _)).coeFn_toLp,
      (memLp_charMul u F).coeFn_toLp] with χ h₁ h₂
    rw [h₁, h₂, ← mul_assoc, map_inv, Circle.coe_inv, inv_mul_cancel₀ (Circle.coe_ne_zero _),
      one_mul]
  right_inv F := by
    refine Lp.ext ?_
    filter_upwards [(memLp_charMul u ((memLp_charMul u⁻¹ F).toLp _)).coeFn_toLp,
      (memLp_charMul u⁻¹ F).coeFn_toLp] with χ h₁ h₂
    rw [h₁, h₂, ← mul_assoc, map_inv, Circle.coe_inv, mul_inv_cancel₀ (Circle.coe_ne_zero _),
      one_mul]
  map_add' F G := by
    refine Lp.ext ?_
    filter_upwards [(memLp_charMul u (F + G)).coeFn_toLp,
      Lp.coeFn_add ((memLp_charMul u F).toLp _) ((memLp_charMul u G).toLp _),
      (memLp_charMul u F).coeFn_toLp, (memLp_charMul u G).coeFn_toLp,
      Lp.coeFn_add F G] with χ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, mul_add]
  map_smul' c F := by
    refine Lp.ext ?_
    filter_upwards [(memLp_charMul u (c • F)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_charMul u F).toLp _),
      (memLp_charMul u F).coeFn_toLp, Lp.coeFn_smul c F] with χ h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply] at *
    rw [h₁, h₂, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' F := by
    have hnorm : ‖(memLp_charMul u F).toLp _‖ = ‖F‖ := by
      rw [Lp.norm_toLp, Lp.norm_def]
      congr 1
      exact eLpNorm_congr_norm_ae
        (((continuous_subtype_val.comp (continuous_posRatChar u)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable F))
        (Lp.aestronglyMeasurable F)
        (Filter.Eventually.of_forall fun χ ↦ by simp [Circle.norm_coe])
    exact hnorm

/-- Almost-everywhere evaluation of `charMulLp u F`. -/
theorem coeFn_charMulLp (u : PosRat) (F : L2DualTorus) :
    (charMulLp u F : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ (posRatChar χ u : ℂ) * (F : DualTorus → ℂ) χ := by
  rw [charMulLp]
  exact (memLp_charMul u F).coeFn_toLp

/-- `charMulLp u` shifts `torusCharBasis w` to `torusCharBasis (u * w)`. -/
@[simp]
theorem charMulLp_torusCharBasis (u w : PosRat) :
    charMulLp u (torusCharBasis w) = torusCharBasis (u * w) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_charMulLp u (torusCharBasis w), coeFn_torusCharBasis w,
    coeFn_torusCharBasis (u * w)] with χ h₁ h₂ h₃
  rw [h₁, h₂, h₃, map_mul, Circle.coe_mul]

/-- Multiplication identity on the direct-character Fourier transform:
translating $g(w) = f(uw)$ multiplies $\hat{f}(\chi)$ by $\chi(u^{-1})$. -/
theorem fourierPosRatEquiv_mulTranslate (u : PosRat) (f : l2PosRat) :
    fourierPosRatEquiv (mulTranslateL2 u f) = charMulLp u⁻¹ (fourierPosRatEquiv f) := by
  have heq : (fourierPosRatEquiv.toLinearIsometry.toContinuousLinearMap).comp
      (mulTranslateL2 u).toLinearIsometry.toContinuousLinearMap =
      (charMulLp u⁻¹).toLinearIsometry.toContinuousLinearMap.comp
        fourierPosRatEquiv.toLinearIsometry.toContinuousLinearMap := by
    refine lp.ext_continuousLinearMap ENNReal.ofNat_ne_top fun w ↦ ?_
    refine ContinuousLinearMap.ext_ring ?_
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry,
      lp.singleContinuousLinearMap_apply]
    change fourierPosRatEquiv (mulTranslateL2 u (deltaPosRat w)) =
      charMulLp u⁻¹ (fourierPosRatEquiv (deltaPosRat w))
    rw [mulTranslateL2_deltaPosRat, fourierPosRatEquiv_deltaPosRat,
      fourierPosRatEquiv_deltaPosRat, charMulLp_torusCharBasis]
  exact congrArg (fun T : l2PosRat →L[ℂ] L2DualTorus ↦ T f) heq

/-- Pointwise almost-everywhere multiplication identity: for $g(w) = f(uw)$,
$\hat{g}(\chi) = \chi(u^{-1})\,\hat{f}(\chi)$. -/
theorem fourierPosRat_mulTranslate (u : PosRat) (f : l2PosRat) :
    (fourierPosRatEquiv (mulTranslateL2 u f) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ ((posRatChar χ u)⁻¹ : ℂ) * (fourierPosRatEquiv f : DualTorus → ℂ) χ := by
  rw [fourierPosRatEquiv_mulTranslate]
  filter_upwards [coeFn_charMulLp u⁻¹ (fourierPosRatEquiv f)] with χ hχ
  rw [hχ, map_inv, Circle.coe_inv]

/-- Multiplication identity under the conjugate Fourier transform `fourierTransformConj`:
for $g(w) = f(uw)$, $\hat{g}_{\mathrm{conj}}(\chi) = \chi(u)\,\hat{f}_{\mathrm{conj}}(\chi)$. -/
theorem fourierTransformConj_mulTranslate (u : PosRat) (f : l2PosRat) :
    (fourierTransformConj (mulTranslateL2 u f) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ (posRatChar χ u : ℂ) * (fourierTransformConj f : DualTorus → ℂ) χ := by
  have hcomp : (fun χ : DualTorus ↦ (fourierPosRatEquiv (mulTranslateL2 u f) : DualTorus → ℂ) χ⁻¹)
      =ᵐ[dVecMu] fun χ ↦ ((posRatChar χ⁻¹ u)⁻¹ : ℂ) *
        (fourierPosRatEquiv f : DualTorus → ℂ) χ⁻¹ :=
    (Measure.measurePreserving_inv dVecMu).quasiMeasurePreserving.ae_eq_comp
      (fourierPosRat_mulTranslate u f)
  filter_upwards [coeFn_fourierTransformConj_eq_comp_inv (mulTranslateL2 u f),
    coeFn_fourierTransformConj_eq_comp_inv f, hcomp] with χ h₁ h₂ h₃
  rw [h₁, h₃, h₂, posRatChar_inv_dual, Circle.coe_inv, inv_inv]

/-- Left translation `PontryaginDual.leftTranslateLp ν` preserves the `L²(dVecMu)` norm. -/
theorem norm_leftTranslateLp_dVecMu (ν : DualTorus) (F : L2DualTorus) :
    ‖PontryaginDual.leftTranslateLp ν F‖ = ‖F‖ :=
  (PontryaginDual.leftTranslateLp ν).norm_map F

/-- Dual shift identity under `fourierPosRatEquiv`: translating $\hat{f}$ by $\nu$
($\chi \mapsto \hat{f}(\nu^{-1}\chi)$) multiplies $f(w)$ by $\overline{\chi_\nu(w)}$. -/
theorem leftTranslateLp_fourierPosRatEquiv_symm (ν : DualTorus) (f : l2PosRat) (w : PosRat) :
    (fourierPosRatEquiv.symm (PontryaginDual.leftTranslateLp ν (fourierPosRatEquiv f))) w =
      star (posRatChar ν w : ℂ) * f w := by
  have h1 : ∀ F : L2DualTorus, (fourierPosRatEquiv.symm F) w =
      PontryaginDual.fourierCoeff (F : DualTorus → ℂ) (posRatEquivPontryaginDualTorus w) :=
    fun F ↦ by
      rw [fourierPosRatEquiv_def, LinearIsometryEquiv.symm_symm, torusCharBasis_repr_apply,
        PontryaginDual.fourierCoeff_def]
      refine integral_congr_ae (Filter.Eventually.of_forall fun χ ↦ ?_)
      exact congrArg (fun z : Circle ↦ star (z : ℂ) * (F : DualTorus → ℂ) χ)
        (posRatEquivPontryaginDualTorus_apply w χ).symm
  rw [h1, PontryaginDual.leftTranslateLp_fourierCoeff, ← h1,
    LinearIsometryEquiv.symm_apply_apply, posRatEquivPontryaginDualTorus_apply]

/-- Dual shift by $\nu^{-1}$ under `fourierPosRatEquiv` multiplies $f(w)$ by $\chi_\nu(w)$. -/
theorem leftTranslateLp_inv_fourierPosRatEquiv_symm (ν : DualTorus) (f : l2PosRat) (w : PosRat) :
    (fourierPosRatEquiv.symm (PontryaginDual.leftTranslateLp ν⁻¹ (fourierPosRatEquiv f))) w =
      (posRatChar ν w : ℂ) * f w := by
  rw [leftTranslateLp_fourierPosRatEquiv_symm, posRatChar_inv_dual, Circle.coe_inv_eq_conj]
  change star (star (posRatChar ν w : ℂ)) * f w = _
  rw [star_star]

/-- Dual shift identity under the conjugate Fourier transform `fourierTransformConj`:
translating $\hat{f}_{\mathrm{conj}}$ by $\nu$ multiplies $f(w)$ by $\chi_\nu(w)$. -/
theorem leftTranslateLp_fourierTransformConj_symm (ν : DualTorus) (f : l2PosRat) (w : PosRat) :
    (fourierTransformConj.symm
      (PontryaginDual.leftTranslateLp ν (fourierTransformConj f))) w =
      (posRatChar ν w : ℂ) * f w := by
  have hconj :
      invDualLp.symm (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f))) =
        PontryaginDual.leftTranslateLp ν⁻¹ (fourierPosRatEquiv f) := by
    refine Lp.ext ?_
    have hinv_symm : invDualLp.symm
        (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f))) =
        invDualLp (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f))) := by
      have h1 : (invDualLp.symm
          (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f))) :
            DualTorus → ℂ) =ᵐ[dVecMu]
          fun χ ↦ (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f)) :
            DualTorus → ℂ) χ⁻¹ := by
        rw [invDualLp]
        exact MeasureTheory.Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℂ _ _ _ _
      exact Lp.ext (h1.trans (coeFn_invDualLp _).symm)
    rw [hinv_symm]
    have h1 := coeFn_invDualLp
      (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f)))
    have h2 : (fun χ : DualTorus ↦
        (PontryaginDual.leftTranslateLp ν (invDualLp (fourierPosRatEquiv f)) :
          DualTorus → ℂ) χ⁻¹) =ᵐ[dVecMu]
        fun χ ↦ (invDualLp (fourierPosRatEquiv f) : DualTorus → ℂ) (ν⁻¹ * χ⁻¹) :=
      (Measure.measurePreserving_inv dVecMu).quasiMeasurePreserving.ae_eq_comp
        (PontryaginDual.coeFn_leftTranslateLp ν _)
    have h3 : (fun χ : DualTorus ↦
        (invDualLp (fourierPosRatEquiv f) : DualTorus → ℂ) (ν⁻¹ * χ⁻¹)) =ᵐ[dVecMu]
        fun χ ↦ (fourierPosRatEquiv f : DualTorus → ℂ) ((ν⁻¹ * χ⁻¹)⁻¹) := by
      have hmp : MeasurePreserving (fun χ : DualTorus ↦ ν⁻¹ * χ⁻¹) dVecMu dVecMu :=
        (PontryaginDual.measurePreserving_mul_left_haarProb ν⁻¹).comp
          (Measure.measurePreserving_inv dVecMu)
      exact hmp.quasiMeasurePreserving.ae_eq_comp (coeFn_invDualLp (fourierPosRatEquiv f))
    filter_upwards [h1, h2, h3, PontryaginDual.coeFn_leftTranslateLp ν⁻¹
      (fourierPosRatEquiv f)] with χ ha hb hc hd
    rw [ha, hb, hc, hd, mul_inv_rev, inv_inv, inv_inv, mul_comm]
  rw [fourierTransformConj_def, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hconj,
    leftTranslateLp_inv_fourierPosRatEquiv_symm]

/-- Characters on $\mathbb{Q}_+$ are not square-integrable:
$\sum_{w \in \mathbb{Q}_+} |\chi(w)|^2 = \sum_{w \in \mathbb{Q}_+} 1 = \infty$. -/
theorem not_memℓp_posRatChar (χ : DualTorus) :
    ¬ Memℓp (fun w : PosRat ↦ (posRatChar χ w : ℂ)) 2 := by
  intro hmem
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hsum : Summable fun w : PosRat ↦ ‖(posRatChar χ w : ℂ)‖ ^ (2 : ℝ≥0∞).toReal :=
    hmem.summable hpos
  have hones : (fun w : PosRat ↦ ‖(posRatChar χ w : ℂ)‖ ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ (1 : ℝ) := by
    ext w
    rw [Circle.norm_coe, Real.one_rpow]
  rw [hones] at hsum
  have : Infinite PosRat := infinite_posRat
  have h10 : (1 : ℝ) = 0 := (summable_const_iff (1 : ℝ)).mp hsum
  exact one_ne_zero h10

end FourierTransform

end Papers.arxiv_2106_09324
