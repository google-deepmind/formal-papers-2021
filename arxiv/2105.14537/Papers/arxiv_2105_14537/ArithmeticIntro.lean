module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Papers.arxiv_2105_14537.FareyGraph
public import TauCeti.NumberTheory.LSeries.Convergence

import PaperLib.NumberTheory.LSeries.AnalyticIdentities
import PaperLib.NumberTheory.Farey.TotientAsymptotics
import PaperLib.NumberTheory.LSeries.Cahen
import PaperLib.NumberTheory.MulChar.GaloisTrace
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.NumberTheory.LSeries.SumCoeff

/-!
# Arithmetic Introduction: Prime Factorizations, Mertens Sums, and Totient Asymptotics

Formalization of Section 1 ((1.1)--(1.4), (1.6)--(1.7), and
`fib.tex:299-301`) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`),
complementing (1.5) and (2.1) in `Papers.arxiv_2105_14537.FareyGraph`.
Uses canonical `ArithmeticFunction.mertensNat` from
`PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic`.

## Main declarations

- `Papers.arxiv_2105_14537.indecomposable_gt_one_eq_primes`,
  `Papers.arxiv_2105_14537.pnatMulEquivFinsuppPrimes`,
  `Papers.arxiv_2105_14537.posRatMulEquivFinsuppPrimes`,
  `Papers.arxiv_2105_14537.pos_totient_eq_sub_one_eq_primes`: multiplicative indecomposables of
  $\mathbb{N}^{++}$, free commutative monoid isomorphism $\mathbb{N}^+ \simeq^* \bigoplus_{p}
  \mathbb{N}$, free abelian group isomorphism $\mathbb{Q}^+ \simeq^* \bigoplus_{p} \mathbb{Z}$, and
  totient characterization of primes.
- `Papers.arxiv_2105_14537.inv_riemannZeta_eq_eulerProduct_and_LSeries_moebius`,
  `Papers.arxiv_2105_14537.quasiRiemannHypothesis_of_mertensNat_isBigO`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_forall_mertensNat_isBigO_rpow`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_mertensNat_isBigO_sqrt_mul_log`,
  `Papers.arxiv_2105_14537.forall_lSeriesConverges_moebius_half_lt_re_iff`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_forall_lSeriesConverges_moebius`,
  `Papers.arxiv_2105_14537.differentiableOn_inv_riemannZeta_half_lt_re_iff`: Euler product and
  Möbius Dirichlet series for $\zeta(s)^{-1}$, Mertens partial sums, and analytic-continuation
  bridges to `QuasiRiemannHypothesis` and `RiemannHypothesis`.
- `Papers.arxiv_2105_14537.mertensNat_eq_sum_coprime_le_exp`,
  `Papers.arxiv_2105_14537.posRatBoundedFinset`,
  `Papers.arxiv_2105_14537.mertensNat_eq_one_add_sum_posRatBoundedFinset_exp`,
  `Papers.arxiv_2105_14537.mertensNat_eq_one_add_sum_coprime_add_le_exp`,
  `Papers.arxiv_2105_14537.mertensNat_isBigO_mul_log`: Ramanujan--Farey exponential sum identities
  for $M(R)$ and unconditional $O(R \log R)$ bound.
- `Papers.arxiv_2105_14537.sum_totient_eq_one_add_card_posRatBoundedFinset`,
  `Papers.arxiv_2105_14537.sum_totient_eq_one_add_sum_moebius_mul_card`,
  `Papers.arxiv_2105_14537.sum_totient_sub_div_two_mul_riemannZeta_two_isBigO`,
  `Papers.arxiv_2105_14537.totient_error_prime_sub`,
  `Papers.arxiv_2105_14537.not_totient_error_isLittleO_id`,
  `Papers.arxiv_2105_14537.not_totient_error_isBigO_sqrt_mul_log`: exact Farey-bounded cardinality
  and Möbius inversion formulas for $\sum_{n=1}^R \Phi(n)$, unconditional $O(R \log R)$ Mertens
  asymptotic, and unconditional prime-jump disproof of $o(R)$ and $O(R^{1/2} \log R)$ error bounds.
- `Papers.arxiv_2105_14537.totient_local_eulerFactor_eq`,
  `Papers.arxiv_2105_14537.LSeries_totient_eq_riemannZeta_div_and_eulerProduct`,
  `Papers.arxiv_2105_14537.tendsto_sub_two_mul_riemannZeta_sub_one_div`,
  `Papers.arxiv_2105_14537.tendsto_riemannZeta_sub_one_div_nhds_one`,
  `Papers.arxiv_2105_14537.analyticOnNhd_riemannZeta_sub_one_div_of_one_lt_re`,
  `Papers.arxiv_2105_14537.analyticOnNhd_update_riemannZeta_sub_one_div_half_lt_re_iff`,
  `Papers.arxiv_2105_14537.exists_analyticOnNhd_eq_LSeries_totient_half_lt_re_iff`: Euler product,
  $\zeta(s-1)/\zeta(s)$ evaluation, residue $1/\zeta(2)$ at $s = 2$, removable zero at $s = 1$,
  unconditional analyticity on $\{\mathrm{Re}(s) > 1, s \ne 2\}$, and equivalence of analyticity on
  $\{\mathrm{Re}(s) > 1/2, s \ne 2\}$ with `RiemannHypothesis`.

## Source correspondence

- Equation (1.1) (`fib.tex:233-239`): `Papers.arxiv_2105_14537.indecomposable_gt_one_eq_primes`,
  `Papers.arxiv_2105_14537.pnatMulEquivFinsuppPrimes`,
  `Papers.arxiv_2105_14537.toAdd_pnatMulEquivFinsuppPrimes_apply`,
  `Papers.arxiv_2105_14537.coe_pnatMulEquivFinsuppPrimes_symm_apply`.
- Equation (1.2) (`fib.tex:240-247`):
  `Papers.arxiv_2105_14537.inv_riemannZeta_eq_eulerProduct_and_LSeries_moebius`,
  `Papers.arxiv_2105_14537.forall_lSeriesConverges_moebius_half_lt_re_iff`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_forall_lSeriesConverges_moebius`,
  `Papers.arxiv_2105_14537.differentiableOn_inv_riemannZeta_half_lt_re_iff`,
  `Papers.arxiv_2105_14537.exists_differentiableOn_eq_inv_riemannZeta_half_lt_re_iff`.
- Equation (1.3) (`fib.tex:248-260`): `ArithmeticFunction.mertensNat`,
  `Papers.arxiv_2105_14537.quasiRiemannHypothesis_of_mertensNat_isBigO`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_forall_mertensNat_isBigO_rpow`,
  `Papers.arxiv_2105_14537.riemannHypothesis_of_mertensNat_isBigO_sqrt_mul_log`,
  `Papers.arxiv_2105_14537.mertensNat_eq_sum_coprime_le_exp`,
  `Papers.arxiv_2105_14537.mertensNat_eq_one_add_sum_posRatBoundedFinset_exp`,
  `Papers.arxiv_2105_14537.mertensNat_eq_one_add_sum_coprime_add_le_exp`,
  `Papers.arxiv_2105_14537.mertensNat_isBigO_id`,
  `Papers.arxiv_2105_14537.mertensNat_isBigO_mul_log`.
- Equation (1.4) (`fib.tex:261-265`): `Papers.arxiv_2105_14537.posRatMulEquivFinsuppPrimes`,
  `Papers.arxiv_2105_14537.toAdd_posRatMulEquivFinsuppPrimes_apply`,
  `Papers.arxiv_2105_14537.coe_posRatMulEquivFinsuppPrimes_symm_apply`,
  `Papers.arxiv_2105_14537.toAdd_posRatMulEquivFinsuppPrimes_orderIsoPosRat_apply`.
- Equation (1.6) (`fib.tex:273-285`): `Papers.arxiv_2105_14537.posRatBoundedFinset`,
  `Papers.arxiv_2105_14537.mem_posRatBoundedFinset`,
  `Papers.arxiv_2105_14537.sum_totient_eq_one_add_card_posRatBoundedFinset`,
  `Papers.arxiv_2105_14537.sum_totient_eq_one_add_sum_moebius_mul_card`,
  `Papers.arxiv_2105_14537.sum_totient_sub_div_two_mul_riemannZeta_two_isBigO`,
  `Papers.arxiv_2105_14537.totient_error_prime_sub`,
  `Papers.arxiv_2105_14537.not_totient_error_isLittleO_id`,
  `Papers.arxiv_2105_14537.not_totient_error_isBigO_sqrt_mul_log`.
- Equation (1.7) (`fib.tex:286-298`): `Papers.arxiv_2105_14537.totient_local_eulerFactor_eq`,
  `Papers.arxiv_2105_14537.LSeries_totient_eq_riemannZeta_div_and_eulerProduct`,
  `Papers.arxiv_2105_14537.tendsto_sub_two_mul_riemannZeta_sub_one_div`,
  `Papers.arxiv_2105_14537.tendsto_riemannZeta_sub_one_div_nhds_one`,
  `Papers.arxiv_2105_14537.analyticOnNhd_riemannZeta_sub_one_div_of_one_lt_re`,
  `Papers.arxiv_2105_14537.differentiableOn_riemannZeta_sub_one_div_of_one_lt_re`,
  `Papers.arxiv_2105_14537.analyticOnNhd_riemannZeta_sub_one_div_half_lt_re_ne_one_iff`,
  `Papers.arxiv_2105_14537.analyticOnNhd_update_riemannZeta_sub_one_div_half_lt_re_iff`,
  `Papers.arxiv_2105_14537.exists_analyticOnNhd_eq_LSeries_totient_half_lt_re_iff`.
- Totient characterization of primes (`fib.tex:299-301`):
  `Papers.arxiv_2105_14537.pos_totient_eq_sub_one_eq_primes`.

## Formalization Notes

- **Remainder exponent in Equation (1.6) (`arXiv:2105.14537v2`, `fib.tex:282`)**: Using the
  convention `{α} = 1` unconditionally and `{α} = α` iff `RiemannHypothesis` (`fib.tex:240-241`),
  line 282 writes $\sum_{n=1}^R \Phi(n) = \frac{R^2}{2 \zeta(2)} + O(R^{\{1/2\}} \log R)$. While the
  unconditional `{1/2} = 1` case $O(R \log R)$ holds by Mertens's 1874 theorem
  (`Papers.arxiv_2105_14537.sum_totient_sub_div_two_mul_riemannZeta_two_isBigO`), the conditional
  `{1/2} = 1/2` branch $O(R^{1/2} \log R)$ does not hold (even unconditionally it is false,
  regardless of `RiemannHypothesis`): at every prime $p$, the remainder $E(R) = \sum_{n=1}^R \Phi(n)
  - \frac{R^2}{2 \zeta(2)}$ jumps by $E(p) - E(p - 1) = (1 - \frac{6}{\pi^2}) p - (1 -
  \frac{3}{\pi^2}) \ge \frac{p}{6}$ for $p \ge 6$ because $\frac{6}{\pi^2} < \frac{2}{3} < 1$
  (`Papers.arxiv_2105_14537.totient_error_prime_sub`). Hence $E(R)$ is neither $o(R)$
  (`Papers.arxiv_2105_14537.not_totient_error_isLittleO_id`) nor $O(R^{1/2} \log R)$
  (`Papers.arxiv_2105_14537.not_totient_error_isBigO_sqrt_mul_log`) as $R \to \infty$.
-/

public section

namespace Papers.arxiv_2105_14537

open scoped Topology LSeries.notation

namespace ArithmeticFunction
export PaperLib.ArithmeticFunction (mertensNat mertensNat_def abs_mertensNat_le)
end ArithmeticFunction

/-! ### Part 1: Primes, Free Monoid $\mathbb{N}^+$, and Free Abelian Group $\mathbb{Q}^+$ -/

/-- Multiplicative indecomposables of $\mathbb{N}^{++} = \{n \in \mathbb{N} \mid 1 < n\}$ coincide
with the prime numbers: $\mathbb{N}^{++} \setminus (\mathbb{N}^{++} \bullet \mathbb{N}^{++}) =
\mathcal{P}$. -/
theorem indecomposable_gt_one_eq_primes :
    {n : ℕ | 1 < n} \ {m : ℕ | ∃ a > 1, ∃ b > 1, m = a * b} = {p : ℕ | p.Prime} := by
  ext n; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨hn, hno⟩
    have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨k, hk_eq⟩ := Nat.minFac_dvd n
    have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hk_eq; omega
    by_cases hk1 : k = 1
    · subst hk1; rw [hk_eq, mul_one]; exact hp
    · exact False.elim (hno ⟨n.minFac, hp.one_lt, k, by omega, hk_eq⟩)
  · intro hp
    refine ⟨hp.one_lt, fun ⟨a, ha, b, hb, hab_eq⟩ ↦ ?_⟩
    rcases (Nat.dvd_prime hp).mp ⟨b, hab_eq⟩ with rfl | rfl <;> nlinarith

private noncomputable def pnatToFinsuppPrimes (n : ℕ+) : {p : ℕ // p.Prime} →₀ ℕ :=
  Finsupp.subtypeDomain Nat.Prime (n : ℕ).factorization

private def primeToPNat (p : {p : ℕ // p.Prime}) : ℕ+ := ⟨p.1, p.2.pos⟩

private noncomputable def finsuppPrimesToPNat (f : {p : ℕ // p.Prime} →₀ ℕ) : ℕ+ :=
  f.prod (fun p k ↦ primeToPNat p ^ k)

private lemma coe_finsuppPrimesToPNat (f : {p : ℕ // p.Prime} →₀ ℕ) :
    (finsuppPrimesToPNat f : ℕ) = f.prod (fun p k ↦ p.1 ^ k) :=
  (map_prod PNat.coeMonoidHom (fun p ↦ primeToPNat p ^ f p) f.support).trans
    (Finset.prod_congr rfl fun p _ ↦ PNat.pow_coe (primeToPNat p) (f p))

private lemma finsuppPrimesToPNat_pnatToFinsuppPrimes (n : ℕ+) :
    finsuppPrimesToPNat (pnatToFinsuppPrimes n) = n := by
  apply PNat.eq
  rw [coe_finsuppPrimesToPNat, pnatToFinsuppPrimes, Finsupp.prod, Finsupp.support_subtypeDomain]
  exact (Finset.prod_bij (fun p _ ↦ p.1) (fun _ hp ↦ Finset.mem_subtype.mp hp)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, Nat.prime_of_mem_primeFactors (Nat.support_factorization (n : ℕ) ▸ hx)⟩,
      Finset.mem_subtype.mpr hx, rfl⟩)
    (fun _ _ ↦ rfl)).trans ((n : ℕ).prod_factorization_pow_eq_self n.ne_zero)

private lemma pnatToFinsuppPrimes_finsuppPrimesToPNat (f : {p : ℕ // p.Prime} →₀ ℕ) :
    pnatToFinsuppPrimes (finsuppPrimesToPNat f) = f := by
  classical
  ext q
  simp only [pnatToFinsuppPrimes, Finsupp.subtypeDomain_apply, coe_finsuppPrimesToPNat,
    Finsupp.prod]
  rw [Nat.factorization_prod_apply (fun p _ ↦ pow_ne_zero _ p.2.ne_zero)]
  have hterm : ∀ p ∈ f.support, (p.1 ^ f p).factorization q.1 = if p = q then f q else 0 := by
    intro p _
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, p.2.factorization,
      Finsupp.single_apply]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h)
      simp [hpq, hne]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hq : q ∈ f.support <;> simp [hq, Finsupp.notMem_support_iff.mp]

/-- Free commutative monoid isomorphism $\mathbb{N}^+ \simeq^* \bigoplus_{p \in \mathcal{P}}
\mathbb{N}$ induced by prime factorization. -/
noncomputable def pnatMulEquivFinsuppPrimes :
    ℕ+ ≃* Multiplicative ({p : ℕ // p.Prime} →₀ ℕ) where
  toFun n := Multiplicative.ofAdd (pnatToFinsuppPrimes n)
  invFun e := finsuppPrimesToPNat (Multiplicative.toAdd e)
  left_inv := finsuppPrimesToPNat_pnatToFinsuppPrimes
  right_inv e := by
    change Multiplicative.ofAdd (pnatToFinsuppPrimes (finsuppPrimesToPNat e.toAdd)) = e
    rw [pnatToFinsuppPrimes_finsuppPrimesToPNat]; rfl
  map_mul' a b := by
    rw [← ofAdd_add]; congr 1
    simp only [pnatToFinsuppPrimes, PNat.mul_coe, Nat.factorization_mul a.ne_zero b.ne_zero,
      Finsupp.subtypeDomain_add]

lemma toAdd_pnatMulEquivFinsuppPrimes_def (n : ℕ+) :
    Multiplicative.toAdd (pnatMulEquivFinsuppPrimes n) =
      Finsupp.subtypeDomain Nat.Prime (n : ℕ).factorization := by rfl

/-- Evaluation of `pnatMulEquivFinsuppPrimes` at a prime $p$: multiplicity in $n$. -/
@[simp, grind =]
lemma toAdd_pnatMulEquivFinsuppPrimes_apply (n : ℕ+) (p : {p : ℕ // p.Prime}) :
    Multiplicative.toAdd (pnatMulEquivFinsuppPrimes n) p = (n : ℕ).factorization p.1 := by rfl

/-- Evaluation of `pnatMulEquivFinsuppPrimes.symm` as the prime-power product $\prod_p p^{e(p)}$. -/
@[simp, grind =]
lemma coe_pnatMulEquivFinsuppPrimes_symm_apply
    (e : Multiplicative ({p : ℕ // p.Prime} →₀ ℕ)) :
    ((pnatMulEquivFinsuppPrimes.symm e : ℕ+) : ℕ) =
      (Multiplicative.toAdd e).prod (fun p k ↦ p.1 ^ k) :=
  coe_finsuppPrimesToPNat e.toAdd

private noncomputable def pnatVal (n : ℕ+) : {p : ℕ // p.Prime} →₀ ℤ :=
  (pnatToFinsuppPrimes n).mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero

private lemma pnatVal_apply (n : ℕ+) (p : {p : ℕ // p.Prime}) :
    pnatVal n p = ((n : ℕ).factorization p.1 : ℤ) := rfl

private lemma pnatVal_one : pnatVal 1 = 0 := by ext p; simp [pnatVal_apply]

private lemma pnatVal_mul (a b : ℕ+) : pnatVal (a * b) = pnatVal a + pnatVal b := by
  ext p; simp [pnatVal_apply, PNat.mul_coe, Nat.factorization_mul a.ne_zero b.ne_zero]

private def posRatNumPNat (q : {q : ℚ // 0 < q}) : ℕ+ :=
  ⟨q.1.num.natAbs, Int.natAbs_pos.mpr (Rat.num_pos.mpr q.2).ne'⟩

private def posRatDenPNat (q : {q : ℚ // 0 < q}) : ℕ+ := ⟨q.1.den, q.1.den_pos⟩

private lemma posRat_num_eq_mul_den (q : {q : ℚ // 0 < q}) :
    ((posRatNumPNat q : ℕ) : ℚ) = q.1 * ((posRatDenPNat q : ℕ) : ℚ) := by
  have hcast : ((posRatNumPNat q : ℕ) : ℚ) = (q.1.num : ℚ) := by
    change ((q.1.num.natAbs : ℕ) : ℚ) = (q.1.num : ℚ)
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.mpr q.2).le]
  rw [hcast]; change (q.1.num : ℚ) = q.1 * (q.1.den : ℚ)
  exact (div_mul_cancel₀ (q.1.num : ℚ) (Nat.cast_ne_zero.mpr q.1.den_nz)).symm.trans
    (congrArg (· * (q.1.den : ℚ)) q.1.num_div_den)

private noncomputable def posRatToFinsuppHom :
    {q : ℚ // 0 < q} →* Multiplicative ({p : ℕ // p.Prime} →₀ ℤ) where
  toFun q := Multiplicative.ofAdd (pnatVal (posRatNumPNat q) - pnatVal (posRatDenPNat q))
  map_one' := by simp [show posRatNumPNat 1 = 1 from PNat.eq rfl,
    show posRatDenPNat 1 = 1 from PNat.eq rfl, pnatVal_one]
  map_mul' a b := by
    have hcross_rat :
        ((posRatNumPNat (a * b) * (posRatDenPNat a * posRatDenPNat b) : ℕ+) : ℚ) =
          (((posRatNumPNat a * posRatNumPNat b) * posRatDenPNat (a * b) : ℕ+) : ℚ) := by
      push_cast
      have hab := posRat_num_eq_mul_den (a * b)
      have ha := posRat_num_eq_mul_den a
      have hb := posRat_num_eq_mul_den b
      change ((posRatNumPNat (a * b) : ℕ) : ℚ) *
          (((posRatDenPNat a : ℕ) : ℚ) * ((posRatDenPNat b : ℕ) : ℚ)) =
        (((posRatNumPNat a : ℕ) : ℚ) * ((posRatNumPNat b : ℕ) : ℚ)) *
          ((posRatDenPNat (a * b) : ℕ) : ℚ)
      rw [hab, ha, hb]
      change (a.1 * b.1) * ((posRatDenPNat (a * b) : ℕ) : ℚ) *
          (((posRatDenPNat a : ℕ) : ℚ) * ((posRatDenPNat b : ℕ) : ℚ)) = _; ring
    have hcross := PNat.eq (Nat.cast_injective (R := ℚ) hcross_rat)
    rw [← ofAdd_add]; congr 1; ext p
    have hp := congrArg (fun x ↦ pnatVal x p) hcross
    simp only [pnatVal_mul, Finsupp.add_apply, Finsupp.sub_apply] at hp ⊢; omega

private noncomputable def finsuppToPosRatHom :
    Multiplicative ({p : ℕ // p.Prime} →₀ ℤ) →* {q : ℚ // 0 < q} where
  toFun e :=
    ⟨(Multiplicative.toAdd e).prod (fun p k ↦ (p.1 : ℚ) ^ k),
      Finset.prod_pos fun p _ ↦ zpow_pos (Nat.cast_pos.mpr p.2.pos) _⟩
  map_one' := by ext; simp
  map_mul' a b := by
    ext; change ((a.toAdd + b.toAdd).prod _) = (a.toAdd.prod _) * (b.toAdd.prod _)
    exact Finsupp.prod_add_index' (fun _ ↦ zpow_zero _)
      (fun p _ _ ↦ zpow_add₀ (Nat.cast_ne_zero.mpr p.2.ne_zero) _ _)

private lemma finsuppToPosRat_pnatVal (n : ℕ+) :
    finsuppToPosRatHom (Multiplicative.ofAdd (pnatVal n)) =
      ⟨(n : ℚ), Nat.cast_pos.mpr n.pos⟩ := by
  ext; change (pnatVal n).prod (fun p k ↦ (p.1 : ℚ) ^ k) = ((n : ℕ) : ℚ)
  rw [pnatVal, Finsupp.prod_mapRange_index (fun _ ↦ zpow_zero _)]
  have hcast : (pnatToFinsuppPrimes n).prod (fun p (k : ℕ) ↦ (p.1 : ℚ) ^ (k : ℤ)) =
      (((pnatToFinsuppPrimes n).prod (fun p k ↦ p.1 ^ k) : ℕ) : ℚ) := by
    simp [Finsupp.prod, Nat.cast_prod, zpow_natCast]
  rw [hcast, ← coe_finsuppPrimesToPNat, finsuppPrimesToPNat_pnatToFinsuppPrimes]

/-- Free abelian group isomorphism $\mathbb{Q}^+ \simeq^* \bigoplus_{p \in \mathcal{P}} \mathbb{Z}$
induced by signed prime valuations. -/
noncomputable def posRatMulEquivFinsuppPrimes :
    {q : ℚ // 0 < q} ≃* Multiplicative ({p : ℕ // p.Prime} →₀ ℤ) where
  toFun := posRatToFinsuppHom
  invFun := finsuppToPosRatHom
  left_inv q := by
    have hnat : ∀ m : ℕ+,
        posRatToFinsuppHom ⟨(m : ℚ), Nat.cast_pos.mpr m.pos⟩ =
          Multiplicative.ofAdd (pnatVal m) := fun m ↦ by
      apply Multiplicative.toAdd.injective; ext p
      change pnatVal (posRatNumPNat _) p - pnatVal (posRatDenPNat _) p = pnatVal m p
      rw [show posRatNumPNat ⟨(m : ℚ), Nat.cast_pos.mpr m.pos⟩ = m from
          PNat.eq (by simp [posRatNumPNat]),
        show posRatDenPNat ⟨(m : ℚ), Nat.cast_pos.mpr m.pos⟩ = 1 from
          PNat.eq (by simp [posRatDenPNat]),
        pnatVal_one, Finsupp.coe_zero, Pi.zero_apply, sub_zero]
    have hq_eq : q * ⟨(posRatDenPNat q : ℚ), Nat.cast_pos.mpr (posRatDenPNat q).pos⟩ =
        ⟨(posRatNumPNat q : ℚ), Nat.cast_pos.mpr (posRatNumPNat q).pos⟩ :=
      Subtype.ext (posRat_num_eq_mul_den q).symm
    have h1 : finsuppToPosRatHom (posRatToFinsuppHom q) *
        ⟨(posRatDenPNat q : ℚ), Nat.cast_pos.mpr (posRatDenPNat q).pos⟩ =
        ⟨(posRatNumPNat q : ℚ), Nat.cast_pos.mpr (posRatNumPNat q).pos⟩ := by
      rw [← finsuppToPosRat_pnatVal (posRatDenPNat q), ← hnat, ← map_mul, ← map_mul,
        hq_eq, hnat, finsuppToPosRat_pnatVal]
    exact mul_right_cancel (h1.trans hq_eq.symm)
  right_inv e := by
    classical
    let ψ := posRatToFinsuppHom.comp finsuppToPosRatHom
    suffices ∀ f : {p : ℕ // p.Prime} →₀ ℤ, ψ (Multiplicative.ofAdd f) = Multiplicative.ofAdd f by
      exact this e.toAdd
    intro f; induction f using Finsupp.induction with
    | zero => exact ψ.map_one
    | single_add p k g _ _ ih =>
      rw [ofAdd_add, map_mul, ih, mul_left_inj]
      have h1 : ψ (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) =
          Multiplicative.ofAdd (Finsupp.single p (1 : ℤ)) := by
        apply Multiplicative.toAdd.injective; ext q
        have hval : finsuppToPosRatHom (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) =
            ⟨(p.1 : ℚ), Nat.cast_pos.mpr p.2.pos⟩ := by ext; simp [finsuppToPosRatHom]
        change (posRatToFinsuppHom (finsuppToPosRatHom _)).toAdd q = _; rw [hval]
        change pnatVal (posRatNumPNat ⟨(p.1 : ℚ), Nat.cast_pos.mpr p.2.pos⟩) q -
            pnatVal (posRatDenPNat ⟨(p.1 : ℚ), Nat.cast_pos.mpr p.2.pos⟩) q =
          Finsupp.single p (1 : ℤ) q
        rw [pnatVal_apply, pnatVal_apply]
        simp only [posRatNumPNat, posRatDenPNat, Rat.num_natCast, Int.natAbs_natCast,
          Rat.den_natCast, PNat.mk_coe, Nat.factorization_one, Finsupp.coe_zero, Pi.zero_apply,
          Nat.cast_zero, sub_zero, Finsupp.single_apply]
        by_cases hpq : p = q
        · subst hpq; simp [p.2.factorization_self]
        · rw [p.2.factorization, Finsupp.single_eq_of_ne fun h ↦ hpq (Subtype.ext h.symm)]
          simp [hpq]
      rw [show Multiplicative.ofAdd (Finsupp.single p k) =
          (Multiplicative.ofAdd (Finsupp.single p (1 : ℤ))) ^ k by
            rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one],
        map_zpow, h1]
  map_mul' := posRatToFinsuppHom.map_mul

lemma toAdd_posRatMulEquivFinsuppPrimes_def (q : {q : ℚ // 0 < q}) :
    Multiplicative.toAdd (posRatMulEquivFinsuppPrimes q) =
      Finsupp.subtypeDomain Nat.Prime
        (q.1.num.natAbs.factorization.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) -
      Finsupp.subtypeDomain Nat.Prime
        (q.1.den.factorization.mapRange (Nat.cast : ℕ → ℤ) Nat.cast_zero) := by
  ext p; rfl

/-- Evaluation of `posRatMulEquivFinsuppPrimes` at a prime $p$ as signed valuation. -/
@[simp, grind =]
lemma toAdd_posRatMulEquivFinsuppPrimes_apply (q : {q : ℚ // 0 < q}) (p : {p : ℕ // p.Prime}) :
    Multiplicative.toAdd (posRatMulEquivFinsuppPrimes q) p =
      (q.1.num.natAbs.factorization p.1 : ℤ) - (q.1.den.factorization p.1 : ℤ) := by rfl

/-- Evaluation of `posRatMulEquivFinsuppPrimes.symm` as the signed prime-power product. -/
@[simp, grind =]
lemma coe_posRatMulEquivFinsuppPrimes_symm_apply
    (e : Multiplicative ({p : ℕ // p.Prime} →₀ ℤ)) :
    (posRatMulEquivFinsuppPrimes.symm e : ℚ) =
      (Multiplicative.toAdd e).prod (fun p k ↦ (p.1 : ℚ) ^ k) := by rfl

/-- Evaluation of `posRatMulEquivFinsuppPrimes` on `v : PosRatPair` ($v \mapsto y / x$). -/
@[grind =]
lemma toAdd_posRatMulEquivFinsuppPrimes_orderIsoPosRat_apply
    (v : PosRatPair) (p : {p : ℕ // p.Prime}) :
    Multiplicative.toAdd (posRatMulEquivFinsuppPrimes (PosRatPair.orderIsoPosRat v)) p =
      (v.y.factorization p.1 : ℤ) - (v.x.factorization p.1 : ℤ) := by simp

/-- Characterization of the prime numbers via Euler's totient function:
$\{n \in \mathbb{N}^+ \mid \Phi(n) = n - 1\} = \mathcal{P}$. -/
theorem pos_totient_eq_sub_one_eq_primes :
    {n : ℕ | 0 < n ∧ Nat.totient n = n - 1} = {p : ℕ | p.Prime} := by
  ext n; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨hn, ht⟩ ↦ (Nat.totient_eq_iff_prime hn).mp ht,
    fun hp ↦ ⟨hp.pos, Nat.totient_prime hp⟩⟩

/-! ### Part 2: Reciprocal Zeta Function, Möbius L-Series, Mertens Sums, and RH Bridges -/

/-- Unconditional Euler product and Möbius Dirichlet series representation of $\zeta(s)^{-1}$ on
$\mathrm{Re}(s) > 1$:
$\frac{1}{\zeta(s)} = \prod_{p \in \mathcal{P}} (1 - p^{-s}) = \sum_{n \ge 1} \frac{\mu(n)}{n^s}$.
-/
theorem inv_riemannZeta_eq_eulerProduct_and_LSeries_moebius {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s)⁻¹ = (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))) ∧
      (∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))) =
        LSeries (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s :=
  ⟨(PaperLib.ArithmeticFunction.LSeries_moebius hs).symm.trans
    (PaperLib.ArithmeticFunction.LSeries_moebius_eulerProduct_tprod hs).symm,
    PaperLib.ArithmeticFunction.LSeries_moebius_eulerProduct_tprod hs⟩

private lemma isPreconnected_re_gt_sdiff_real (σ B : ℝ) {S : Set ℂ}
    (hS_im : ∀ w ∈ S, w.im = 0) (hS_re : ∀ w ∈ S, w.re ≤ B) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ∉ S} := by
  let U : Set ℂ := {s : ℂ | σ < s.re ∧ s ∉ S}
  let R : ℝ := max σ B + 1
  have hR_σ : σ < R := lt_of_le_of_lt (le_max_left σ B) (lt_add_one _)
  have hR_B : B < R := lt_of_le_of_lt (le_max_right σ B) (lt_add_one _)
  refine isPreconnected_of_forall (R : ℂ) fun z hz ↦ ?_
  let q : ℂ := if 0 ≤ z.im then (R : ℂ) + Complex.I else (R : ℂ) - Complex.I
  have hq_re : q.re = R := by by_cases h : 0 ≤ z.im <;> simp [q, h]
  have hseg1 : segment ℝ (R : ℂ) q ⊆ U := by
    rintro w ⟨a, b, _, _, hab, rfl⟩
    have hw_re : (a • (R : ℂ) + b • q).re = R := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hq_re]; linear_combination R * hab
    exact ⟨by rw [hw_re]; exact hR_σ, fun hmem ↦ not_le_of_gt hR_B (hw_re ▸ hS_re _ hmem)⟩
  have hseg2 : segment ℝ q z ⊆ U := by
    rintro w ⟨a, b, ha, hb, hab, rfl⟩
    have hw_re : σ < (a • q + b • z).re := by
      simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hq_re]
      have hσ_comb : σ = a * σ + b * σ := by linear_combination -σ * hab
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        subst hb1; linarith [hz.1]
      · linarith [mul_lt_mul_of_pos_left hR_σ ha_pos, mul_le_mul_of_nonneg_left hz.1.le hb]
    refine ⟨hw_re, fun hmem ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; rw [zero_smul, one_smul, zero_add] at hmem; exact hz.2 hmem
    · have him0 := hS_im _ hmem
      by_cases hzim : 0 ≤ z.im
      · have hw_im : 0 < (a • q + b • z).im := by
          simp only [q, hzim, ↓reduceIte, Complex.add_im, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.I_im]; nlinarith
        linarith
      · have hw_im : (a • q + b • z).im < 0 := by
          simp only [q, hzim, ↓reduceIte, Complex.add_im, Complex.sub_im, Complex.real_smul,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
            Complex.I_im]; nlinarith
        linarith
  refine ⟨segment ℝ (R : ℂ) q ∪ segment ℝ q z, Set.union_subset hseg1 hseg2,
    Or.inl (left_mem_segment ℝ _ _), Or.inr (right_mem_segment ℝ _ _), ?_⟩
  exact (convex_segment (R : ℂ) q).isPreconnected.union'
    ⟨q, right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩ (convex_segment q z).isPreconnected

private lemma isPreconnected_re_gt_ne_one (σ : ℝ) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ≠ 1} := by
  simpa only [Set.mem_singleton_iff] using
    isPreconnected_re_gt_sdiff_real σ 1 (S := {(1 : ℂ)})
      (by rintro _ rfl; simp) (by rintro _ rfl; norm_num)

private lemma moebius_sum_isBigO_iff {σ : ℝ} :
    ((fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ σ)) ↔
      (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
        (fun R : ℕ ↦ (R : ℝ) ^ σ) := by
  have hsum : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℂ) =
      (ArithmeticFunction.mertensNat n : ℂ) := fun n ↦ by simp [ArithmeticFunction.mertensNat_def]
  rw [Asymptotics.isBigO_iff, Asymptotics.isBigO_iff]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.mono fun n hn ↦ by simpa [hsum] using hn⟩,
    fun ⟨c, hc⟩ ↦ ⟨c, hc.mono fun n hn ↦ by simpa [hsum] using hn⟩⟩

/-- **Mertens Partial-Sum to Quasi-Riemann Hypothesis Bridge**: for $1 / 2 \le \sigma < 1$, if
$M(R) = O(R^\sigma)$ as $R \to \infty$, then `QuasiRiemannHypothesis σ` holds. -/
theorem quasiRiemannHypothesis_of_mertensNat_isBigO {σ : ℝ} (hσ₀ : 1 / 2 ≤ σ) (hσ₁ : σ < 1)
    (hO : (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ σ)) :
    QuasiRiemannHypothesis σ := by
  let f : ℕ → ℂ := fun n ↦ (ArithmeticFunction.moebius n : ℂ)
  have hOf := moebius_sum_isBigO_iff.mpr hO
  let g : ℂ → ℂ := fun s ↦
    s * ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f k) * (t : ℂ) ^ (-(s + 1))
  let U : Set ℂ := {s : ℂ | σ < s.re ∧ s ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hg_diff : DifferentiableOn ℂ g U :=
    (TauCeti.LSeries.differentiableOn_mul_integral_of_isBigO f hOf).mono
      fun _ (hs : _ ∧ _) ↦ hs.1
  have hF_an : AnalyticOnNhd ℂ (fun s ↦ riemannZeta s * g s - 1) U :=
    (((differentiableOn_riemannZeta.mono (fun _ hs ↦ hs.2 : U ⊆ {1}ᶜ)).mul hg_diff).sub
      (differentiableOn_const 1)).analyticOnNhd hU_open
  have hev : (fun s ↦ riemannZeta s * g s - 1) =ᶠ[𝓝 (2 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hg_eq : g z = (riemannZeta z)⁻¹ := by
      dsimp only [g]
      rw [← LSeries_eq_mul_integral f (by linarith) (by linarith [Set.mem_ofPred_eq.mp hz])
        (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hz) hOf]
      exact PaperLib.ArithmeticFunction.LSeries_moebius hz
    rw [Pi.zero_apply, hg_eq, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hz), sub_self]
  have hzero := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_re_gt_ne_one σ) ⟨by simp; linarith, by norm_num⟩ hev
  rw [quasiRiemannHypothesis_iff_ne_zero_of_lt_re (by linarith)]
  intro s hs_re hs_ne hζ
  have h1 := hzero ⟨hs_re, hs_ne⟩; simp [hζ] at h1

/-- If $M(R) = O(R^{1/2 + \varepsilon})$ for every $\varepsilon > 0$, then `RiemannHypothesis`
holds. -/
theorem riemannHypothesis_of_forall_mertensNat_isBigO_rpow
    (h : ∀ ε : ℝ, 0 < ε →
      (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
        (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 + ε))) :
    RiemannHypothesis := by
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro s hs hs₁
  let ε : ℝ := (min s.re 1 - 1 / 2) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith [lt_min hs (by norm_num : (1 / 2 : ℝ) < 1)]
  have hq := quasiRiemannHypothesis_of_mertensNat_isBigO (σ := 1 / 2 + ε) (by linarith)
    (by dsimp [ε]; linarith [min_le_right s.re 1]) (h ε hε)
  exact (quasiRiemannHypothesis_iff_ne_zero_of_lt_re (by linarith)).mp hq s
    (by dsimp [ε]; linarith [min_le_left s.re 1]) hs₁

/-- If $M(R) = O(R^{1/2} \log R)$, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_mertensNat_isBigO_sqrt_mul_log
    (h : (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ) * Real.log R)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_forall_mertensNat_isBigO_rpow fun ε hε ↦ h.trans ?_
  refine ((Asymptotics.isBigO_refl (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop).mul
    ((isLittleO_log_rpow_atTop hε).isBigO.comp_tendsto tendsto_natCast_atTop_atTop)).congr'
    Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  exact (Real.rpow_add (Nat.cast_pos.mpr hR) (1 / 2) ε).symm

/-- Equivalence between ordinary convergence of $\sum_{n \ge 1} \mu(n) n^{-s}$ throughout
$\mathrm{Re}(s) > 1 / 2$ and the partial-sum bound $M(R) = O(R^{1/2 + \varepsilon})$ for every
$\varepsilon > 0$. -/
theorem forall_lSeriesConverges_moebius_half_lt_re_iff :
    (∀ s : ℂ, 1 / 2 < s.re →
      TauCeti.LSeriesConverges (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) s) ↔
      ∀ ε : ℝ, 0 < ε →
        (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
          (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 + ε)) := by
  refine ⟨fun hconv ε hε ↦ moebius_sum_isBigO_iff.mp ?_, fun hO s hs ↦ ?_⟩
  · simpa using (hconv ((1 / 2 + ε : ℝ) : ℂ) (by simp [hε])).sum_Icc_isBigO_rpow
      (by simp; linarith)
  · let ε : ℝ := (s.re - 1 / 2) / 2
    exact TauCeti.LSeriesConverges_of_sum_isBigO
      (moebius_sum_isBigO_iff.mpr (hO ε (by dsimp [ε]; linarith))) (by dsimp [ε]; linarith)

/-- If the Möbius Dirichlet series $\sum_{n \ge 1} \mu(n) n^{-\sigma}$ converges ordinarily for
every real $\sigma > 1 / 2$, then `RiemannHypothesis` holds. -/
theorem riemannHypothesis_of_forall_lSeriesConverges_moebius
    (h : ∀ σ : ℝ, 1 / 2 < σ →
      TauCeti.LSeriesConverges (fun n ↦ (ArithmeticFunction.moebius n : ℂ)) σ) :
    RiemannHypothesis :=
  riemannHypothesis_of_forall_mertensNat_isBigO_rpow fun ε hε ↦ moebius_sum_isBigO_iff.mp <| by
    simpa using (h (1 / 2 + ε) (by linarith)).sum_Icc_isBigO_rpow (by simp; linarith)

/-- Existence of a holomorphic continuation of $\zeta(s)^{-1}$ from $\mathrm{Re}(s) > 1$ to
$\{\mathrm{Re}(s) > 1 / 2, s \ne 1\}$ is equivalent to `RiemannHypothesis`. -/
theorem exists_differentiableOn_eq_inv_riemannZeta_half_lt_re_iff :
    (∃ h : ℂ → ℂ, DifferentiableOn ℂ h {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ∧
      ∀ s : ℂ, 1 < s.re → h s = (riemannZeta s)⁻¹) ↔ RiemannHypothesis := by
  let U : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1}
  constructor
  · rintro ⟨h, hh_diff, hh_eq⟩
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
    have hF_an : AnalyticOnNhd ℂ (fun s ↦ riemannZeta s * h s - 1) U :=
      (((differentiableOn_riemannZeta.mono (fun _ hs ↦ hs.2 : U ⊆ {1}ᶜ)).mul hh_diff).sub
        (differentiableOn_const 1)).analyticOnNhd hU_open
    have hev : (fun s ↦ riemannZeta s * h s - 1) =ᶠ[𝓝 (2 : ℂ)] 0 := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
      rw [Pi.zero_apply, hh_eq z hz, mul_inv_cancel₀ (riemannZeta_ne_zero_of_one_lt_re hz),
        sub_self]
    have hzero := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isPreconnected_re_gt_ne_one (1 / 2)) ⟨by norm_num, by norm_num⟩ hev
    rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
    intro s hs hs₁ hζ
    have h1 := hzero ⟨hs, hs₁⟩; simp [hζ] at h1
  · exact fun hRH ↦ ⟨fun s ↦ (riemannZeta s)⁻¹, fun s hs ↦ ((differentiableAt_riemannZeta hs.2).inv
      (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH s hs.1 hs.2)).differentiableWithinAt,
      fun _ _ ↦ rfl⟩

/-- Complex differentiability of $s \mapsto \zeta(s)^{-1}$ on
$\{\mathrm{Re}(s) > 1 / 2, s \ne 1\}$ is equivalent to `RiemannHypothesis`. -/
theorem differentiableOn_inv_riemannZeta_half_lt_re_iff :
    DifferentiableOn ℂ (fun s : ℂ ↦ (riemannZeta s)⁻¹) {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1} ↔
      RiemannHypothesis :=
  ⟨fun h ↦ exists_differentiableOn_eq_inv_riemannZeta_half_lt_re_iff.mp ⟨_, h, fun _ _ ↦ rfl⟩,
    fun hRH _ hs ↦ ((differentiableAt_riemannZeta hs.2).inv
      (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH _ hs.1 hs.2)).differentiableWithinAt⟩

/-- Ramanujan--Farey exponential sum identity for the Mertens function: for all $R \in \mathbb{N}$,
$M(R) = \sum_{1 \le x \le y \le R, \gcd(x, y) = 1} e^{2\pi i x / y}$. -/
theorem mertensNat_eq_sum_coprime_le_exp (R : ℕ) :
    (ArithmeticFunction.mertensNat R : ℂ) =
      ∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        (fun p ↦ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2),
        Complex.exp (2 * Real.pi * Complex.I * ((p.1 : ℂ) / (p.2 : ℂ))) := by
  have hpart : (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        (fun p ↦ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2) =
      (Finset.Icc 1 R).biUnion fun y ↦
        ((Finset.Icc 1 y).filter (·.Coprime y)).image fun x ↦ (x, y) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨⟨⟨hx1, _⟩, ⟨hy1, hyR⟩⟩, hxy, hcop⟩ ↦
        ⟨y, ⟨hy1, hyR⟩, x, ⟨⟨hx1, hxy⟩, hcop⟩, rfl, rfl⟩,
      fun ⟨_, ⟨hy1, hyR⟩, _, ⟨⟨hx1, hxy⟩, hcop⟩, rfl, rfl⟩ ↦
        ⟨⟨⟨hx1, hxy.trans hyR⟩, ⟨hy1, hyR⟩⟩, hxy, hcop⟩⟩
  rw [hpart, Finset.sum_biUnion]
  · rw [ArithmeticFunction.mertensNat_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
    rcases eq_or_lt_of_le (Finset.mem_Icc.mp hy).1 with rfl | hy2
    · rw [show (Finset.Icc 1 1).filter (·.Coprime 1) = {1} by decide, Finset.sum_singleton]
      simp [Complex.exp_two_pi_mul_I]
    · have hy_pos : 0 < y := by omega
      have hset : (Finset.Icc 1 y).filter (·.Coprime y) =
          (Finset.range y).filter (·.Coprime y) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
        refine ⟨fun ⟨⟨_, hxy⟩, hcop⟩ ↦ ⟨?_, hcop⟩, fun ⟨hlt, hcop⟩ ↦ ⟨⟨?_, hlt.le⟩, hcop⟩⟩
        · rcases eq_or_lt_of_le hxy with rfl | hlt
          · simp at hcop; omega
          · exact hlt
        · rcases Nat.eq_zero_or_pos x with rfl | hx_pos
          · simp at hcop; omega
          · exact hx_pos
      rw [← IsPrimitiveRoot.sum_coprime_pow_eq_moebius hy_pos
        (Complex.isPrimitiveRoot_exp y hy_pos.ne'), hset]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Complex.exp_nat_mul]; congr 1; ring
  · intro y₁ _ y₂ _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩; exact hne (Prod.mk.inj heq).2.symm

/-- The finite set $c_R = \{v \in \underline{\mathbb{Q}}^+ \mid |v|_1 \le R\}$ of reduced positive
rational pairs with $\ell^1$ norm $x + y \le R$. -/
def posRatBoundedFinset (R : ℕ) : Finset PosRatPair :=
  (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
    fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2).attach).map
    ⟨fun q ↦
      ⟨q.1.1, q.1.2,
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).1).1,
        (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).2).1,
        (Finset.mem_filter.mp q.2).2.2⟩,
      fun _ _ h ↦ Subtype.ext (Prod.ext (congrArg PosRatPair.x h) (congrArg PosRatPair.y h))⟩

lemma posRatBoundedFinset_def (R : ℕ) :
    posRatBoundedFinset R =
      (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2).attach).map
        ⟨fun q ↦
          ⟨q.1.1, q.1.2,
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).1).1,
            (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp q.2).1).2).1,
            (Finset.mem_filter.mp q.2).2.2⟩,
          fun _ _ h ↦
            Subtype.ext (Prod.ext (congrArg PosRatPair.x h) (congrArg PosRatPair.y h))⟩ := by rfl

/-- Membership characterization: $v \in c_R \iff x + y \le R$. -/
@[simp, grind =]
theorem mem_posRatBoundedFinset {R : ℕ} {v : PosRatPair} :
    v ∈ posRatBoundedFinset R ↔ v.l1Norm ≤ R := by
  rw [posRatBoundedFinset_def]
  simp only [Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter,
    Finset.mem_product, Finset.mem_Icc, PosRatPair.l1Norm_def]
  refine ⟨fun ⟨⟨_, _⟩, ⟨_, hsum, _⟩, h⟩ ↦ by cases h; exact hsum, fun hsum ↦ ?_⟩
  have hx := v.x_pos; have hy := v.y_pos
  exact ⟨(v.x, v.y), ⟨⟨⟨hx, by omega⟩, ⟨hy, by omega⟩⟩, hsum, v.coprime⟩, rfl⟩

@[simp, grind =]
lemma posRatBoundedFinset_zero : posRatBoundedFinset 0 = ∅ := by
  ext v; simp only [mem_posRatBoundedFinset, Finset.notMem_empty, iff_false]
  have := v.two_le_l1Norm; omega

@[simp, grind =]
lemma posRatBoundedFinset_one : posRatBoundedFinset 1 = ∅ := by
  ext v; simp only [mem_posRatBoundedFinset, Finset.notMem_empty, iff_false]
  have := v.two_le_l1Norm; omega

lemma card_posRatBoundedFinset_eq_card_filter (R : ℕ) :
    (posRatBoundedFinset R).card =
      ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2).card := by
  rw [posRatBoundedFinset_def, Finset.card_map, Finset.card_attach]

/-- `PosRatPair` exponential sum identity for the Mertens function: for all $R \ge 1$,
$M(R) = 1 + \sum_{(x, y) \in c_R} e^{2\pi i y / (x + y)}$. -/
theorem mertensNat_eq_one_add_sum_posRatBoundedFinset_exp {R : ℕ} (hR : 1 ≤ R) :
    (ArithmeticFunction.mertensNat R : ℂ) =
      1 + ∑ v ∈ posRatBoundedFinset R,
        Complex.exp (2 * Real.pi * Complex.I * ((v.y : ℂ) / ((v.x : ℂ) + (v.y : ℂ)))) := by
  rw [mertensNat_eq_sum_coprime_le_exp R]
  let S := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p ↦ p.1 ≤ p.2 ∧ Nat.Coprime p.1 p.2)
  have h11_mem : (1, 1) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨le_rfl, hR⟩, ⟨le_rfl, hR⟩⟩, le_rfl, Nat.coprime_one_left 1⟩
  rw [← Finset.add_sum_erase S _ h11_mem]
  have h11_val : Complex.exp (2 * Real.pi * Complex.I * (((1 : ℕ) : ℂ) / ((1 : ℕ) : ℂ))) = 1 := by
    simp [Complex.exp_two_pi_mul_I]
  rw [h11_val]; congr 1
  refine (Finset.sum_bij (fun v _ ↦ (v.y, v.x + v.y)) ?_ ?_ ?_ ?_).symm
  · intro v hv
    have hle := PosRatPair.l1Norm_def v ▸ mem_posRatBoundedFinset.mp hv
    have hx := v.x_pos; have hy := v.y_pos
    refine Finset.mem_erase.mpr ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hy, by omega⟩, ⟨by omega, hle⟩⟩, by omega,
      by simpa [add_comm] using Nat.coprime_add_self_right.mpr v.coprime.symm⟩
  · intro v₁ _ v₂ _ heq
    have hy_eq : v₁.y = v₂.y := (Prod.mk.inj heq).1
    have hsum_eq : v₁.x + v₁.y = v₂.x + v₂.y := (Prod.mk.inj heq).2
    exact PosRatPair.ext (by omega) hy_eq
  · intro p hp
    rcases Finset.mem_erase.mp hp with ⟨hne, hpS⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hpS
    rcases hpS with ⟨⟨⟨hx1, _⟩, ⟨_, hyR⟩⟩, hxy, hcop⟩
    have hlt : p.1 < p.2 := (eq_or_lt_of_le hxy).resolve_left fun heq ↦ by
      rw [← heq, Nat.coprime_self] at hcop
      exact hne (Prod.ext hcop (heq.symm.trans hcop))
    have hcop_sub : Nat.Coprime (p.2 - p.1) p.1 := by
      have h := hcop.symm
      rwa [show p.2 = p.1 + (p.2 - p.1) by omega, Nat.coprime_self_add_left] at h
    let v : PosRatPair := ⟨p.2 - p.1, p.1, by omega, hx1, hcop_sub⟩
    exact ⟨v, mem_posRatBoundedFinset.mpr (by simp [v, PosRatPair.l1Norm_def]; omega),
      Prod.ext rfl (by simp [v]; omega)⟩
  · intro v _; push_cast; ring_nf

/-- Coordinate-filter form of the `PosRatPair` Ramanujan--Farey exponential sum identity: for all
$R \ge 1$, $M(R) = 1 + \sum_{x, y \ge 1, x + y \le R, \gcd(x, y) = 1} e^{2\pi i y / (x + y)}$. -/
theorem mertensNat_eq_one_add_sum_coprime_add_le_exp {R : ℕ} (hR : 1 ≤ R) :
    (ArithmeticFunction.mertensNat R : ℂ) =
      1 + ∑ p ∈ (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        (fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2),
        Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) / ((p.1 : ℂ) + (p.2 : ℂ)))) := by
  rw [mertensNat_eq_one_add_sum_posRatBoundedFinset_exp hR, posRatBoundedFinset_def,
    Finset.sum_map]
  exact congrArg (1 + ·) (Finset.sum_attach
    ((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2))
    (fun p : ℕ × ℕ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((p.2 : ℂ) / ((p.1 : ℂ) + (p.2 : ℂ))))))

/-- Unconditional linear bound $M(R) = O(R)$ as $R \to \infty$. -/
theorem mertensNat_isBigO_id :
    (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards with R
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg R)]
  exact_mod_cast ArithmeticFunction.abs_mertensNat_le R

/-- Unconditional bound $M(R) = O(R \log R)$ corresponding to $\{1 / 2\} = 1$ in (1.3). -/
theorem mertensNat_isBigO_mul_log :
    (fun R : ℕ ↦ (ArithmeticFunction.mertensNat R : ℝ)) =O[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) * Real.log R) := by
  refine mertensNat_isBigO_id.trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [Filter.eventually_ge_atTop 3] with R hR
  have hlog1 : (1 : ℝ) ≤ Real.log (R : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr <|
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast hR)
  rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg R),
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg R) (zero_le_one.trans hlog1))]
  nlinarith [Nat.cast_nonneg (α := ℝ) R]

/-! ### Part 3: Summatory Totient Identities, Mertens Asymptotic, Erratum, and Totient L-Series -/

/-- Exact Farey-bounded cardinality identity for Euler's totient sum: for every $R \ge 1$,
$\sum_{n=1}^R \Phi(n) = 1 + \#\{v \in \underline{\mathbb{Q}}^+ \mid x + y \le R\}$. -/
theorem sum_totient_eq_one_add_card_posRatBoundedFinset {R : ℕ} (hR : 1 ≤ R) :
    ∑ n ∈ Finset.Icc 1 R, Nat.totient n = 1 + (posRatBoundedFinset R).card := by
  rw [show Finset.Icc 1 R = insert 1 (Finset.Icc 2 R) by ext n; simp; omega,
    Finset.sum_insert (by simp), Nat.totient_one]; congr 1
  have hpart : posRatBoundedFinset R =
      (Finset.Icc 2 R).biUnion fun n ↦
        (posRatBoundedFinset R).filter fun v ↦ v.l1Norm = n := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc, mem_posRatBoundedFinset]
    exact ⟨fun hv ↦ ⟨v.l1Norm, ⟨v.two_le_l1Norm, hv⟩, hv, rfl⟩, fun ⟨_, _, hv, _⟩ ↦ hv⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnR : n ≤ R := (Finset.mem_Icc.mp hn).2
    rw [Nat.totient_eq_card_coprime]
    refine (Finset.card_bij (fun v _ ↦ v.y) ?_ ?_ ?_).symm
    · intro v hv
      have hvn := PosRatPair.l1Norm_def v ▸ (Finset.mem_filter.mp hv).2
      have hvx := v.x_pos
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        hvn ▸ Nat.coprime_add_self_left.mpr v.coprime⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := PosRatPair.l1Norm_def v₁ ▸ (Finset.mem_filter.mp hv₁).2
      have h2 := PosRatPair.l1Norm_def v₂ ▸ (Finset.mem_filter.mp hv₂).2
      exact PosRatPair.ext (by omega) heq
    · intro y hy
      rcases Finset.mem_filter.mp hy with ⟨hy_lt, hcop⟩
      rw [Finset.mem_range] at hy_lt
      have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 ↦ by
        have hn2 := (Finset.mem_Icc.mp hn).1; rw [h0] at hcop; simp at hcop; omega
      have hcop_sub : Nat.Coprime (n - y) y := by
        rwa [show n = (n - y) + y by omega, Nat.coprime_add_self_left] at hcop
      let v : PosRatPair := ⟨n - y, y, by omega, hy_pos, hcop_sub⟩
      exact ⟨v, Finset.mem_filter.mpr ⟨mem_posRatBoundedFinset.mpr
        (by simp [v, PosRatPair.l1Norm_def]; omega), by simp [v, PosRatPair.l1Norm_def]; omega⟩,
        rfl⟩
  · intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun _ hv₁ hv₂ ↦ hne ((Finset.mem_filter.mp hv₁).2.symm.trans (Finset.mem_filter.mp hv₂).2)

/-- Möbius-inversion lattice-triangle identity ((1.6)): for every $R \ge 1$,
$\sum_{n=1}^R \Phi(n) = 1 + \sum_{n=1}^R \mu(n) \cdot \#\{(x, y) \in \mathbb{N}^+ \times
\mathbb{N}^+ \mid n (x + y) \le R\}$. -/
theorem sum_totient_eq_one_add_sum_moebius_mul_card {R : ℕ} (hR : 1 ≤ R) :
    (∑ n ∈ Finset.Icc 1 R, (Nat.totient n : ℤ)) =
      1 + ∑ n ∈ Finset.Icc 1 R, ArithmeticFunction.moebius n *
        (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p ↦ n * (p.1 + p.2) ≤ R)).card : ℤ) := by
  have hcard := congrArg (Nat.cast : ℕ → ℤ) (sum_totient_eq_one_add_card_posRatBoundedFinset hR)
  rw [Nat.cast_sum, Nat.cast_add, Nat.cast_one, card_posRatBoundedFinset_eq_card_filter] at hcard
  rw [hcard]; congr 1
  let T := (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter (fun p ↦ p.1 + p.2 ≤ R)
  have hcop_sum : (((Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
        (fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2)).card : ℤ) =
      ∑ p ∈ T, ∑ d ∈ Finset.Icc 1 R,
        if d ∣ p.1 ∧ d ∣ p.2 then ArithmeticFunction.moebius d else 0 := by
    rw [show (Finset.Icc 1 R ×ˢ Finset.Icc 1 R).filter
          (fun p ↦ p.1 + p.2 ≤ R ∧ Nat.Coprime p.1 p.2) =
        T.filter (fun p ↦ Nat.Coprime p.1 p.2) by ext p; simp [T, and_assoc],
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_mem := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    let g := Nat.gcd p.1 p.2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left p.2 hp_mem.1
    have hmu : ∑ d ∈ g.divisors, ArithmeticFunction.moebius d = if g = 1 then 1 else 0 := by
      have h := DFunLike.congr_fun ArithmeticFunction.moebius_mul_coe_zeta g
      rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun d k ↦ ArithmeticFunction.moebius d *
          (ArithmeticFunction.zeta : ArithmeticFunction ℤ) k)] at h
      have h1 : ∑ d ∈ g.divisors, ArithmeticFunction.moebius d *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (g / d) =
          ∑ d ∈ g.divisors, ArithmeticFunction.moebius d :=
        Finset.sum_congr rfl fun d hd ↦ by
          have hdiv : g / d ≠ 0 := Nat.div_ne_zero_iff.mpr ⟨(Nat.pos_of_mem_divisors hd).ne',
            Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd)⟩
          simp [ArithmeticFunction.zeta_apply_ne hdiv]
      rwa [h1, ArithmeticFunction.one_apply] at h
    have hdiv_eq : ∑ d ∈ Finset.Icc 1 R,
          (if d ∣ p.1 ∧ d ∣ p.2 then ArithmeticFunction.moebius d else 0) =
        ∑ d ∈ g.divisors, ArithmeticFunction.moebius d := by
      rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨fun ⟨_, hd1, hd2⟩ ↦ ⟨Nat.dvd_gcd hd1 hd2, hg_pos.ne'⟩, fun ⟨hdg, _⟩ ↦ ?_⟩
      have hd1 : d ∣ p.1 := hdg.trans (Nat.gcd_dvd_left _ _)
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd1 hp_mem.1, (Nat.le_of_dvd hp_mem.1 hd1).trans hp_mem.2⟩,
        hd1, hdg.trans (Nat.gcd_dvd_right _ _)⟩
    rw [hdiv_eq, hmu]
    by_cases hc : p.1.Coprime p.2
    · simp [hc, show g = 1 from Nat.coprime_iff_gcd_eq_one.mp hc]
    · simp [hc, show g ≠ 1 from mt Nat.coprime_iff_gcd_eq_one.mpr hc]
  rw [hcop_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 2
  refine Finset.card_bij (fun p _ ↦ (p.1 / d, p.2 / d)) ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hpT, hd_p1, hd_p2⟩
    rcases Finset.mem_filter.mp hpT with ⟨hp_prod, hp_sum⟩
    have hx1 : 1 ≤ p.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_prod).1).1
    have hy1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp_prod).2).1
    have hdx : d * (p.1 / d) = p.1 := Nat.mul_div_cancel' hd_p1
    have hdy : d * (p.2 / d) = p.2 := Nat.mul_div_cancel' hd_p2
    have hqx : 1 ≤ p.1 / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdx; omega
    have hqy : 1 ≤ p.2 / d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hdy; omega
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hqx, by nlinarith⟩, ⟨hqy, by nlinarith⟩⟩, by linarith⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨_, hd1_1, hd1_2⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨_, hd2_1, hd2_2⟩
    exact Prod.ext
      (by rw [← Nat.mul_div_cancel' hd1_1, ← Nat.mul_div_cancel' hd2_1, (Prod.mk.inj heq).1])
      (by rw [← Nat.mul_div_cancel' hd1_2, ← Nat.mul_div_cancel' hd2_2, (Prod.mk.inj heq).2])
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨⟨hqx1, _⟩, ⟨hqy1, _⟩⟩, hmul⟩
    refine ⟨(d * q.1, d * q.2), ?_,
      Prod.ext (Nat.mul_div_cancel_left q.1 hd1) (Nat.mul_div_cancel_left q.2 hd1)⟩
    simp only [Finset.mem_filter, T, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, by linarith⟩,
      dvd_mul_right d q.1, dvd_mul_right d q.2⟩

private lemma two_mul_riemannZeta_two_re : 2 * (riemannZeta 2).re = Real.pi ^ 2 / 3 := by
  have hre : (((Real.pi : ℂ) ^ 2 / 6)).re = Real.pi ^ 2 / 6 := by norm_cast
  linarith [congrArg Complex.re riemannZeta_two, hre]

/-- Unconditional Mertens totient asymptotic ((1.6) with $\{1 / 2\} = 1$):
$\sum_{n=1}^R \Phi(n) - \frac{R^2}{2 \zeta(2)} = O(R \log R)$ as $R \to \infty$. -/
theorem sum_totient_sub_div_two_mul_riemannZeta_two_isBigO :
    (fun R : ℕ ↦
      (∑ n ∈ Finset.Icc 1 R, (Nat.totient n : ℝ)) - (R : ℝ) ^ 2 / (2 * (riemannZeta 2).re))
      =O[Filter.atTop] (fun R : ℕ ↦ (R : ℝ) * Real.log R) := by
  refine Asymptotics.IsBigO.of_bound 6 ?_
  filter_upwards [Filter.eventually_ge_atTop 3] with R hR
  have hsub := Nat.abs_sum_totient_Ioc_sub_le (by omega : 1 ≤ R) (u := 0) (v := 1)
    le_rfl zero_le_one le_rfl
  simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, one_pow, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_one] at hsub
  have hmain : (R : ℝ) ^ 2 / (2 * (riemannZeta 2).re) = 3 / Real.pi ^ 2 * (R : ℝ) ^ 2 := by
    rw [two_mul_riemannZeta_two_re]; field_simp
  have hlog1 : (1 : ℝ) ≤ Real.log (R : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr <|
      (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)).trans
        (by exact_mod_cast hR)
  rw [hmain, Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg R) (zero_le_one.trans hlog1))]
  nlinarith [hsub, Nat.cast_nonneg (α := ℝ) R]

/-- Exact jump of the summatory totient remainder
$E(R) = \sum_{n=1}^R \Phi(n) - \frac{R^2}{2 \zeta(2)}$ at any prime $p$:
$E(p) - E(p - 1) = (1 - \frac{6}{\pi^2}) p - (1 - \frac{3}{\pi^2})$. -/
theorem totient_error_prime_sub {p : ℕ} (hp : p.Prime) :
    ((∑ n ∈ Finset.Icc 1 p, (Nat.totient n : ℝ)) - (p : ℝ) ^ 2 / (2 * (riemannZeta 2).re)) -
      ((∑ n ∈ Finset.Icc 1 (p - 1), (Nat.totient n : ℝ)) -
        ((p - 1 : ℕ) : ℝ) ^ 2 / (2 * (riemannZeta 2).re)) =
      (1 - 6 / Real.pi ^ 2) * (p : ℝ) - (1 - 3 / Real.pi ^ 2) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hsum : (∑ n ∈ Finset.Icc 1 p, (Nat.totient n : ℝ)) -
      (∑ n ∈ Finset.Icc 1 (p - 1), (Nat.totient n : ℝ)) = (p : ℝ) - 1 := by
    have heq : p - 1 + 1 = p := by omega
    conv_lhs => rw [← heq, Finset.sum_Icc_succ_top (by omega : 1 ≤ p - 1 + 1), heq]
    rw [add_sub_cancel_left, Nat.totient_prime hp, Nat.cast_sub hp.pos, Nat.cast_one]
  rw [two_mul_riemannZeta_two_re, Nat.cast_sub hp.pos, Nat.cast_one]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  calc ((∑ n ∈ Finset.Icc 1 p, (Nat.totient n : ℝ)) - (p : ℝ) ^ 2 / (Real.pi ^ 2 / 3)) -
        ((∑ n ∈ Finset.Icc 1 (p - 1), (Nat.totient n : ℝ)) -
          ((p : ℝ) - 1) ^ 2 / (Real.pi ^ 2 / 3))
      = ((p : ℝ) - 1) -
          ((p : ℝ) ^ 2 / (Real.pi ^ 2 / 3) - ((p : ℝ) - 1) ^ 2 / (Real.pi ^ 2 / 3)) := by
          linarith [hsum]
    _ = (1 - 6 / Real.pi ^ 2) * (p : ℝ) - (1 - 3 / Real.pi ^ 2) := by field_simp; ring

/-- **Erratum disproof (Equation (1.6), $o(R)$ failure)**: the summatory totient remainder
$\sum_{n=1}^R \Phi(n) - \frac{R^2}{2 \zeta(2)}$ is unconditionally not $o(R)$ as $R \to \infty$. -/
theorem not_totient_error_isLittleO_id :
    ¬ ((fun R : ℕ ↦
      (∑ n ∈ Finset.Icc 1 R, (Nat.totient n : ℝ)) - (R : ℝ) ^ 2 / (2 * (riemannZeta 2).re))
      =o[Filter.atTop] (fun R : ℕ ↦ (R : ℝ))) := by
  intro ho
  let E : ℕ → ℝ := fun R ↦
    (∑ n ∈ Finset.Icc 1 R, (Nat.totient n : ℝ)) - (R : ℝ) ^ 2 / (2 * (riemannZeta 2).re)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ho.bound (by positivity : (0 : ℝ) < 1 / 12))
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max N₀ 6 + 1)
  have hb1 : |E p| ≤ 1 / 12 * (p : ℝ) := by
    simpa [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) p)] using
      hN₀ p (by omega)
  have hb2 : |E (p - 1)| ≤ 1 / 12 * (p : ℝ) := by
    have h := hN₀ (p - 1) (by omega)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (Nat.cast_nonneg (α := ℝ) (p - 1))] at h
    linarith [show ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) by exact_mod_cast Nat.sub_le p 1]
  have hc6 : 6 / Real.pi ^ 2 < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.pi_gt_three]
  have hsub : E p - E (p - 1) = (1 - 6 / Real.pi ^ 2) * (p : ℝ) - (1 - 3 / Real.pi ^ 2) :=
    totient_error_prime_sub hp_prime
  have hpR : (6 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 6 ≤ p by omega)
  have hjump : 1 / 6 * (p : ℝ) < E p - E (p - 1) := by
    rw [hsub]; nlinarith [show (0 : ℝ) < 3 / Real.pi ^ 2 by positivity]
  linarith [(le_abs_self (E p - E (p - 1))).trans (abs_sub _ _)]

/-- **Erratum disproof (Equation (1.6), $O(R^{1/2} \log R)$ failure)**: the summatory totient
remainder $\sum_{n=1}^R \Phi(n) - \frac{R^2}{2 \zeta(2)}$ is unconditionally not
$O(R^{1/2} \log R)$ as $R \to \infty$ (so the $\{1 / 2\} = 1 / 2$ bound in (1.6) does
not hold even under `RiemannHypothesis`). -/
theorem not_totient_error_isBigO_sqrt_mul_log :
    ¬ ((fun R : ℕ ↦
      (∑ n ∈ Finset.Icc 1 R, (Nat.totient n : ℝ)) - (R : ℝ) ^ 2 / (2 * (riemannZeta 2).re))
      =O[Filter.atTop] (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ) * Real.log R)) := by
  intro hO; apply not_totient_error_isLittleO_id; refine hO.trans_isLittleO ?_
  have hlog : (fun R : ℕ ↦ Real.log (R : ℝ)) =o[Filter.atTop]
      (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 1 / 2)).comp_tendsto
      tendsto_natCast_atTop_atTop
  refine ((Asymptotics.isBigO_refl (fun R : ℕ ↦ (R : ℝ) ^ (1 / 2 : ℝ)) Filter.atTop).mul_isLittleO
    hlog).congr' Filter.EventuallyEq.rfl ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with R hR
  rw [← Real.rpow_add (Nat.cast_pos.mpr hR)]; norm_num

/-- Local prime-power geometric sum evaluation in (1.7) (`fib.tex:289-292`): for every
prime $p$ and $\mathrm{Re}(s) > 1$,
$1 + (1 - p^{-1}) \sum_{n=0}^\infty p^{(n + 1)(1 - s)} = \frac{1 - p^{-s}}{1 - p^{1 - s}}$. -/
theorem totient_local_eulerFactor_eq (p : Nat.Primes) {s : ℂ} (hs : 1 < s.re) :
    1 + (1 - ((p : ℂ))⁻¹) * (∑' n : ℕ, (p : ℂ) ^ (((n + 1 : ℕ) : ℂ) * (1 - s))) =
      (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) := by
  let q : ℂ := ((p : ℕ) : ℂ)
  let r : ℂ := q ^ (1 - s)
  have hq_ne : q ≠ 0 := Nat.cast_ne_zero.mpr p.2.ne_zero
  have hr_norm : ‖r‖ < 1 := by
    dsimp [r, q]; rw [← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.2.pos)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr p.2.one_lt) (by simp; linarith)
  have hr_ne : 1 - r ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, norm_one] at hr_norm; linarith
  have hpow : ∀ m : ℕ, q ^ ((m : ℂ) * (1 - s)) = r ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Complex.cpow_add _ _ hq_ne, ih, pow_succ]
  change 1 + (1 - q⁻¹) * (∑' n : ℕ, q ^ (((n + 1 : ℕ) : ℂ) * (1 - s))) = (1 - q ^ (-s)) / (1 - r)
  simp_rw [fun n ↦ (hpow (n + 1)).trans (pow_succ' r n)]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hr_norm]
  have hinv_mul : q⁻¹ * r = q ^ (-s) := by
    dsimp [r]
    rw [show q⁻¹ = q ^ (-1 : ℂ) by simp [Complex.cpow_neg_one], ← Complex.cpow_add _ _ hq_ne]
    congr 1; ring
  calc 1 + (1 - q⁻¹) * (r * (1 - r)⁻¹)
      = ((1 - r) + (r - q⁻¹ * r)) / (1 - r) := by rw [div_eq_mul_inv]; field_simp
    _ = (1 - q ^ (-s)) / (1 - r) := by rw [hinv_mul]; ring

/-- Dirichlet series and Euler product for Euler's totient function ((1.7)): for
$\mathrm{Re}(s) > 2$,
$\sum_{n \ge 1} \frac{\Phi(n)}{n^s} = \frac{\zeta(s - 1)}{\zeta(s)} =
\prod_{p \in \mathcal{P}} \frac{1 - p^{-s}}{1 - p^{1 - s}}$. -/
theorem LSeries_totient_eq_riemannZeta_div_and_eulerProduct {s : ℂ} (hs : 2 < s.re) :
    LSeries (fun n ↦ (Nat.totient n : ℂ)) s = riemannZeta (s - 1) / riemannZeta s ∧
      riemannZeta (s - 1) / riemannZeta s =
        ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s)) / (1 - (p : ℂ) ^ (1 - s)) := by
  have hfun : (fun n ↦ (Nat.totient n : ℂ)) = ↗ArithmeticFunction.totient := by ext n; simp
  exact ⟨hfun ▸ ArithmeticFunction.LSeries_totient hs,
    (ArithmeticFunction.LSeries_totient hs).symm.trans
      (ArithmeticFunction.LSeries_totient_eulerProduct_tprod hs).symm⟩

/-- Residue at the simple pole $s = 2$ (`fib.tex:297`):
$\lim_{s \to 2,\, s \ne 2} (s - 2) \frac{\zeta(s - 1)}{\zeta(s)} = \frac{1}{\zeta(2)}$. -/
theorem tendsto_sub_two_mul_riemannZeta_sub_one_div :
    Filter.Tendsto (fun s : ℂ ↦ (s - 2) * (riemannZeta (s - 1) / riemannZeta s))
      (nhdsWithin 2 {2}ᶜ) (nhds (riemannZeta 2)⁻¹) := by
  have hshift : Filter.Tendsto (fun s : ℂ ↦ s - 1) (nhdsWithin 2 {2}ᶜ) (nhdsWithin 1 {1}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Filter.Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (2 : ℂ)) (𝓝 ((2 : ℂ) - 1)) :=
        (continuous_id.sub continuous_const).continuousAt
      norm_num at hc; exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun h1 ↦ Set.mem_compl_singleton_iff.mp hs
        (by linear_combination Set.mem_singleton_iff.mp h1)
  have hnum : Filter.Tendsto (fun s : ℂ ↦ (s - 2) * riemannZeta (s - 1))
      (nhdsWithin 2 {2}ᶜ) (nhds 1) :=
    (riemannZeta_residue_one.comp hshift).congr fun s ↦ by dsimp; ring
  have hden : Filter.Tendsto (fun s : ℂ ↦ (riemannZeta s)⁻¹)
      (nhdsWithin 2 {2}ᶜ) (nhds (riemannZeta 2)⁻¹) :=
    (((differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).continuousAt.inv₀
      (riemannZeta_ne_zero_of_one_lt_re (by norm_num))).tendsto).mono_left nhdsWithin_le_nhds
  exact (one_mul (riemannZeta 2)⁻¹ ▸ hnum.mul hden).congr fun s ↦ by
    simp only [div_eq_mul_inv]; ring

/-- At $s = 1$, $\zeta(s - 1) / \zeta(s)$ has a removable singularity with limit $0$:
$\lim_{s \to 1,\, s \ne 1} \frac{\zeta(s - 1)}{\zeta(s)} = 0$. -/
theorem tendsto_riemannZeta_sub_one_div_nhds_one :
    Filter.Tendsto (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s)
      (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
  have hsub : Filter.Tendsto (fun s : ℂ ↦ s - 1) (𝓝 (1 : ℂ)) (𝓝 (0 : ℂ)) := by
    have hc : Filter.Tendsto (fun s : ℂ ↦ s - (1 : ℂ)) (𝓝 (1 : ℂ)) (𝓝 ((1 : ℂ) - 1)) :=
      (continuous_id.sub continuous_const).continuousAt
    rwa [sub_self] at hc
  have hnum := ((differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt.tendsto.comp
    hsub).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
  have hinv : Filter.Tendsto (fun s : ℂ ↦ (riemannZeta s)⁻¹) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
    have h1 : Filter.Tendsto (fun s : ℂ ↦ (s - 1) * (riemannZeta₁ s)⁻¹) (𝓝 (1 : ℂ)) (nhds 0) := by
      simpa using hsub.mul ((differentiable_riemannZeta₁.continuous.continuousAt (x := 1)).inv₀
        (by rw [riemannZeta₁_one]; exact one_ne_zero))
    exact (h1.mono_left nhdsWithin_le_nhds).congr'
      (inv_riemannZeta_eq_sub_mul.mono fun _ hs ↦ hs.symm)
  simpa [div_eq_mul_inv] using hnum.mul hinv

/-- Unconditional complex differentiability of $s \mapsto \zeta(s - 1) / \zeta(s)$ on
$\{\mathrm{Re}(s) > 1, s \ne 2\}$. -/
theorem differentiableOn_riemannZeta_sub_one_div_of_one_lt_re :
    DifferentiableOn ℂ (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s)
      {s : ℂ | 1 < s.re ∧ s ≠ 2} := fun s hs ↦ by
  have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z - 1)) s :=
    (differentiableAt_riemannZeta (s := s - 1) fun h ↦ hs.2 (by linear_combination h)).comp s
      (differentiableAt_id.sub_const (1 : ℂ))
  exact (hnum.div (differentiableAt_riemannZeta fun h ↦ by simp [h] at hs)
    (riemannZeta_ne_zero_of_one_lt_re hs.1)).differentiableWithinAt

/-- Unconditional analyticity of $s \mapsto \zeta(s - 1) / \zeta(s)$ on
$\{\mathrm{Re}(s) > 1, s \ne 2\}$ (`fib.tex:297-298`, $\{1 / 2\} = 1$). -/
theorem analyticOnNhd_riemannZeta_sub_one_div_of_one_lt_re :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s)
      {s : ℂ | 1 < s.re ∧ s ≠ 2} :=
  differentiableOn_riemannZeta_sub_one_div_of_one_lt_re.analyticOnNhd
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton)

private lemma isPreconnected_re_gt_ne_one_ne_two (σ : ℝ) :
    IsPreconnected {s : ℂ | σ < s.re ∧ s ≠ 1 ∧ s ≠ 2} := by
  rw [show {s : ℂ | σ < s.re ∧ s ≠ 1 ∧ s ≠ 2} =
    {s : ℂ | σ < s.re ∧ s ∉ ({(1 : ℂ), (2 : ℂ)} : Set ℂ)} by ext s; simp [not_or]]
  exact isPreconnected_re_gt_sdiff_real σ 2
    (fun w hw ↦ by rcases hw with rfl | rfl <;> simp)
    (fun w hw ↦ by rcases hw with rfl | rfl <;> norm_num)

private lemma riemannZeta_sub_one_ne_zero_of_strip {s : ℂ} (hs₀ : 1 / 2 < s.re) (hs₁ : s.re < 1) :
    riemannZeta (s - 1) ≠ 0 := fun hζ ↦ by
  obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (by simp; linarith)).mp hζ
  have hre := congrArg Complex.re hn
  simp only [Complex.sub_re, Complex.one_re, Complex.neg_re, Complex.mul_re, Complex.re_ofNat,
    Complex.add_re, Complex.natCast_re, Complex.add_im, Complex.natCast_im,
    Complex.one_im, add_zero, mul_zero, sub_zero] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma update_riemannZeta_sub_one_div_eq_mul_sub_div_riemannZeta₁ (s : ℂ) :
    Function.update (fun z : ℂ ↦ riemannZeta (z - 1) / riemannZeta z) 1 0 s =
      riemannZeta (s - 1) * (s - 1) / riemannZeta₁ s := by
  rcases eq_or_ne s 1 with rfl | hs
  · rw [Function.update_self, sub_self, mul_zero, zero_div]
  · rw [Function.update_of_ne hs, div_eq_mul_inv, inv_riemannZeta_eq_sub_mul_of_ne_one hs,
      ← mul_assoc, ← div_eq_mul_inv]

private lemma analyticOnNhd_update_of_riemannHypothesis (hRH : RiemannHypothesis) :
    AnalyticOnNhd ℂ (Function.update (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s) 1 0)
      {s : ℂ | 1 / 2 < s.re ∧ s ≠ 2} := by
  rw [funext update_riemannZeta_sub_one_div_eq_mul_sub_div_riemannZeta₁]
  refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_)
    ((isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton)
  have hsub_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z - 1) s :=
    differentiableAt_id.sub_const (1 : ℂ)
  have hnum := ((differentiableAt_riemannZeta fun h ↦ hs.2 (by linear_combination h)).comp s
    hsub_diff).mul hsub_diff
  have hden_ne : riemannZeta₁ s ≠ 0 := by
    rcases eq_or_ne s 1 with rfl | hs1
    · rw [riemannZeta₁_one]; exact one_ne_zero
    · exact fun h1 ↦ riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH s hs.1 hs1
        (by rw [riemannZeta_eq_inv_sub_mul hs1, h1, mul_zero])
  exact (hnum.div (differentiable_riemannZeta₁ s) hden_ne).differentiableWithinAt

private lemma riemannHypothesis_of_analyticOnNhd_ne_one_ne_two {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1 ∧ s ≠ 2})
    (hEq : ∀ z : ℂ, 2 < z.re → F z = riemannZeta (z - 1) / riemannZeta z) :
    RiemannHypothesis := by
  let W : Set ℂ := {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1 ∧ s ≠ 2}
  have hW_open : IsOpen W :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_compl_singleton.inter isOpen_compl_singleton)
  have hdiff : AnalyticOnNhd ℂ (fun s ↦ riemannZeta s * F s - riemannZeta (s - 1)) W :=
    (((differentiableOn_riemannZeta.mono (fun _ hs ↦ hs.2.1 : W ⊆ {1}ᶜ)).analyticOnNhd hW_open).mul
      hF).sub (DifferentiableOn.analyticOnNhd (fun s hs ↦
        ((differentiableAt_riemannZeta (s := s - 1) fun h ↦ hs.2.2 (by linear_combination h)).comp s
          (differentiableAt_id.sub_const (1 : ℂ))).differentiableWithinAt) hW_open)
  have hev : (fun s ↦ riemannZeta s * F s - riemannZeta (s - 1)) =ᶠ[𝓝 (3 : ℂ)] 0 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (3 : ℂ) ∈ {z : ℂ | 2 < z.re})] with z hz
    rw [Pi.zero_apply, hEq z hz,
      mul_div_cancel₀ _ (riemannZeta_ne_zero_of_one_lt_re (by linarith [Set.mem_ofPred_eq.mp hz])),
      sub_self]
  have hzero := hdiff.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_re_gt_ne_one_ne_two (1 / 2)) ⟨by norm_num, by norm_num, by norm_num⟩ hev
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro s hs hs1 hζ
  by_cases hs_lt1 : s.re < 1
  · have h0 := hzero ⟨hs, hs1, fun h ↦ by simp [h] at hs_lt1⟩
    simp only [Pi.zero_apply, hζ, zero_mul, zero_sub, neg_eq_zero] at h0
    exact riemannZeta_sub_one_ne_zero_of_strip hs hs_lt1 h0
  · exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hs_lt1) hζ

/-- Analyticity of the totient Dirichlet series continuation on
$\{\mathrm{Re}(s) > 1 / 2, s \ne 2\}$ is equivalent to `RiemannHypothesis` (`fib.tex:297-298`). -/
theorem exists_analyticOnNhd_eq_LSeries_totient_half_lt_re_iff :
    (∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F {s : ℂ | 1 / 2 < s.re ∧ s ≠ 2} ∧
      ∀ s : ℂ, 2 < s.re → F s = LSeries (fun n ↦ (Nat.totient n : ℂ)) s) ↔
      RiemannHypothesis :=
  ⟨fun ⟨_, hF_an, hF_eq⟩ ↦ riemannHypothesis_of_analyticOnNhd_ne_one_ne_two
      (hF_an.mono fun _ (hs : _ ∧ _ ∧ _) ↦ ⟨hs.1, hs.2.2⟩)
      fun z hz ↦ (hF_eq z hz).trans (LSeries_totient_eq_riemannZeta_div_and_eulerProduct hz).1,
    fun hRH ↦ ⟨_, analyticOnNhd_update_of_riemannHypothesis hRH, fun s hs ↦ by
      rw [Function.update_of_ne (fun h ↦ by simp [h] at hs),
        (LSeries_totient_eq_riemannZeta_div_and_eulerProduct hs).1]⟩⟩

/-- Removing the removable singularity at $s = 1$ by its limit $0$,
`Function.update (fun s ↦ riemannZeta (s - 1) / riemannZeta s) 1 0` is analytic on
$\{\mathrm{Re}(s) > 1 / 2, s \ne 2\}$ if and only if `RiemannHypothesis` holds. -/
theorem analyticOnNhd_update_riemannZeta_sub_one_div_half_lt_re_iff :
    AnalyticOnNhd ℂ (Function.update (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s) 1 0)
      {s : ℂ | 1 / 2 < s.re ∧ s ≠ 2} ↔ RiemannHypothesis :=
  ⟨fun han ↦ riemannHypothesis_of_analyticOnNhd_ne_one_ne_two
      (han.mono fun _ (hs : _ ∧ _ ∧ _) ↦ ⟨hs.1, hs.2.2⟩)
      fun _ hz ↦ Function.update_of_ne (fun h ↦ by simp [h] at hz) _ _,
    analyticOnNhd_update_of_riemannHypothesis⟩

/-- Away from $s = 1$ and $s = 2$, $s \mapsto \zeta(s - 1) / \zeta(s)$ is analytic on
$\{\mathrm{Re}(s) > 1 / 2, s \ne 1, s \ne 2\}$ if and only if `RiemannHypothesis` holds. -/
theorem analyticOnNhd_riemannZeta_sub_one_div_half_lt_re_ne_one_iff :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ riemannZeta (s - 1) / riemannZeta s)
      {s : ℂ | 1 / 2 < s.re ∧ s ≠ 1 ∧ s ≠ 2} ↔ RiemannHypothesis :=
  ⟨fun han ↦ riemannHypothesis_of_analyticOnNhd_ne_one_ne_two han fun _ _ ↦ rfl,
    fun hRH ↦ DifferentiableOn.analyticOnNhd (fun s hs ↦ by
      have hnum : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z - 1)) s :=
        (differentiableAt_riemannZeta (s := s - 1) fun h ↦ hs.2.2 (by linear_combination h)).comp s
          (differentiableAt_id.sub_const (1 : ℂ))
      exact (hnum.div (differentiableAt_riemannZeta hs.2.1)
        (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH s hs.1 hs.2.1)).differentiableWithinAt)
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_compl_singleton.inter isOpen_compl_singleton))⟩

end Papers.arxiv_2105_14537
