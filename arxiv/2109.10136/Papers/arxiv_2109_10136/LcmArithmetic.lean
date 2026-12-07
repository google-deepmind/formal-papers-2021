module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stéphane Fischler, "Linear independence of
   odd zeta values using Siegel's lemma", arXiv:2109.10136 (v3), https://arxiv.org/abs/2109.10136,
   DOI: https://doi.org/10.1112/jlms.70535. Original paper copyright (c) 2026 Stéphane Fischler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

import Mathlib.Algebra.GCDMonoid.FinsetLemmas
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Distinct-Integer Window Product LCM and Binomial LCM Identities

This module develops the arithmetic LCM estimates used in the linear independence proof for odd
zeta values (all declarations are proved under standard Lean axioms):

1. **Distinct-integer window product LCM (`Papers.arxiv_2109_10136.deltaArith`)**:
   the least common multiple `Δ_{a,N}` of products `∏ x ∈ s, |x|` over finite sets
   `s ⊆ [-N, N] \ {0}` of cardinality at most `a` and diameter at most `N`. We establish its exact
   prime-power formula `Papers.arxiv_2109_10136.deltaArithFormula`, its exact relation to
   Chebyshev's `ψ` function, the Prime Number Theorem asymptotic `(1 / N) log Δ_{a,N} → H_a`, and
   the asymptotic upper bound `Nat.lcmUpto N ^ 2 * deltaArith a N ≤ (exp 3 * (a + 1)) ^ N`.
2. **Binomial LCM identity**: Farhi's identity
   `(N + 1) * lcm_{0 ≤ i ≤ N} choose N i = Nat.lcmUpto (N + 1)` and its divisibility corollary
   `(k - 1) * (k - 2).choose T ∣ Nat.lcmUpto k` for `2 ≤ k` and `T ≤ k - 2`.

## Main declarations

- `Papers.arxiv_2109_10136.windowProdSet`, `Papers.arxiv_2109_10136.deltaArith`,
  `Papers.arxiv_2109_10136.deltaArithFormula`: definitions of the window product set, its LCM
  `Δ_{a,N}`, and its prime-power formula.
- `Papers.arxiv_2109_10136.windowProdSet_def`,
  `Papers.arxiv_2109_10136.mem_windowProdSet_iff`,
  `Papers.arxiv_2109_10136.deltaArith_def`,
  `Papers.arxiv_2109_10136.deltaArithFormula_def`: definitional and membership API lemmas.
- `Papers.arxiv_2109_10136.deltaArith_pos`, `Papers.arxiv_2109_10136.prod_dvd_deltaArith`,
  `Papers.arxiv_2109_10136.deltaArith_eq_formula`,
  `Papers.arxiv_2109_10136.deltaArith_dvd_of_le`: positivity, divisibility, exact prime-power
  factorization formula, and monotonicity in `N`.
- `Papers.arxiv_2109_10136.tendsto_chebyshev_psi_div_self`,
  `Papers.arxiv_2109_10136.tendsto_log_lcmUpto_div`: Prime Number Theorem asymptotics for
  `Chebyshev.psi` and `Nat.lcmUpto` deduced from `TauCeti.primeIdealTheorem ℚ`.
- `Papers.arxiv_2109_10136.log_deltaArith_eq_sum_psi`,
  `Papers.arxiv_2109_10136.tendsto_log_deltaArith_div`,
  `Papers.arxiv_2109_10136.sum_Icc_inv_le_eulerMascheroni_add_log`,
  `Papers.arxiv_2109_10136.eventually_lcmUpto_sq_mul_deltaArith_le`: logarithmic formula,
  asymptotic limit, harmonic upper bound, and exponential upper bound.
- `Papers.arxiv_2109_10136.mul_lcm_choose_eq_lcmUpto`,
  `Papers.arxiv_2109_10136.lcm_choose_eq_lcmUpto_div`,
  `Papers.arxiv_2109_10136.mul_choose_dvd_lcmUpto`: binomial LCM identity and divisibility
  corollary.

## Source correspondence

- `siegel_arxiv_v3.tex` (`arXiv:2109.10136v3`):
  - Lemma 2 (Section 3.3, lines 720–726): `Papers.arxiv_2109_10136.windowProdSet`,
    `Papers.arxiv_2109_10136.deltaArith`, `Papers.arxiv_2109_10136.deltaArithFormula`,
    `Papers.arxiv_2109_10136.deltaArith_eq_formula`,
    `Papers.arxiv_2109_10136.log_deltaArith_eq_sum_psi`,
    `Papers.arxiv_2109_10136.tendsto_log_deltaArith_div`,
    `Papers.arxiv_2109_10136.sum_Icc_inv_le_eulerMascheroni_add_log`,
    `Papers.arxiv_2109_10136.eventually_lcmUpto_sq_mul_deltaArith_le`.
  - Lemma 3 (Section 3.4, lines 785–786): `Papers.arxiv_2109_10136.mul_lcm_choose_eq_lcmUpto`,
    `Papers.arxiv_2109_10136.lcm_choose_eq_lcmUpto_div`,
    `Papers.arxiv_2109_10136.mul_choose_dvd_lcmUpto`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2109_10136

/-! ### Distinct-integer window product LCM `Δ_{a,N}` -/

section WindowProductLCM

/-- The finite set of absolute products `∏ x ∈ s, |x|` taken over nonempty or empty finite sets
`s` of nonzero integers in `[-N, N]` having cardinality at most `a` and pairwise differences
`x - y ≤ N`. -/
def windowProdSet (a N : ℕ) : Finset ℕ :=
  ((((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0).powerset).filter
    (fun s : Finset ℤ ↦ s.card ≤ a ∧ ∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ))).image
    (fun s : Finset ℤ ↦ ∏ x ∈ s, x.natAbs)

/-- Definitional equation for `Papers.arxiv_2109_10136.windowProdSet`. -/
theorem windowProdSet_def (a N : ℕ) :
    windowProdSet a N =
      ((((Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0).powerset).filter
        (fun s : Finset ℤ ↦ s.card ≤ a ∧ ∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ))).image
        (fun s : Finset ℤ ↦ ∏ x ∈ s, x.natAbs) := by
  rfl

/-- The least common multiple `Δ_{a,N}` of all products in
`Papers.arxiv_2109_10136.windowProdSet a N`. -/
def deltaArith (a N : ℕ) : ℕ :=
  (windowProdSet a N).lcm id

/-- Definitional equation for `Papers.arxiv_2109_10136.deltaArith`. -/
theorem deltaArith_def (a N : ℕ) :
    deltaArith a N = (windowProdSet a N).lcm id := by
  rfl

/-- The explicit prime-power product formula for `Δ_{a,N}`:
`∏_{p ≤ N} p ^ (∑_{1 ≤ e ≤ log_p N} min a ⌊N / p^e⌋)`. -/
def deltaArithFormula (a N : ℕ) : ℕ :=
  ∏ p ∈ Nat.primesLE N, p ^ (∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e))

/-- Definitional equation for `Papers.arxiv_2109_10136.deltaArithFormula`. -/
theorem deltaArithFormula_def (a N : ℕ) :
    deltaArithFormula a N =
      ∏ p ∈ Nat.primesLE N, p ^ (∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e)) := by
  rfl

/-- Characterization of membership in `Papers.arxiv_2109_10136.windowProdSet a N`. -/
@[simp]
theorem mem_windowProdSet_iff {a N m : ℕ} :
    m ∈ windowProdSet a N ↔
      ∃ s : Finset ℤ, s.card ≤ a ∧ (∀ x ∈ s, x ≠ 0 ∧ |x| ≤ (N : ℤ)) ∧
        (∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ)) ∧ ∏ x ∈ s, x.natAbs = m := by
  rw [windowProdSet_def, Finset.mem_image]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset] at hs
    refine ⟨s, hs.2.1, fun x hx ↦ ?_, hs.2.2, rfl⟩
    have hx' := hs.1 hx
    rw [Finset.mem_erase, Finset.mem_Icc] at hx'
    exact ⟨hx'.1, abs_le.mpr hx'.2⟩
  · rintro ⟨s, hcard, hmem, hdiam, rfl⟩
    refine ⟨s, ?_, rfl⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun x hx ↦ ?_, hcard, hdiam⟩
    rw [Finset.mem_erase, Finset.mem_Icc]
    exact ⟨(hmem x hx).1, abs_le.mp (hmem x hx).2⟩

private lemma ne_zero_of_mem_windowProdSet {a N m : ℕ} (hm : m ∈ windowProdSet a N) : m ≠ 0 := by
  obtain ⟨s, _, hmem, _, rfl⟩ := mem_windowProdSet_iff.mp hm
  exact Finset.prod_ne_zero_iff.mpr fun x hx ↦ Int.natAbs_ne_zero.mpr (hmem x hx).1

private lemma deltaArith_ne_zero (a N : ℕ) : deltaArith a N ≠ 0 := by
  rw [deltaArith_def, ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨m, hm, hm0⟩
  exact ne_zero_of_mem_windowProdSet hm hm0

/-- For all natural numbers `a` and `N`, `deltaArith a N` is strictly positive. -/
theorem deltaArith_pos (a N : ℕ) : 0 < deltaArith a N :=
  Nat.pos_of_ne_zero (deltaArith_ne_zero a N)

/-- Every product of absolute values of a valid integer window `s` divides `deltaArith a N`. -/
theorem prod_dvd_deltaArith {a N : ℕ} {s : Finset ℤ} (hcard : s.card ≤ a)
    (hmem : ∀ x ∈ s, x ≠ 0 ∧ |x| ≤ (N : ℤ)) (hdiam : ∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ)) :
    (∏ x ∈ s, x.natAbs) ∣ deltaArith a N := by
  rw [deltaArith_def]
  exact Finset.dvd_lcm (mem_windowProdSet_iff.mpr ⟨s, hcard, hmem, hdiam, rfl⟩)

/-- Monotonicity of `deltaArith` in the window bound `N`: if `N₁ ≤ N₂`, then
`deltaArith a N₁ ∣ deltaArith a N₂`. -/
theorem deltaArith_dvd_of_le {a N₁ N₂ : ℕ} (h : N₁ ≤ N₂) :
    deltaArith a N₁ ∣ deltaArith a N₂ := by
  rw [deltaArith_def]
  refine Finset.lcm_dvd fun m hm ↦ ?_
  obtain ⟨s, hcard, hmem, hdiam, rfl⟩ := mem_windowProdSet_iff.mp hm
  refine prod_dvd_deltaArith hcard (fun x hx ↦ ?_) (fun x hx y hy ↦ ?_)
  · exact ⟨(hmem x hx).1, (hmem x hx).2.trans (Int.ofNat_le.mpr h)⟩
  · exact (hdiam x hx y hy).trans (Int.ofNat_le.mpr h)

/-- For `N = 0`, `deltaArith a 0 = 1`. -/
@[simp]
theorem deltaArith_zero_right (a : ℕ) : deltaArith a 0 = 1 := by
  have hsub : windowProdSet a 0 ⊆ {1} := by
    intro m hm
    obtain ⟨s, _, hmem, _, rfl⟩ := mem_windowProdSet_iff.mp hm
    have hs0 : s = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h0 : |x| ≤ 0 := by simpa using (hmem x hx).2
      exact (hmem x hx).1 (abs_nonpos_iff.mp h0)
    simp [hs0]
  rw [deltaArith_def]
  exact Nat.dvd_one.mp (Finset.lcm_dvd fun m hm ↦ by simp [Finset.mem_singleton.mp (hsub hm)])

/-- For `a = 0`, `deltaArith 0 N = 1`. -/
@[simp]
theorem deltaArith_zero_left (N : ℕ) : deltaArith 0 N = 1 := by
  have hsub : windowProdSet 0 N ⊆ {1} := by
    intro m hm
    obtain ⟨s, hcard, _, _, rfl⟩ := mem_windowProdSet_iff.mp hm
    have hs0 : s = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    simp [hs0]
  rw [deltaArith_def]
  exact Nat.dvd_one.mp (Finset.lcm_dvd fun m hm ↦ by simp [Finset.mem_singleton.mp (hsub hm)])

/-- For `N = 0`, `deltaArithFormula a 0 = 1`. -/
@[simp]
theorem deltaArithFormula_zero_right (a : ℕ) : deltaArithFormula a 0 = 1 := by
  simp [deltaArithFormula_def]

/-- For `a = 0`, `deltaArithFormula 0 N = 1`. -/
@[simp]
theorem deltaArithFormula_zero_left (N : ℕ) : deltaArithFormula 0 N = 1 := by
  simp [deltaArithFormula_def]

private lemma deltaArithFormula_ne_zero (a N : ℕ) : deltaArithFormula a N ≠ 0 := by
  rw [deltaArithFormula_def, Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero

private lemma factorization_deltaArithFormula {a N p : ℕ} (hp : p.Prime) :
    (deltaArithFormula a N).factorization p =
      ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) := by
  rw [deltaArithFormula_def,
    Nat.factorization_prod_apply
      (fun q hq ↦ pow_ne_zero _ (Nat.prime_of_mem_primesLE hq).ne_zero)]
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hterm : ∀ q ∈ Nat.primesLE N,
      (∑ e ∈ Finset.Icc 1 (Nat.log q N), min a (N / q ^ e)) * q.factorization p =
        if q = p then ∑ e ∈ Finset.Icc 1 (Nat.log q N), min a (N / q ^ e) else 0 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primesLE hq
    rw [hqp.factorization]
    simp only [Finsupp.single_apply]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hpN
  · rfl
  · rw [Nat.mem_primesLE, not_and] at hpN
    have hlt : N < p := lt_of_not_ge (fun hle ↦ hpN hle hp)
    rw [Nat.log_of_lt hlt, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private lemma card_filter_dvd_Icc_le {a N p e : ℕ} (hp : p.Prime) {s : Finset ℤ}
    (hcard : s.card ≤ a) (hmem : ∀ x ∈ s, x ≠ 0 ∧ |x| ≤ (N : ℤ))
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ)) :
    (s.filter (fun x ↦ p ^ e ∣ x.natAbs)).card ≤ min a (N / p ^ e) := by
  refine le_min ((Finset.card_filter_le _ _).trans hcard) ?_
  set S : Finset ℤ := s.filter (fun x ↦ p ^ e ∣ x.natAbs)
  set q : ℤ := ((p ^ e : ℕ) : ℤ)
  have hq_pos : 0 < q := Int.natCast_pos.mpr (pow_pos hp.pos e)
  have hq_dvd : ∀ x ∈ S, q ∣ x := by
    intro x hx
    rw [Finset.mem_filter] at hx
    exact Int.natCast_dvd.mpr hx.2
  set T : Finset ℤ := S.image (fun x ↦ x / q)
  have hST : S.card = T.card := by
    symm
    refine Finset.card_image_of_injOn fun x hx y hy hxy ↦ ?_
    calc x = (x / q) * q := (Int.ediv_mul_cancel (hq_dvd x hx)).symm
      _ = (y / q) * q := by rw [hxy]
      _ = y := Int.ediv_mul_cancel (hq_dvd y hy)
  rw [hST]
  set M : ℤ := ((N / p ^ e : ℕ) : ℤ)
  have hM_nonneg : 0 ≤ M := Int.natCast_nonneg _
  have hN_lt : (N : ℤ) < (M + 1) * q := by
    have hnat : N < (N / p ^ e + 1) * p ^ e := by
      have hdm := Nat.div_add_mod N (p ^ e)
      have hmod := Nat.mod_lt N (pow_pos hp.pos e)
      nlinarith
    dsimp only [M, q]
    exact_mod_cast hnat
  have hT_ne_zero : ∀ u ∈ T, u ≠ 0 := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    intro h0
    have hx0 : x = 0 := by
      calc x = (x / q) * q := (Int.ediv_mul_cancel (hq_dvd x hx)).symm
        _ = 0 * q := by rw [h0]
        _ = 0 := zero_mul q
    exact (hmem x (Finset.mem_filter.mp hx).1).1 hx0
  have hT_bounds : ∀ u ∈ T, -M ≤ u ∧ u ≤ M := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨x, hx, rfl⟩ := hu
    have hxs : x ∈ s := (Finset.mem_filter.mp hx).1
    have hxabs := abs_le.mp (hmem x hxs).2
    have hux : (x / q) * q = x := Int.ediv_mul_cancel (hq_dvd x hx)
    constructor
    · by_contra hlt
      push Not at hlt
      have hle : x / q ≤ -(M + 1) := by omega
      have hmul : (x / q) * q ≤ -(M + 1) * q := Int.mul_le_mul_of_nonneg_right hle hq_pos.le
      rw [hux] at hmul
      linarith
    · by_contra hlt
      push Not at hlt
      have hle : M + 1 ≤ x / q := by omega
      have hmul : (M + 1) * q ≤ (x / q) * q := Int.mul_le_mul_of_nonneg_right hle hq_pos.le
      rw [hux] at hmul
      linarith
  have hT_diam : ∀ u ∈ T, ∀ v ∈ T, u - v ≤ M := by
    intro u hu v hv
    rw [Finset.mem_image] at hu hv
    obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    have hxy := hdiam x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
    have hsub : (x / q - y / q) * q = x - y := by
      rw [sub_mul, Int.ediv_mul_cancel (hq_dvd x hx), Int.ediv_mul_cancel (hq_dvd y hy)]
    by_contra hlt
    push Not at hlt
    have hle : M + 1 ≤ x / q - y / q := by omega
    have hmul : (M + 1) * q ≤ (x / q - y / q) * q := Int.mul_le_mul_of_nonneg_right hle hq_pos.le
    rw [hsub] at hmul
    linarith
  rcases T.eq_empty_or_nonempty with hT | hTne
  · rw [hT]
    simp
  set mn : ℤ := T.min' hTne
  set mx : ℤ := T.max' hTne
  have hmn_mem : mn ∈ T := T.min'_mem hTne
  have hmx_mem : mx ∈ T := T.max'_mem hTne
  have hmn_le : ∀ u ∈ T, mn ≤ u := fun u hu ↦ T.min'_le u hu
  have hle_mx : ∀ u ∈ T, u ≤ mx := fun u hu ↦ T.le_max' u hu
  by_cases hpos : 0 < mn
  · have hsub : T ⊆ Finset.Icc 1 M := fun u hu ↦
      Finset.mem_Icc.mpr ⟨by have := hmn_le u hu; omega, (hT_bounds u hu).2⟩
    calc T.card ≤ (Finset.Icc 1 M).card := Finset.card_le_card hsub
      _ = M.toNat := by rw [Int.card_Icc]; omega
      _ = N / p ^ e := Int.toNat_natCast _
  · by_cases hneg : mx < 0
    · have hsub : T ⊆ Finset.Icc (-M) (-1) := fun u hu ↦
        Finset.mem_Icc.mpr ⟨(hT_bounds u hu).1, by have := hle_mx u hu; omega⟩
      calc T.card ≤ (Finset.Icc (-M) (-1)).card := Finset.card_le_card hsub
        _ = M.toNat := by rw [Int.card_Icc]; omega
        _ = N / p ^ e := Int.toNat_natCast _
    · have hmn_le0 : mn ≤ 0 := by omega
      have h0_le_mx : 0 ≤ mx := by omega
      have hsub : T ⊆ (Finset.Icc mn mx).erase 0 := by
        intro u hu
        exact Finset.mem_erase.mpr
          ⟨hT_ne_zero u hu, Finset.mem_Icc.mpr ⟨hmn_le u hu, hle_mx u hu⟩⟩
      have h0_mem : (0 : ℤ) ∈ Finset.Icc mn mx := Finset.mem_Icc.mpr ⟨hmn_le0, h0_le_mx⟩
      have hcard_erase : ((Finset.Icc mn mx).erase 0).card = (Finset.Icc mn mx).card - 1 :=
        Finset.card_erase_of_mem h0_mem
      have hdiam_mnmx : mx - mn ≤ M := hT_diam mx hmx_mem mn hmn_mem
      calc T.card ≤ ((Finset.Icc mn mx).erase 0).card := Finset.card_le_card hsub
        _ = (Finset.Icc mn mx).card - 1 := hcard_erase
        _ = (mx + 1 - mn).toNat - 1 := by rw [Int.card_Icc]
        _ ≤ M.toNat := by omega
        _ = N / p ^ e := Int.toNat_natCast _

private lemma sum_Icc_sub_succ_add {f : ℕ → ℕ} (hf : ∀ e, f (e + 1) ≤ f e) :
    ∀ L : ℕ, 1 ≤ L → ∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) + f (L + 1) = f 1
  | 0, h => by omega
  | L + 1, _ => by
    rcases eq_or_ne L 0 with rfl | hL
    · simp only [zero_add, Finset.Icc_self, Finset.sum_singleton]
      exact Nat.sub_add_cancel (hf 1)
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1)]
      have ih := sum_Icc_sub_succ_add hf L (by omega)
      have hstep := hf (L + 1)
      omega

private lemma sum_Icc_sub_succ_mul_add {f : ℕ → ℕ} (hf : ∀ e, f (e + 1) ≤ f e) :
    ∀ L : ℕ, ∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) * e + L * f (L + 1) =
      ∑ e ∈ Finset.Icc 1 L, f e
  | 0 => by simp
  | L + 1 => by
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have ih := sum_Icc_sub_succ_mul_add hf L
    have hsub : (f (L + 1) - f (L + 2)) * (L + 1) + (L + 1) * f (L + 2) =
        (L + 1) * f (L + 1) := by
      rw [mul_comm _ (L + 1), ← Nat.mul_add, Nat.sub_add_cancel (hf (L + 1))]
    calc ∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) * e +
            (f (L + 1) - f (L + 2)) * (L + 1) + (L + 1) * f (L + 2)
        = ∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) * e +
            ((f (L + 1) - f (L + 2)) * (L + 1) + (L + 1) * f (L + 2)) := by ring
      _ = ∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) * e + (L + 1) * f (L + 1) := by rw [hsub]
      _ = (∑ e ∈ Finset.Icc 1 L, (f e - f (e + 1)) * e + L * f (L + 1)) + f (L + 1) := by
            rw [Nat.add_one_mul]; ring
      _ = ∑ e ∈ Finset.Icc 1 L, f e + f (L + 1) := by rw [ih]

private lemma card_Icc_filter_factorization_eq {N p : ℕ} (hp : p.Prime) (e : ℕ) :
    ((Finset.Icc 1 N).filter (fun k ↦ k.factorization p = e)).card =
      N / p ^ e - N / p ^ (e + 1) := by
  set M : ℕ → Finset ℕ := fun r ↦ (Finset.Icc 1 N).filter (fun k ↦ p ^ r ∣ k)
  have hcard_M : ∀ r : ℕ, (M r).card = N / p ^ r := by
    intro r
    have hbij : (M r).card = (Finset.Icc 1 (N / p ^ r)).card := by
      symm
      refine Finset.card_bij (fun j _ ↦ j * p ^ r) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Icc] at hj
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos hj.1 (pow_pos hp.pos r), ?_⟩, dvd_mul_left (p ^ r) j⟩
        exact (Nat.mul_le_mul_right (p ^ r) hj.2).trans (Nat.div_mul_le_self N (p ^ r))
      · intro j₁ _ j₂ _ hj
        exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos r) hj
      · intro k hk
        rw [Finset.mem_filter, Finset.mem_Icc] at hk
        obtain ⟨⟨hk1, hkN⟩, hdvd⟩ := hk
        obtain ⟨j, rfl⟩ := hdvd
        refine ⟨j, Finset.mem_Icc.mpr ⟨?_, ?_⟩, mul_comm j (p ^ r)⟩
        · by_contra hj0
          have hj : j = 0 := by omega
          subst hj
          omega
        · rw [Nat.le_div_iff_mul_le (pow_pos hp.pos r), mul_comm]
          exact hkN
    rw [hbij, Nat.card_Icc 1 (N / p ^ r), Nat.add_sub_cancel]
  have hsub : M (e + 1) ⊆ M e := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, (pow_dvd_pow p (Nat.le_succ e)).trans hk.2⟩
  have heq : (Finset.Icc 1 N).filter (fun k ↦ k.factorization p = e) = M e \ M (e + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, M]
    constructor
    · rintro ⟨⟨hk1, hkN⟩, hfac⟩
      have hk0 : k ≠ 0 := by omega
      rw [hp.pow_dvd_iff_le_factorization hk0, hp.pow_dvd_iff_le_factorization hk0]
      omega
    · rintro ⟨⟨⟨hk1, hkN⟩, hdvd1⟩, hnot⟩
      have hk0 : k ≠ 0 := by omega
      refine ⟨⟨hk1, hkN⟩, ?_⟩
      rw [hp.pow_dvd_iff_le_factorization hk0] at hdvd1
      have hnot' : ¬ (p ^ (e + 1) ∣ k) := fun h ↦ hnot ⟨⟨hk1, hkN⟩, h⟩
      rw [hp.pow_dvd_iff_le_factorization hk0] at hnot'
      omega
  rw [heq, Finset.card_sdiff_of_subset hsub, hcard_M e, hcard_M (e + 1)]

private lemma prod_dvd_deltaArith_of_subset_Icc {a N : ℕ} {s_nat : Finset ℕ}
    (hcard : s_nat.card ≤ a) (hsub : ∀ k ∈ s_nat, 1 ≤ k ∧ k ≤ N) :
    ∏ k ∈ s_nat, k ∣ deltaArith a N := by
  set s : Finset ℤ := s_nat.image (Nat.cast : ℕ → ℤ)
  have hs_card : s.card ≤ a := Finset.card_image_le.trans hcard
  have hs_mem : ∀ x ∈ s, x ≠ 0 ∧ |x| ≤ (N : ℤ) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' := hsub k hk
    rw [abs_of_nonneg (Int.natCast_nonneg k)]
    exact ⟨Int.natCast_ne_zero.mpr (by omega), Int.ofNat_le.mpr hk'.2⟩
  have hs_diam : ∀ x ∈ s, ∀ y ∈ s, x - y ≤ (N : ℤ) := by
    intro x hx y hy
    rw [Finset.mem_image] at hx hy
    obtain ⟨k₁, hk₁, rfl⟩ := hx
    obtain ⟨k₂, hk₂, rfl⟩ := hy
    have h1 := hsub k₁ hk₁
    have h2 := hsub k₂ hk₂
    omega
  have hs_prod : ∏ x ∈ s, x.natAbs = ∏ k ∈ s_nat, k := by
    dsimp only [s]
    rw [Finset.prod_image (Nat.cast_injective.injOn)]
    refine Finset.prod_congr rfl fun k _ ↦ Int.natAbs_natCast k
  rw [← hs_prod]
  exact prod_dvd_deltaArith hs_card hs_mem hs_diam

private lemma factorization_deltaArith_le {a N p : ℕ} (hN : 1 ≤ N) (hp : p.Prime) :
    (deltaArith a N).factorization p ≤
      ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) := by
  rw [deltaArith_def,
    Finset.factorization_lcm (f := id) (fun _ hm ↦ ne_zero_of_mem_windowProdSet hm),
    Finset.sup_le_iff]
  intro m hm
  obtain ⟨s, hcard, hmem, hdiam, rfl⟩ := mem_windowProdSet_iff.mp hm
  dsimp only [id]
  rw [Nat.factorization_prod_apply (fun x hx ↦ Int.natAbs_ne_zero.mpr (hmem x hx).1)]
  have hfac_eq : ∀ x ∈ s, (x.natAbs).factorization p =
      ∑ e ∈ Finset.Icc 1 (Nat.log p N), if p ^ e ∣ x.natAbs then 1 else 0 := by
    intro x hx
    have hx0 : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hmem x hx).1
    have hxN : x.natAbs ≤ N := by
      have hle := (hmem x hx).2
      rw [← Int.natCast_natAbs] at hle
      exact Int.ofNat_le.mp hle
    have hlog : (x.natAbs).factorization p ≤ Nat.log p N := by
      refine (Nat.le_log_iff_pow_le hp.one_lt (Nat.one_le_iff_ne_zero.mp hN)).mpr ?_
      exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0)
        (Nat.ordProj_dvd x.natAbs p)).trans hxN
    have hcard_eq : (Finset.Icc 1 ((x.natAbs).factorization p)).card =
        (x.natAbs).factorization p := by
      rw [Nat.card_Icc 1 _, Nat.add_sub_cancel]
    rw [← hcard_eq, Finset.card_eq_sum_ones, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · intro ⟨he1, he2⟩
      exact ⟨⟨he1, he2.trans hlog⟩, (hp.pow_dvd_iff_le_factorization hx0).mpr he2⟩
    · rintro ⟨⟨he1, _⟩, hdvd⟩
      exact ⟨he1, (hp.pow_dvd_iff_le_factorization hx0).mp hdvd⟩
  calc ∑ x ∈ s, (x.natAbs).factorization p
      = ∑ x ∈ s, ∑ e ∈ Finset.Icc 1 (Nat.log p N),
          (if p ^ e ∣ x.natAbs then 1 else 0) := Finset.sum_congr rfl hfac_eq
    _ = ∑ e ∈ Finset.Icc 1 (Nat.log p N),
          (s.filter (fun x ↦ p ^ e ∣ x.natAbs)).card := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ ≤ ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        exact card_filter_dvd_Icc_le hp hcard hmem hdiam

private lemma sum_le_factorization_deltaArith_of_log_eq {a N p : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hpN : p ≤ N) (he0 : Nat.log p (N / a) = Nat.log p N) :
    ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) ≤
      (deltaArith a N).factorization p := by
  set L : ℕ := Nat.log p N
  have hL1 : 1 ≤ L := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpN)
  have hNa0 : N / a ≠ 0 := by
    intro h0
    rw [h0, Nat.log_zero_right] at he0
    omega
  have hpL_le_div : p ^ L ≤ N / a := by
    rw [← he0]
    exact Nat.pow_log_le_self p hNa0
  have hpL_mul_le : p ^ L * a ≤ N := (Nat.le_div_iff_mul_le ha).mp hpL_le_div
  have hsum_eq : ∑ e ∈ Finset.Icc 1 L, min a (N / p ^ e) = a * L := by
    have hterm : ∀ e ∈ Finset.Icc 1 L, min a (N / p ^ e) = a := by
      intro e he
      have heL : e ≤ L := (Finset.mem_Icc.mp he).2
      have hpe_le : a ≤ N / p ^ e := by
        rw [Nat.le_div_iff_mul_le (pow_pos hp.pos e), mul_comm]
        exact (Nat.mul_le_mul_right a (pow_le_pow_right₀ hp.pos heL)).trans hpL_mul_le
      exact min_eq_left hpe_le
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Nat.card_Icc 1 L,
      Nat.add_sub_cancel, mul_comm]
  let s_nat : Finset ℕ := (Finset.Icc 1 a).image (fun i ↦ i * p ^ L)
  have hs_nat_sub : ∀ k ∈ s_nat, 1 ≤ k ∧ k ≤ N := by
    intro k hk
    rw [Finset.mem_image] at hk
    obtain ⟨i, hi, rfl⟩ := hk
    rw [Finset.mem_Icc] at hi
    refine ⟨Nat.mul_pos hi.1 (pow_pos hp.pos L), ?_⟩
    calc i * p ^ L ≤ a * p ^ L := Nat.mul_le_mul_right (p ^ L) hi.2
      _ = p ^ L * a := mul_comm a (p ^ L)
      _ ≤ N := hpL_mul_le
  have hs_nat_card : s_nat.card ≤ a := by
    refine Finset.card_image_le.trans ?_
    rw [Nat.card_Icc 1 a, Nat.add_sub_cancel]
  have hs_nat_fac : a * L ≤ (∏ k ∈ s_nat, k).factorization p := by
    rw [Nat.factorization_prod_apply (fun k hk ↦ by have := (hs_nat_sub k hk).1; omega)]
    dsimp only [s_nat]
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos L) h)]
    have hterm_ge : ∀ i ∈ Finset.Icc 1 a, L ≤ (i * p ^ L).factorization p := by
      intro i hi
      have hi0 : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
      rw [Nat.factorization_mul hi0 (pow_pos hp.pos L).ne', Finsupp.coe_add,
        Pi.add_apply, hp.factorization_pow, Finsupp.single_eq_same]
      omega
    calc a * L = ∑ _i ∈ Finset.Icc 1 a, L := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc 1 a, Nat.add_sub_cancel]
      _ ≤ ∑ i ∈ Finset.Icc 1 a, (i * p ^ L).factorization p := Finset.sum_le_sum hterm_ge
  have hdvd := prod_dvd_deltaArith_of_subset_Icc hs_nat_card hs_nat_sub
  have hprod_ne0 : ∏ k ∈ s_nat, k ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k hk ↦ by have := (hs_nat_sub k hk).1; omega
  have hfac_le := (Nat.factorization_le_iff_dvd hprod_ne0 (deltaArith_ne_zero a N)).mpr hdvd p
  rw [hsum_eq]
  exact hs_nat_fac.trans hfac_le

private lemma sum_le_factorization_deltaArith {a N p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) :
    ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) ≤
      (deltaArith a N).factorization p := by
  by_cases hpN : p ≤ N
  · by_cases he0 : Nat.log p (N / a) = Nat.log p N
    · exact sum_le_factorization_deltaArith_of_log_eq ha hp hpN he0
    · set L : ℕ := Nat.log p N
      have hL1 : 1 ≤ L := Nat.le_log_of_pow_le hp.one_lt (by simpa using hpN)
      let c : ℕ → ℕ := fun e ↦ min a (N / p ^ e)
      have hc_anti : ∀ e, c (e + 1) ≤ c e := by
        intro e
        have hdiv : N / p ^ (e + 1) ≤ N / p ^ e :=
          Nat.div_le_div_left (pow_le_pow_right₀ hp.pos (Nat.le_succ e)) (pow_pos hp.pos e)
        exact min_le_min le_rfl hdiv
      have hcL1 : c (L + 1) = 0 := by
        have hlt : N < p ^ (L + 1) := Nat.lt_pow_succ_log_self hp.one_lt N
        simp [c, Nat.div_eq_of_lt hlt]
      let A : ℕ → Finset ℕ := fun e ↦ (Finset.Icc 1 N).filter (fun k ↦ k.factorization p = e)
      have hpick : ∀ e : ℕ, ∃ B : Finset ℕ, B ⊆ A e ∧ B.card = c e - c (e + 1) := by
        intro e
        refine Finset.exists_subset_card_eq ?_
        rw [card_Icc_filter_factorization_eq hp e]
        have hdiv : N / p ^ (e + 1) ≤ N / p ^ e :=
          Nat.div_le_div_left (pow_le_pow_right₀ hp.pos (Nat.le_succ e)) (pow_pos hp.pos e)
        dsimp [c]
        omega
      classical
      let B : ℕ → Finset ℕ := fun e ↦ Classical.choose (hpick e)
      have hB_sub : ∀ e, B e ⊆ A e := fun e ↦ (Classical.choose_spec (hpick e)).1
      have hB_card : ∀ e, (B e).card = c e - c (e + 1) :=
        fun e ↦ (Classical.choose_spec (hpick e)).2
      have hB_disj : ∀ e₁ ∈ Finset.Icc 1 L, ∀ e₂ ∈ Finset.Icc 1 L,
          e₁ ≠ e₂ → Disjoint (B e₁) (B e₂) := by
        intro e₁ _ e₂ _ hne
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        have h1 := (Finset.mem_filter.mp (hB_sub e₁ hk1)).2
        have h2 := (Finset.mem_filter.mp (hB_sub e₂ hk2)).2
        exact hne (h1.symm.trans h2)
      set s_nat : Finset ℕ := (Finset.Icc 1 L).biUnion B
      have hs_nat_sub : ∀ k ∈ s_nat, 1 ≤ k ∧ k ≤ N := by
        intro k hk
        rw [Finset.mem_biUnion] at hk
        obtain ⟨e, _, hke⟩ := hk
        exact Finset.mem_Icc.mp (Finset.mem_filter.mp (hB_sub e hke)).1
      have hs_nat_card : s_nat.card ≤ a := by
        rw [Finset.card_biUnion hB_disj]
        have hsum_card : ∑ e ∈ Finset.Icc 1 L, (B e).card =
            ∑ e ∈ Finset.Icc 1 L, (c e - c (e + 1)) :=
          Finset.sum_congr rfl fun e _ ↦ hB_card e
        have htel := sum_Icc_sub_succ_add hc_anti L hL1
        rw [hcL1, add_zero] at htel
        rw [hsum_card, htel]
        exact min_le_left _ _
      have hs_nat_fac : (∏ k ∈ s_nat, k).factorization p = ∑ e ∈ Finset.Icc 1 L, c e := by
        rw [Nat.factorization_prod_apply (fun k hk ↦ by have := (hs_nat_sub k hk).1; omega),
          Finset.sum_biUnion hB_disj]
        have hsum_B : ∀ e ∈ Finset.Icc 1 L,
            ∑ k ∈ B e, k.factorization p = (c e - c (e + 1)) * e := by
          intro e _
          have hconst : ∑ k ∈ B e, k.factorization p = ∑ _k ∈ B e, e :=
            Finset.sum_congr rfl fun k hk ↦ (Finset.mem_filter.mp (hB_sub e hk)).2
          rw [hconst, Finset.sum_const, smul_eq_mul, hB_card e]
        rw [Finset.sum_congr rfl hsum_B]
        have hmul_sum := sum_Icc_sub_succ_mul_add hc_anti L
        rw [hcL1, mul_zero, add_zero] at hmul_sum
        exact hmul_sum
      have hdvd := prod_dvd_deltaArith_of_subset_Icc hs_nat_card hs_nat_sub
      have hprod_ne0 : ∏ k ∈ s_nat, k ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k hk ↦ by have := (hs_nat_sub k hk).1; omega
      have hfac_le := (Nat.factorization_le_iff_dvd hprod_ne0 (deltaArith_ne_zero a N)).mpr hdvd p
      simpa [hs_nat_fac] using hfac_le
  · have hlt : N < p := lt_of_not_ge hpN
    rw [Nat.log_of_lt hlt, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    exact Nat.zero_le _

/-- Exact prime-power factorization formula for `deltaArith a N` when `1 ≤ a` and `1 ≤ N`. -/
theorem deltaArith_eq_formula {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    deltaArith a N = deltaArithFormula a N := by
  refine Nat.eq_of_factorization_eq (deltaArith_ne_zero a N)
    (deltaArithFormula_ne_zero a N) fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [factorization_deltaArithFormula hp]
    exact le_antisymm (factorization_deltaArith_le hN hp) (sum_le_factorization_deltaArith ha hp)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end WindowProductLCM

/-! ### Prime Number Theorem and Harmonic Bounds for `Δ_{a,N}` -/

section PNTAndAsymptotics

open Filter
open scoped Topology Asymptotics

private lemma primeVonMangoldtCoeff_rat_univ (n : ℕ) :
    TauCeti.primeVonMangoldtCoeff ℚ Set.univ n = ArithmeticFunction.vonMangoldt n := by
  by_cases hn : IsPrimePow n
  · obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp hn
    obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
    rw [Rat.HeightOneSpectrum.absNorm_asIdeal] at hv
    rw [← hv, TauCeti.primeVonMangoldtCoeff_rat_natGenerator_pow Set.univ v hk]
    simp only [Set.mem_univ, ↓reduceIte, hv, ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · rw [TauCeti.primeVonMangoldtCoeff_eq_zero_of_not_isPrimePow Set.univ hn,
      ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]

private lemma primePsi_rat_univ_eq_chebyshev_psi (x : ℝ) :
    TauCeti.primePsi ℚ Set.univ x = Chebyshev.psi x := by
  rw [TauCeti.primePsi_eq_sum_range, Chebyshev.psi]
  simp only [primeVonMangoldtCoeff_rat_univ]
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le ⌊x⌋₊),
    Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rfl

/-- The Prime Number Theorem for Chebyshev's `ψ` function: `ψ(x) / x → 1` as `x → ∞`, deduced
from `TauCeti.primeIdealTheorem ℚ`. -/
theorem tendsto_chebyshev_psi_div_self :
    Tendsto (fun x : ℝ ↦ Chebyshev.psi x / x) atTop (𝓝 1) := by
  have hpit : (fun x : ℝ ↦ Chebyshev.psi x) ~[atTop] (fun x : ℝ ↦ x) := by
    rw [← funext primePsi_rat_univ_eq_chebyshev_psi]
    exact (TauCeti.primeIdealTheorem ℚ).1
  exact (Asymptotics.isEquivalent_iff_tendsto_one (eventually_ne_atTop 0)).mp hpit

/-- The Prime Number Theorem for `Nat.lcmUpto`: `(1 / N) log (Nat.lcmUpto N) → 1` as `N → ∞`. -/
theorem tendsto_log_lcmUpto_div :
    Tendsto (fun N : ℕ ↦ Real.log (Nat.lcmUpto N : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
  have hcomp := tendsto_chebyshev_psi_div_self.comp tendsto_natCast_atTop_atTop
  refine hcomp.congr fun N ↦ ?_
  simp only [Function.comp_apply, Chebyshev.psi_eq_log_lcmUpto]

private lemma min_eq_sum_Icc_ite (a m : ℕ) :
    min a m = ∑ k ∈ Finset.Icc 1 a, if k ≤ m then 1 else 0 := by
  have hsub : (Finset.Icc 1 a).filter (fun k ↦ k ≤ m) = Finset.Icc 1 (min a m) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [← Finset.sum_filter, hsub, Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Icc 1 _,
    Nat.add_sub_cancel]

private lemma floor_natCast_div (N k : ℕ) : ⌊(N : ℝ) / (k : ℝ)⌋₊ = N / k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  refine Nat.floor_eq_iff (div_nonneg (Nat.cast_nonneg N) (Nat.cast_nonneg k)) |>.mpr ?_
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  rw [le_div_iff₀ hk_pos, div_lt_iff₀ hk_pos]
  norm_cast
  refine ⟨Nat.div_mul_le_self N k, ?_⟩
  rw [Nat.add_one_mul]
  exact Nat.lt_div_mul_add (Nat.pos_of_ne_zero hk)

/-- Exact identity expressing `log (deltaArith a N)` as a sum of Chebyshev `ψ` values
`∑ k ∈ Finset.Icc 1 a, Chebyshev.psi (N / k)` for `1 ≤ a` and `1 ≤ N`. -/
theorem log_deltaArith_eq_sum_psi {a N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N) :
    Real.log (deltaArith a N : ℝ) = ∑ k ∈ Finset.Icc 1 a, Chebyshev.psi ((N : ℝ) / (k : ℝ)) := by
  rw [deltaArith_eq_formula ha hN, deltaArithFormula_def, Nat.cast_prod,
    Real.log_prod (fun p hp ↦ by
      exact_mod_cast pow_ne_zero _ (Nat.prime_of_mem_primesLE hp).ne_zero)]
  have hterm_log : ∀ p ∈ Nat.primesLE N,
      Real.log ((p ^ ∑ e ∈ Finset.Icc 1 (Nat.log p N), min a (N / p ^ e) : ℕ) : ℝ) =
        ∑ e ∈ Finset.Icc 1 (Nat.log p N),
          ∑ k ∈ Finset.Icc 1 a, (if p ^ e ≤ N / k then Real.log (p : ℝ) else 0) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    push_cast
    rw [Real.log_pow, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [min_eq_sum_Icc_ite, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hq_pos : 0 < p ^ e := pow_pos hp_prime.pos e
    have hk_pos : 0 < k := by omega
    have hiff : k ≤ N / p ^ e ↔ p ^ e ≤ N / k := by
      rw [Nat.le_div_iff_mul_le hq_pos, Nat.le_div_iff_mul_le hk_pos, mul_comm]
    simp only [hiff]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm_log]
  rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hpsi_k : Chebyshev.psi ((N : ℝ) / (k : ℝ)) =
      ∑ p ∈ Nat.primesLE (N / k), (Nat.log p (N / k) : ℝ) * Real.log (p : ℝ) := by
    rw [Chebyshev.psi_eq_psi_coe_floor, floor_natCast_div, Chebyshev.psi_eq_sum_mul_log_prime]
  rw [hpsi_k]
  have hsub : Nat.primesLE (N / k) ⊆ Nat.primesLE N := fun p hp ↦ by
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans (Nat.div_le_self N k), hp.2⟩
  symm
  rw [← Finset.sum_subset hsub ?_]
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hp_le : p ≤ N / k := Nat.le_of_mem_primesLE hp
    have hNk_pos : 0 < N / k := lt_of_lt_of_le hp_prime.pos hp_le
    have hlog_le : Nat.log p (N / k) ≤ Nat.log p N := Nat.log_mono_right (Nat.div_le_self N k)
    have hfilt : (Finset.Icc 1 (Nat.log p N)).filter (fun e ↦ p ^ e ≤ N / k) =
        Finset.Icc 1 (Nat.log p (N / k)) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨he1, _⟩, hpow⟩
        exact ⟨he1, Nat.le_log_of_pow_le hp_prime.one_lt hpow⟩
      · rintro ⟨he1, he2⟩
        exact ⟨⟨he1, he2.trans hlog_le⟩, Nat.pow_le_of_le_log hNk_pos.ne' he2⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, Nat.card_Icc 1 _,
      Nat.add_sub_cancel]
  · intro p hpN hpNk
    rw [Nat.mem_primesLE] at hpN hpNk
    have hp_prime : p.Prime := hpN.2
    have hlt : N / k < p := by
      by_contra hle
      exact hpNk ⟨not_lt.mp hle, hp_prime⟩
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have he1 : 1 ≤ e := (Finset.mem_Icc.mp he).1
    have hpow_gt : N / k < p ^ e := lt_of_lt_of_le hlt (Nat.le_self_pow (by omega) p)
    simp only [hpow_gt.not_ge, ↓reduceIte]

/-- Asymptotic of `deltaArith a N` as `N → ∞` with `a ≥ 1` fixed:
`(1 / N) log Δ_{a,N} → ∑_{j=1}^a 1 / j`. -/
theorem tendsto_log_deltaArith_div {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun N : ℕ ↦ Real.log (deltaArith a N : ℝ) / (N : ℝ)) atTop
      (𝓝 (∑ j ∈ Finset.Icc 1 a, (1 : ℝ) / (j : ℝ))) := by
  have hterm : ∀ k ∈ Finset.Icc 1 a,
      Tendsto (fun N : ℕ ↦ (1 : ℝ) / (k : ℝ) *
        (Chebyshev.psi ((N : ℝ) / (k : ℝ)) / ((N : ℝ) / (k : ℝ))))
        atTop (𝓝 ((1 : ℝ) / (k : ℝ))) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_top : Tendsto (fun N : ℕ ↦ (N : ℝ) / (k : ℝ)) atTop atTop :=
      Tendsto.atTop_div_const hk_pos tendsto_natCast_atTop_atTop
    have hlim := (tendsto_chebyshev_psi_div_self.comp hdiv_top).const_mul ((1 : ℝ) / (k : ℝ))
    simpa only [Function.comp_apply, mul_one] using hlim
  have hsum_lim :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 a,
        (1 : ℝ) / (k : ℝ) * (Chebyshev.psi ((N : ℝ) / (k : ℝ)) / ((N : ℝ) / (k : ℝ))))
        atTop (𝓝 (∑ k ∈ Finset.Icc 1 a, (1 : ℝ) / (k : ℝ))) :=
    tendsto_finsetSum _ hterm
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [log_deltaArith_eq_sum_psi ha hN, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN0, hk0]

/-- Harmonic upper bound in terms of Euler's constant: for every `a : ℕ`,
`∑_{j=1}^a 1 / j ≤ γ + log (a + 1)`. -/
theorem sum_Icc_inv_le_eulerMascheroni_add_log (a : ℕ) :
    (∑ j ∈ Finset.Icc 1 a, (1 : ℝ) / (j : ℝ)) ≤
      Real.eulerMascheroniConstant + Real.log ((a : ℝ) + 1) := by
  have hsum : (∑ j ∈ Finset.Icc 1 a, (1 : ℝ) / (j : ℝ)) = (harmonic a : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
  have hlt := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant a
  rw [Real.eulerMascheroniSeq] at hlt
  linarith

/-- Eventually as `N → ∞` (for fixed `a ≥ 1`),
`Nat.lcmUpto N ^ 2 * deltaArith a N ≤ (exp 3 * (a + 1)) ^ N`. -/
theorem eventually_lcmUpto_sq_mul_deltaArith_le {a : ℕ} (ha : 1 ≤ a) :
    ∀ᶠ N : ℕ in atTop,
      ((Nat.lcmUpto N ^ 2 * deltaArith a N : ℕ) : ℝ) ≤ (Real.exp 3 * ((a : ℝ) + 1)) ^ N := by
  set H : ℝ := ∑ j ∈ Finset.Icc 1 a, (1 : ℝ) / (j : ℝ)
  have h1 : ∀ᶠ N : ℕ in atTop, Real.log (Nat.lcmUpto N : ℝ) / (N : ℝ) < 1 + 1 / 12 :=
    (tendsto_log_lcmUpto_div.eventually (gt_mem_nhds (by norm_num)))
  have h2 : ∀ᶠ N : ℕ in atTop, Real.log (deltaArith a N : ℝ) / (N : ℝ) < H + 1 / 6 :=
    ((tendsto_log_deltaArith_div ha).eventually (gt_mem_nhds (by linarith)))
  have h3 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  filter_upwards [h1, h2, h3] with N h1N h2N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hlcm_pos : (0 : ℝ) < (Nat.lcmUpto N : ℝ) := Nat.cast_pos.mpr (Nat.lcmUpto_pos N)
  have hdel_pos : (0 : ℝ) < (deltaArith a N : ℝ) := Nat.cast_pos.mpr (deltaArith_pos a N)
  have hprod_pos : (0 : ℝ) < ((Nat.lcmUpto N ^ 2 * deltaArith a N : ℕ) : ℝ) := by
    exact_mod_cast mul_pos (pow_pos (Nat.lcmUpto_pos N) 2) (deltaArith_pos a N)
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
  have hbase_pos : (0 : ℝ) < Real.exp 3 * ((a : ℝ) + 1) := by positivity
  have hH_le : H ≤ Real.eulerMascheroniConstant + Real.log ((a : ℝ) + 1) :=
    sum_Icc_inv_le_eulerMascheroni_add_log a
  have hγ : Real.eulerMascheroniConstant < 2 / 3 := Real.eulerMascheroniConstant_lt_two_thirds
  have hlog_div :
      Real.log ((Nat.lcmUpto N ^ 2 * deltaArith a N : ℕ) : ℝ) / (N : ℝ) <
        3 + Real.log ((a : ℝ) + 1) := by
    have hsplit : Real.log ((Nat.lcmUpto N ^ 2 * deltaArith a N : ℕ) : ℝ) / (N : ℝ) =
        2 * (Real.log (Nat.lcmUpto N : ℝ) / (N : ℝ)) +
          Real.log (deltaArith a N : ℝ) / (N : ℝ) := by
      push_cast
      rw [Real.log_mul (pow_ne_zero 2 hlcm_pos.ne') hdel_pos.ne', Real.log_pow]
      ring
    rw [hsplit]
    linarith
  have hlog_le : Real.log ((Nat.lcmUpto N ^ 2 * deltaArith a N : ℕ) : ℝ) ≤
      Real.log ((Real.exp 3 * ((a : ℝ) + 1)) ^ N) := by
    have hmul := (div_lt_iff₀ hN_pos).mp hlog_div
    rw [Real.log_pow, Real.log_mul (Real.exp_pos 3).ne' ha1_pos.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff hprod_pos (pow_pos hbase_pos N)).mp hlog_le

end PNTAndAsymptotics

/-! ### Farhi's Binomial LCM Identity -/

section BinomialLCM

private lemma lcm_range_choose_ne_zero (N : ℕ) :
    (Finset.range (N + 1)).lcm (fun i ↦ N.choose i) ≠ 0 := by
  rw [ne_eq, Finset.lcm_eq_zero_iff]
  rintro ⟨i, hi, h0⟩
  exact (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).ne' h0

/-- Farhi's binomial LCM identity: for every `N : ℕ`,
`(N + 1) * lcm_{0 ≤ i ≤ N} choose N i = Nat.lcmUpto (N + 1)`. -/
theorem mul_lcm_choose_eq_lcmUpto (N : ℕ) :
    (N + 1) * ((Finset.range (N + 1)).lcm (fun i ↦ N.choose i)) = Nat.lcmUpto (N + 1) := by
  have hlhs_ne0 : (N + 1) * ((Finset.range (N + 1)).lcm (fun i ↦ N.choose i)) ≠ 0 :=
    Nat.mul_ne_zero (Nat.add_one_ne_zero N) (lcm_range_choose_ne_zero N)
  refine Nat.eq_of_factorization_eq hlhs_ne0 (Nat.lcmUpto_ne_zero (N + 1)) fun p ↦ ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.add_one_ne_zero N) (lcm_range_choose_ne_zero N),
      Finsupp.coe_add, Pi.add_apply, Nat.factorization_lcmUpto (N + 1) hp,
      Finset.factorization_lcm (fun i hi ↦
        (Nat.choose_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).ne')]
    set S_sup : ℕ := (Finset.range (N + 1)).sup (fun i ↦ (N.choose i).factorization p)
    have hid : ∀ i ∈ Finset.range (N + 1),
        (N + 1).factorization p + (N.choose i).factorization p =
          (i + 1).factorization p + ((N + 1).choose (i + 1)).factorization p := by
      intro i hi
      have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hmul := congrArg (fun m ↦ m.factorization p) (Nat.add_one_mul_choose_eq N i)
      rw [Nat.factorization_mul (Nat.add_one_ne_zero N) (Nat.choose_pos hi_le).ne',
        Nat.factorization_mul (Nat.choose_pos (by omega : i + 1 ≤ N + 1)).ne'
          (Nat.add_one_ne_zero i)] at hmul
      simpa only [Finsupp.coe_add, Pi.add_apply, add_comm ((i + 1).factorization p)] using hmul
    refine le_antisymm ?_ ?_
    · have hle : S_sup ≤ Nat.log p (N + 1) - (N + 1).factorization p := by
        rw [Finset.sup_le_iff]
        intro i hi
        have hi_le : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hk := Nat.factorization_add_factorization_choose_le_log (p := p)
          (by omega : i + 1 ≤ N + 1)
        rw [← hid i hi] at hk
        omega
      have hle_log : (N + 1).factorization p ≤ Nat.log p (N + 1) :=
        Nat.le_log_of_pow_le hp.one_lt
          (Nat.le_of_dvd (Nat.add_one_pos N) (Nat.ordProj_dvd (N + 1) p))
      omega
    · by_cases hlog : Nat.log p (N + 1) = 0
      · rw [hlog]
        exact Nat.zero_le _
      · set L : ℕ := Nat.log p (N + 1)
        have hpL_pos : 0 < p ^ L := pow_pos hp.pos L
        have hpL_le : p ^ L ≤ N + 1 := Nat.pow_log_le_self p (Nat.add_one_ne_zero N)
        set i : ℕ := p ^ L - 1
        have hi_mem : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have hi_succ : i + 1 = p ^ L := Nat.sub_add_cancel hpL_pos
        have hi_fac : (i + 1).factorization p = L := by
          rw [hi_succ, hp.factorization_pow, Finsupp.single_eq_same]
        have hsup_ge : (N.choose i).factorization p ≤ S_sup :=
          Finset.le_sup (f := fun j ↦ (N.choose j).factorization p) hi_mem
        have hkey := hid i hi_mem
        rw [hi_fac] at hkey
        omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Division form of Farhi's binomial LCM identity: for every `N : ℕ`,
`lcm_{0 ≤ i ≤ N} choose N i = Nat.lcmUpto (N + 1) / (N + 1)`. -/
theorem lcm_choose_eq_lcmUpto_div (N : ℕ) :
    ((Finset.range (N + 1)).lcm (fun i ↦ N.choose i)) = Nat.lcmUpto (N + 1) / (N + 1) := by
  rw [← mul_lcm_choose_eq_lcmUpto N, Nat.mul_div_cancel_left _ (Nat.succ_pos N)]

/-- Divisibility corollary of Farhi's binomial LCM identity: for `2 ≤ k` and `T ≤ k - 2`,
`(k - 1) * (k - 2).choose T` divides `Nat.lcmUpto k`. -/
theorem mul_choose_dvd_lcmUpto {k T : ℕ} (hk : 2 ≤ k) (hT : T ≤ k - 2) :
    (k - 1) * (k - 2).choose T ∣ Nat.lcmUpto k := by
  have hT_mem : T ∈ Finset.range ((k - 2) + 1) := Finset.mem_range.mpr (by omega)
  have hdvd_lcm : (k - 2).choose T ∣
      (Finset.range ((k - 2) + 1)).lcm (fun i ↦ (k - 2).choose i) :=
    Finset.dvd_lcm hT_mem
  have hmul_dvd : (k - 1) * (k - 2).choose T ∣
      ((k - 2) + 1) * ((Finset.range ((k - 2) + 1)).lcm (fun i ↦ (k - 2).choose i)) := by
    have hk1 : k - 1 = (k - 2) + 1 := by omega
    rw [hk1]
    exact Nat.mul_dvd_mul_left ((k - 2) + 1) hdvd_lcm
  rw [mul_lcm_choose_eq_lcmUpto (k - 2)] at hmul_dvd
  exact hmul_dvd.trans (Nat.lcmUpto_dvd_lcmUpto (by omega))

end BinomialLCM

end Papers.arxiv_2109_10136
