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

public import Mathlib.Data.PNat.Interval
public import Papers.arxiv_2106_09324.FockSpace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Number-Theoretic Bose-Hubbard Hamiltonian and $k$-Particle Conservation

This module defines the number-theoretic Bose-Hubbard Hamiltonian on `ArithmeticCore` from
Section 1 and Subsections 2.2–2.3 of A. P. Sowa and J. Fransson, *Solving the Bose-Hubbard model
in new ways* (`arXiv:2106.09324v3`), under standard Lean axioms.

## Main declarations

* `orderModeCore`, `hopBondCore`, `orderCore`, `hopCore`, `bhCore`:
  mode-wise interaction, nearest-neighbor prime hopping, and full Bose-Hubbard Hamiltonian on
  `ArithmeticCore`, matching Equations (`NT_BH`), (`Schrod`), (`diag_BH`), and (`hopping`).
* `inner_coreToHilbert_orderCore`, `inner_coreToHilbert_hopCore`, `inner_coreToHilbert_bhCore`:
  formal symmetry of `orderCore`, `hopCore`, and `bhCore` on `ArithmeticCore`.
* `orderCore_commute_totalNumberCore`, `hopCore_commute_totalNumberCore`,
  `bhCore_commute_totalNumberCore`, `bhCore_mem_kParticleCore`: particle-number conservation
  (`H_N_commute`) and $k$-particle core invariance (`Block_factorization`).

## Source correspondence

Corresponds to Equation (`NT_BH`) (line 54), Subsection 2.2 (`Block_factorization`, `H_N_commute`,
lines 167–174), and Subsection 2.3 (`Schrod`, `diag_BH`, `hopping`, lines 204–218) of
`Bose-Hubbard_NT_Quanta_onecolumn.tex` (`arXiv:2106.09324v3`).

## Formalization Notes

None for the algebraic operator definitions, formal symmetry, and particle-number conservation
theorems in this module; see `BoseHubbardSectors.lean` and `BoseHubbardMatrix.lean` for sector
spectrum and row-sparsity discrepancies.
-/

public section

namespace Papers.arxiv_2106_09324

open scoped BigOperators InnerProductSpace ENNReal

/-! ### Prime Index Helpers -/

private lemma lt_nth_prime (m : ℕ) : m < Nat.nth Nat.Prime m := by
  induction m with
  | zero =>
      have h : Nat.nth Nat.Prime 0 = 2 := (nthPrime_coe_def 1).symm.trans nthPrime_one
      omega
  | succ m ih =>
      exact lt_of_le_of_lt ih
        (Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self m))

/-- Every site index $n \in \mathbb{N}_+$ satisfies $n \le p_n$. -/
theorem pnat_le_nthPrime (n : ℕ+) : (n : ℕ) ≤ (nthPrime n : ℕ) := by
  have hlt := lt_nth_prime ((n : ℕ) - 1); have hpos := n.pos
  rw [nthPrime_coe_def]; omega

/-- Every site index $n \in \mathbb{N}_+$ satisfies $n \le p_{n+1}$. -/
theorem succPrime_le (n : ℕ+) : (n : ℕ) ≤ (nthPrime (n + 1) : ℕ) :=
  (by exact_mod_cast Nat.le_succ (n : ℕ) : (n : ℕ) ≤ (n + 1 : ℕ)).trans
    (pnat_le_nthPrime (n + 1))

/-- Injectivity of the prime enumeration `nthPrime`. -/
theorem nthPrime_inj : Function.Injective nthPrime :=
  fun _ _ h ↦ nthPrime_strictMono.injective (congr_arg (fun p : Nat.Primes ↦ (p : ℕ)) h)

/-- Injectivity of the shifted prime enumeration `n ↦ nthPrime (n + 1)`. -/
theorem succPrime_inj : Function.Injective (fun n : ℕ+ ↦ nthPrime (n + 1)) := fun _ _ h ↦
  PNat.coe_injective (Nat.succ.inj (congr_arg PNat.val (nthPrime_inj h)))

/-- Consecutive primes $p_n$ and $p_{n+1}$ are distinct. -/
theorem nthPrime_ne_succ (n : ℕ+) : nthPrime n ≠ nthPrime (n + 1) := fun h ↦ by
  have hlt := nthPrime_strictMono (show n < n + 1 by change (n : ℕ) < (n : ℕ) + 1; omega)
  dsimp only at hlt; rw [h] at hlt; exact lt_irrefl _ hlt

/-- Bijection between `ℕ+` and `Nat.Primes` given by `nthPrime`. -/
noncomputable def nthPrimeEquiv : ℕ+ ≃ Nat.Primes :=
  Equiv.ofBijective nthPrime ⟨nthPrime_inj, nthPrime_surjective⟩

private lemma pnat_mul_right_cancel' {a b c : ℕ+} (h : a * c = b * c) : a = b :=
  PNat.coe_injective (Nat.eq_of_mul_eq_mul_right c.pos (congr_arg PNat.val h))

/-- Dividing $n$ by a prime $p \mid n$ preserves the multiplicity of every prime $q \ne p$. -/
theorem primeMult_divPrime_of_ne' {n : ℕ+} {p q : Nat.Primes}
    (hpq : p ≠ q) (h : (p : ℕ) ∣ (n : ℕ)) :
    primeMult q (divPrime n p h) = primeMult q n := by
  have hmul := congr_arg (primeMult q) (divPrime_mul h)
  rwa [primeMult_mul, primeMult_prime_of_ne hpq.symm, add_zero] at hmul

/-- Dividing $n$ by a prime $p \mid n$ decreases the multiplicity of $p$ by $1$. -/
theorem primeMult_divPrime' {n : ℕ+} {p : Nat.Primes} (h : (p : ℕ) ∣ (n : ℕ)) :
    primeMult p (divPrime n p h) + 1 = primeMult p n := by
  have hmul := congr_arg (primeMult p) (divPrime_mul h)
  rwa [primeMult_mul, primeMult_prime_self] at hmul

/-- Divisibility among enumerated primes characterizes index equality. -/
theorem nthPrime_dvd_iff_eq {i n : ℕ+} :
    (nthPrime n : ℕ) ∣ ((nthPrime i : ℕ+) : ℕ) ↔ n = i := by
  rw [Nat.Primes.coe_pnat_nat, Nat.dvd_prime (nthPrime i).prop]
  exact ⟨fun h ↦ nthPrime_inj (Nat.Primes.coe_nat_injective
    (h.resolve_left (nthPrime n).prop.ne_one)), fun h ↦ by subst h; right; rfl⟩

/-- Dividing a prime $p$ by itself gives $1$. -/
theorem divPrime_prime_self {p : Nat.Primes} (h : (p : ℕ) ∣ ((p : ℕ+) : ℕ)) :
    divPrime (p : ℕ+) p h = 1 :=
  pnat_mul_right_cancel' (by rw [divPrime_mul, one_mul])

/-! ### Bose-Hubbard Hamiltonian on `ArithmeticCore` -/

/-- The single-mode on-site interaction and chemical-potential operator
$\frac{U}{2}\hat{N}_p(\hat{N}_p - 1) - \mu \hat{N}_p$ on `ArithmeticCore`. -/
noncomputable def orderModeCore (U μ : ℝ) (p : Nat.Primes) :
    ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  ((U / 2 : ℝ) : ℂ) • (numberCore p ∘ₗ numberCore p - numberCore p) - (μ : ℂ) • numberCore p

theorem orderModeCore_def (U μ : ℝ) (p : Nat.Primes) :
    orderModeCore U μ p =
      ((U / 2 : ℝ) : ℂ) • (numberCore p ∘ₗ numberCore p - numberCore p) -
        (μ : ℂ) • numberCore p := by rfl

@[simp]
theorem orderModeCore_single (U μ : ℝ) (p : Nat.Primes) (m : ℕ+) :
    orderModeCore U μ p (Finsupp.single m 1) =
      ((U / 2 * (primeMult p m : ℝ) ^ 2 - (U / 2 + μ) * (primeMult p m : ℝ) : ℝ) : ℂ) •
        Finsupp.single m 1 := by
  rw [orderModeCore_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, numberCore_single,
    map_smul, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

@[simp]
theorem orderModeCore_apply (U μ : ℝ) (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    orderModeCore U μ p f m =
      ((U / 2 * (primeMult p m : ℝ) ^ 2 -
        (U / 2 + μ) * (primeMult p m : ℝ) : ℝ) : ℂ) * f m := by
  rw [orderModeCore_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, Finsupp.coe_sub,
    Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, numberCore_apply]
  push_cast; ring

/-- The nearest-neighbor hopping bond operator
$\hat{a}_{p_n}^\dagger \hat{a}_{p_{n+1}} + \hat{a}_{p_{n+1}}^\dagger \hat{a}_{p_n}$
at prime index $n \in \mathbb{N}_+$ on `ArithmeticCore`. -/
noncomputable def hopBondCore (n : ℕ+) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  createCore (nthPrime n) ∘ₗ annihilCore (nthPrime (n + 1)) +
    createCore (nthPrime (n + 1)) ∘ₗ annihilCore (nthPrime n)

theorem hopBondCore_def (n : ℕ+) :
    hopBondCore n =
      createCore (nthPrime n) ∘ₗ annihilCore (nthPrime (n + 1)) +
        createCore (nthPrime (n + 1)) ∘ₗ annihilCore (nthPrime n) := by rfl

@[simp]
theorem hopBondCore_apply (n : ℕ+) (f : ArithmeticCore) (m : ℕ+) :
    hopBondCore n f m =
      (if h : (nthPrime n : ℕ) ∣ (m : ℕ) then
        (Real.sqrt ((primeMult (nthPrime (n + 1)) m : ℝ) + 1) : ℂ) *
          (Real.sqrt (primeMult (nthPrime n) m : ℝ) : ℂ) *
            f (divPrime m (nthPrime n) h * (nthPrime (n + 1) : ℕ+))
      else 0) +
      (if h : (nthPrime (n + 1) : ℕ) ∣ (m : ℕ) then
        (Real.sqrt ((primeMult (nthPrime n) m : ℝ) + 1) : ℂ) *
          (Real.sqrt (primeMult (nthPrime (n + 1)) m : ℝ) : ℂ) *
            f (divPrime m (nthPrime (n + 1)) h * (nthPrime n : ℕ+))
      else 0) := by
  rw [hopBondCore_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, Finsupp.coe_add, Pi.add_apply,
    createCore_apply, createFun_apply, annihilCore_apply, annihilFun_apply]
  congr 1 <;> split_ifs with h
  · rw [primeMult_divPrime_of_ne' (nthPrime_ne_succ n) h]; ring
  · rfl
  · rw [primeMult_divPrime_of_ne' (nthPrime_ne_succ n).symm h]; ring
  · rfl

private noncomputable def coreMaxBound (f : ArithmeticCore) : ℕ+ :=
  ⟨f.support.sup PNat.val + 1, Nat.succ_pos _⟩

private lemma dvd_support_le_coreMaxBound {f : ArithmeticCore} {m n : ℕ+}
    (hm : m ∈ f.support) (hdvd : (nthPrime n : ℕ) ∣ (m : ℕ)) :
    n ∈ Finset.Icc 1 (coreMaxBound f) := by
  rw [Finset.mem_Icc]; refine ⟨n.pos, ?_⟩
  have h1 := pnat_le_nthPrime n; have h2 := Nat.le_of_dvd m.pos hdvd
  have h3 := Finset.le_sup (f := PNat.val) hm
  change (n : ℕ) ≤ f.support.sup PNat.val + 1; omega

private lemma orderModeCore_support_subset (U μ : ℝ) (f : ArithmeticCore) :
    Function.support (fun n : ℕ+ ↦ orderModeCore U μ (nthPrime n) f) ⊆
      Finset.Icc 1 (coreMaxBound f) := by
  intro n hn; by_contra hnot; apply hn; ext m
  by_cases hm : m ∈ f.support
  · simp [primeMult_eq_zero_of_not_dvd (fun h ↦ hnot (dvd_support_le_coreMaxBound hm h))]
  · simp [Finsupp.notMem_support_iff.mp hm]

private lemma create_comp_annihil_eq_zero_of_notMem {p q : Nat.Primes} (f : ArithmeticCore)
    (hq : ∀ m ∈ f.support, ¬ (q : ℕ) ∣ (m : ℕ)) :
    createCore p (annihilCore q f) = 0 := by
  rw [← f.sum_single, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [show Finsupp.single m (f m) = f m • Finsupp.single m (1 : ℂ) by simp [Finsupp.smul_single],
    map_smul, map_smul, annihilCore_single_of_not_dvd q (hq m hm), map_zero, smul_zero]

private lemma hopBondCore_support_subset (f : ArithmeticCore) :
    Function.support (fun n : ℕ+ ↦ hopBondCore n f) ⊆ Finset.Icc 1 (coreMaxBound f) := by
  intro n hn; by_contra hnot; apply hn; dsimp only
  have hnd1 : ∀ m ∈ f.support, ¬ (nthPrime (n + 1) : ℕ) ∣ (m : ℕ) := fun m hm hd ↦ hnot <| by
    rw [Finset.mem_coe, Finset.mem_Icc]; refine ⟨n.pos, ?_⟩
    have h1 := (succPrime_le n).trans (Nat.le_of_dvd m.pos hd)
    have h2 := Finset.le_sup (f := PNat.val) hm
    change (n : ℕ) ≤ f.support.sup PNat.val + 1; omega
  have hnd2 : ∀ m ∈ f.support, ¬ (nthPrime n : ℕ) ∣ (m : ℕ) :=
    fun m hm hd ↦ hnot (dvd_support_le_coreMaxBound hm hd)
  rw [hopBondCore_def, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    create_comp_annihil_eq_zero_of_notMem f hnd1, create_comp_annihil_eq_zero_of_notMem f hnd2,
    add_zero]

private lemma orderModeCore_finiteSupport (U μ : ℝ) (f : ArithmeticCore) :
    Set.Finite (Function.support (fun n : ℕ+ ↦ orderModeCore U μ (nthPrime n) f)) :=
  (Finset.Icc 1 (coreMaxBound f)).finite_toSet.subset (orderModeCore_support_subset U μ f)

private lemma hopBondCore_finiteSupport (f : ArithmeticCore) :
    Set.Finite (Function.support (fun n : ℕ+ ↦ hopBondCore n f)) :=
  (Finset.Icc 1 (coreMaxBound f)).finite_toSet.subset (hopBondCore_support_subset f)

/-- The diagonal on-site interaction and chemical-potential part $\mathcal{H}_{\mathrm{order}}$
of the Bose-Hubbard Hamiltonian on `ArithmeticCore`. -/
noncomputable def orderCore (U μ : ℝ) : ArithmeticCore →ₗ[ℂ] ArithmeticCore where
  toFun f := ∑ᶠ n : ℕ+, orderModeCore U μ (nthPrime n) f
  map_add' f g := by
    simp_rw [map_add]
    exact finsum_add_distrib (orderModeCore_finiteSupport U μ f)
      (orderModeCore_finiteSupport U μ g)
  map_smul' c f := by simp_rw [map_smul]; exact (smul_finsum c _).symm

theorem orderCore_eq_finsum (U μ : ℝ) (f : ArithmeticCore) :
    orderCore U μ f = ∑ᶠ n : ℕ+, orderModeCore U μ (nthPrime n) f := by rfl

@[simp]
theorem orderCore_single (U μ : ℝ) (m : ℕ+) :
    orderCore U μ (Finsupp.single m 1) =
      ((U / 2 * (sqOmega m : ℝ) - (U / 2 + μ) * (totalOmega m : ℝ) : ℝ) : ℂ) •
        Finsupp.single m 1 := by
  classical
  let s := Finset.Icc 1 (coreMaxBound (Finsupp.single m (1 : ℂ)))
  have h1 : (∑ᶠ p : Nat.Primes, orderModeCore U μ p (Finsupp.single m 1)) =
      orderCore U μ (Finsupp.single m 1) := by
    rw [orderCore_eq_finsum]
    exact (finsum_comp_equiv nthPrimeEquiv
      (f := fun p : Nat.Primes ↦ orderModeCore U μ p (Finsupp.single m 1))).symm
  have hfin : ∀ T : Nat.Primes → ArithmeticCore →ₗ[ℂ] ArithmeticCore,
      (∀ p : Nat.Primes, ¬ (p : ℕ) ∣ (m : ℕ) → T p (Finsupp.single m 1) = 0) →
      Set.Finite (Function.support (fun p : Nat.Primes ↦ T p (Finsupp.single m 1))) := by
    intro T hT; refine (s.image nthPrime).finite_toSet.subset fun p hp ↦ ?_
    obtain ⟨n, rfl⟩ := nthPrime_surjective p
    have hn : n ∈ s := by
      by_contra hnot; exact hp (hT _ fun hd ↦ hnot (dvd_support_le_coreMaxBound (by simp) hd))
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hn)
  have hfin_sq := hfin (fun p ↦ numberCore p ∘ₗ numberCore p) fun p hnd ↦ by
    simp [LinearMap.comp_apply, numberCore_single, primeMult_eq_zero_of_not_dvd hnd]
  have hfin_num := hfin numberCore fun p hnd ↦ by
    simp [numberCore_single, primeMult_eq_zero_of_not_dvd hnd]
  let c1 : ℂ := ((U / 2 : ℝ) : ℂ); let c2 : ℂ := ((U / 2 + μ : ℝ) : ℂ)
  have hmode : ∀ p : Nat.Primes, orderModeCore U μ p (Finsupp.single m 1) =
      c1 • (numberCore p ∘ₗ numberCore p) (Finsupp.single m 1) -
        c2 • numberCore p (Finsupp.single m 1) := fun p ↦ by
    rw [orderModeCore_def]
    simp only [c1, c2, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, Complex.ofReal_add]
    rw [add_smul]; abel
  rw [← h1]; simp_rw [hmode]
  rw [finsum_sub_distrib (hfin_sq.subset fun p hp h0 ↦ hp (by simp [h0]))
    (hfin_num.subset fun p hp h0 ↦ hp (by simp [h0])),
    ← smul_finsum c1, ← smul_finsum c2, sum_sq_numberCore_single,
    totalNumberCore_single_eq_finsum, smul_smul, smul_smul, ← sub_smul]
  congr 1; simp only [c1, c2]; push_cast; ring

@[simp]
theorem orderCore_apply (U μ : ℝ) (f : ArithmeticCore) (n : ℕ+) :
    orderCore U μ f n =
      ((U / 2 * (sqOmega n : ℝ) - (U / 2 + μ) * (totalOmega n : ℝ) : ℝ) : ℂ) * f n := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      have hsm : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by
        simp [Finsupp.smul_single]
      simp only [map_add, Finsupp.coe_add, Pi.add_apply, hsm, map_smul, orderCore_single,
        Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, ih, Finsupp.single_apply]
      split_ifs with h
      · subst h; ring
      · ring

/-- The nearest-neighbor hopping operator $\mathcal{H}_{\mathrm{hop}}$ of the Bose-Hubbard
Hamiltonian on `ArithmeticCore`. -/
noncomputable def hopCore : ArithmeticCore →ₗ[ℂ] ArithmeticCore where
  toFun f := ∑ᶠ n : ℕ+, hopBondCore n f
  map_add' f g := by
    simp_rw [map_add]
    exact finsum_add_distrib (hopBondCore_finiteSupport f) (hopBondCore_finiteSupport g)
  map_smul' c f := by simp_rw [map_smul]; exact (smul_finsum c _).symm

theorem hopCore_eq_finsum (f : ArithmeticCore) :
    hopCore f = ∑ᶠ n : ℕ+, hopBondCore n f := by rfl

private lemma hopBondCore_apply_eq_zero_of_gt {f : ArithmeticCore} {m n : ℕ+}
    (hn : m < n) : hopBondCore n f m = 0 := by
  have h1 : ¬ (nthPrime n : ℕ) ∣ (m : ℕ) := fun h ↦ by
    have := (pnat_le_nthPrime n).trans (Nat.le_of_dvd m.pos h)
    have hlt : (m : ℕ) < (n : ℕ) := hn; omega
  have h2 : ¬ (nthPrime (n + 1) : ℕ) ∣ (m : ℕ) := fun h ↦ by
    have := (pnat_le_nthPrime (n + 1)).trans (Nat.le_of_dvd m.pos h)
    have hlt : (m : ℕ) < (n : ℕ) := hn; change (n : ℕ) + 1 ≤ (m : ℕ) at this; omega
  simp [hopBondCore_apply, h1, h2]

/-- Finite-sum form of `hopCore_apply` over `Finset.Icc 1 m`. -/
theorem hopCore_apply_sum_Icc (f : ArithmeticCore) (m : ℕ+) :
    hopCore f m =
      ∑ n ∈ Finset.Icc 1 m,
        ((if h : (nthPrime n : ℕ) ∣ (m : ℕ) then
          (Real.sqrt ((primeMult (nthPrime (n + 1)) m : ℝ) + 1) : ℂ) *
            (Real.sqrt (primeMult (nthPrime n) m : ℝ) : ℂ) *
              f (divPrime m (nthPrime n) h * (nthPrime (n + 1) : ℕ+))
        else 0) +
        (if h : (nthPrime (n + 1) : ℕ) ∣ (m : ℕ) then
          (Real.sqrt ((primeMult (nthPrime n) m : ℝ) + 1) : ℂ) *
            (Real.sqrt (primeMult (nthPrime (n + 1)) m : ℝ) : ℂ) *
              f (divPrime m (nthPrime (n + 1)) h * (nthPrime n : ℕ+))
        else 0)) := by
  classical
  have hs := (hopBondCore_support_subset f).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_right m (coreMaxBound f))))
  rw [hopCore_eq_finsum, finsum_eq_sum_of_support_subset _ hs, Finset.sum_apply']
  rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right (le_max_left m (coreMaxBound f)))
    fun n _ hn ↦ ?_]
  · exact Finset.sum_congr rfl fun n _ ↦ hopBondCore_apply n f m
  · rw [Finset.mem_Icc, not_and, not_le] at hn
    exact hopBondCore_apply_eq_zero_of_gt (hn n.pos)

/-- Coordinate formula for `hopCore` on `ArithmeticCore`, matching Equation (`hopping`). -/
theorem hopCore_apply (f : ArithmeticCore) (m : ℕ+) :
    hopCore f m =
      ∑ᶠ n : ℕ+,
        ((if h : (nthPrime n : ℕ) ∣ (m : ℕ) then
          (Real.sqrt ((primeMult (nthPrime (n + 1)) m : ℝ) + 1) : ℂ) *
            (Real.sqrt (primeMult (nthPrime n) m : ℝ) : ℂ) *
              f (divPrime m (nthPrime n) h * (nthPrime (n + 1) : ℕ+))
        else 0) +
        (if h : (nthPrime (n + 1) : ℕ) ∣ (m : ℕ) then
          (Real.sqrt ((primeMult (nthPrime n) m : ℝ) + 1) : ℂ) *
            (Real.sqrt (primeMult (nthPrime (n + 1)) m : ℝ) : ℂ) *
              f (divPrime m (nthPrime (n + 1)) h * (nthPrime n : ℕ+))
        else 0)) := by
  classical
  rw [hopCore_apply_sum_Icc]
  refine (finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_).symm
  rw [Finset.mem_coe, Finset.mem_Icc]; refine ⟨n.pos, ?_⟩
  by_contra hlt
  have hz : hopBondCore n f m = 0 := hopBondCore_apply_eq_zero_of_gt (lt_of_not_ge hlt)
  rw [hopBondCore_apply] at hz; exact hn hz

/-- The full Bose-Hubbard Hamiltonian $\mathcal{H} = \mathcal{H}_{\mathrm{order}} -
t\,\mathcal{H}_{\mathrm{hop}}$ on `ArithmeticCore`, matching Equations (`NT_BH`) and (`Schrod`). -/
noncomputable def bhCore (U μ t : ℝ) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  orderCore U μ - (t : ℂ) • hopCore

theorem bhCore_def (U μ t : ℝ) :
    bhCore U μ t = orderCore U μ - (t : ℂ) • hopCore := by rfl

@[simp]
theorem bhCore_apply (U μ t : ℝ) (f : ArithmeticCore) (m : ℕ+) :
    bhCore U μ t f m = orderCore U μ f m - (t : ℂ) * hopCore f m := by
  rw [bhCore_def]; rfl

/-- Mode-sum decomposition of `bhCore` matching Equation (`NT_BH`). -/
theorem bhCore_apply_eq_finsum (U μ t : ℝ) (f : ArithmeticCore) :
    bhCore U μ t f =
      ∑ᶠ n : ℕ+, (orderModeCore U μ (nthPrime n) f - (t : ℂ) • hopBondCore n f) := by
  rw [bhCore_def, LinearMap.sub_apply, LinearMap.smul_apply, orderCore_eq_finsum,
    hopCore_eq_finsum, smul_finsum (t : ℂ)]
  exact (finsum_sub_distrib (orderModeCore_finiteSupport U μ f)
    ((hopBondCore_finiteSupport f).subset fun n hn h0 ↦ hn (by simp [h0]))).symm

/-- Formal adjointness of `createCore` and `annihilCore` on `ArithmeticCore`. -/
theorem inner_coreToHilbert_createCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (createCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (annihilCore p g)⟫_ℂ := by
  calc ⟪coreToHilbert (createCore p f), coreToHilbert g⟫_ℂ
      = starRingEnd ℂ ⟪coreToHilbert g, coreToHilbert (createCore p f)⟫_ℂ :=
          (inner_conj_symm _ _).symm
    _ = starRingEnd ℂ ⟪coreToHilbert (annihilCore p g), coreToHilbert f⟫_ℂ := by
          rw [inner_coreToHilbert_annihilCore]
    _ = ⟪coreToHilbert f, coreToHilbert (annihilCore p g)⟫_ℂ := inner_conj_symm _ _

/-- Formal symmetry of `numberCore` on `ArithmeticCore`. -/
theorem inner_coreToHilbert_numberCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (numberCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (numberCore p g)⟫_ℂ := by
  rw [numberCore_def, LinearMap.comp_apply, LinearMap.comp_apply,
    inner_coreToHilbert_createCore, inner_coreToHilbert_annihilCore]

/-- Formal symmetry of `orderCore` on `ArithmeticCore`. -/
theorem inner_coreToHilbert_orderCore (U μ : ℝ) (f g : ArithmeticCore) :
    ⟪coreToHilbert (orderCore U μ f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (orderCore U μ g)⟫_ℂ := by
  have hsf := (orderModeCore_support_subset U μ f).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_left _ (coreMaxBound g))))
  have hsg := (orderModeCore_support_subset U μ g).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_right (coreMaxBound f) _)))
  rw [orderCore_eq_finsum, orderCore_eq_finsum, finsum_eq_sum_of_support_subset _ hsf,
    finsum_eq_sum_of_support_subset _ hsg, map_sum, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [orderModeCore_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sub, map_smul,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_coreToHilbert_numberCore]

/-- Formal symmetry of `hopCore` on `ArithmeticCore`. -/
theorem inner_coreToHilbert_hopCore (f g : ArithmeticCore) :
    ⟪coreToHilbert (hopCore f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (hopCore g)⟫_ℂ := by
  have hsf := (hopBondCore_support_subset f).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_left _ (coreMaxBound g))))
  have hsg := (hopBondCore_support_subset g).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_right (coreMaxBound f) _)))
  rw [hopCore_eq_finsum, hopCore_eq_finsum, finsum_eq_sum_of_support_subset _ hsf,
    finsum_eq_sum_of_support_subset _ hsg, map_sum, map_sum, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hopBondCore_def]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, map_add, inner_add_left, inner_add_right]
  rw [inner_coreToHilbert_createCore, inner_coreToHilbert_annihilCore,
    inner_coreToHilbert_createCore, inner_coreToHilbert_annihilCore, add_comm]

/-- Formal symmetry of `bhCore` on `ArithmeticCore`:
$\langle \mathcal{H} f \mid g \rangle = \langle f \mid \mathcal{H} g \rangle$. -/
theorem inner_coreToHilbert_bhCore (U μ t : ℝ) (f g : ArithmeticCore) :
    ⟪coreToHilbert (bhCore U μ t f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (bhCore U μ t g)⟫_ℂ := by
  rw [bhCore_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    inner_coreToHilbert_orderCore, inner_coreToHilbert_hopCore]

/-! ### Particle-Number Conservation and $k$-Particle Invariance -/

private lemma basis_ext' {f g : ArithmeticCore →ₗ[ℂ] ArithmeticCore}
    (h : ∀ m : ℕ+, f (Finsupp.single m 1) = g (Finsupp.single m 1)) : f = g :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).ext fun m ↦ by
    simpa [Finsupp.coe_basisSingleOne] using h m

private lemma totalOmega_divPrime_mul {m : ℕ+} {p q : Nat.Primes} (h : (p : ℕ) ∣ (m : ℕ)) :
    totalOmega (divPrime m p h * (q : ℕ+)) = totalOmega m := by
  have h1 := congr_arg totalOmega (divPrime_mul h)
  rw [totalOmega_mul, totalOmega_prime] at h1
  rw [totalOmega_mul, totalOmega_prime, h1]

private lemma create_comp_annihil_comm_totalNumberCore (p q : Nat.Primes) :
    (createCore p ∘ₗ annihilCore q) ∘ₗ totalNumberCore =
      totalNumberCore ∘ₗ (createCore p ∘ₗ annihilCore q) := by
  refine basis_ext' fun m ↦ ?_
  simp only [LinearMap.comp_apply, totalNumberCore_single, map_smul]
  by_cases h : (q : ℕ) ∣ (m : ℕ)
  · rw [annihilCore_single_of_dvd q h, map_smul, createCore_single, map_smul, map_smul,
      totalNumberCore_single, totalOmega_divPrime_mul h]
    simp only [smul_smul]; congr 1; ring
  · rw [annihilCore_single_of_not_dvd q h, map_zero, map_zero, smul_zero]

private lemma hopBondCore_comm_totalNumberCore (n : ℕ+) :
    hopBondCore n ∘ₗ totalNumberCore = totalNumberCore ∘ₗ hopBondCore n := by
  rw [hopBondCore_def, LinearMap.add_comp, LinearMap.comp_add,
    create_comp_annihil_comm_totalNumberCore, create_comp_annihil_comm_totalNumberCore]

/-- `orderCore` commutes with the total particle number operator $\hat{N}$. -/
theorem orderCore_commute_totalNumberCore (U μ : ℝ) :
    orderCore U μ ∘ₗ totalNumberCore = totalNumberCore ∘ₗ orderCore U μ := by
  refine basis_ext' fun m ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, totalNumberCore_single, map_smul,
    orderCore_single, map_smul, totalNumberCore_single, smul_comm]

/-- `hopCore` commutes with the total particle number operator $\hat{N}$. -/
theorem hopCore_commute_totalNumberCore :
    hopCore ∘ₗ totalNumberCore = totalNumberCore ∘ₗ hopCore := by
  refine basis_ext' fun m ↦ ?_
  simp only [LinearMap.comp_apply, hopCore_eq_finsum]
  let A := coreMaxBound (totalNumberCore (Finsupp.single m 1))
  let B := coreMaxBound (Finsupp.single m 1)
  have hs1 := (hopBondCore_support_subset (totalNumberCore (Finsupp.single m 1))).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_left A B)))
  have hs2 := (hopBondCore_support_subset (Finsupp.single m 1)).trans
    (Finset.coe_subset.mpr (Finset.Icc_subset_Icc_right (le_max_right A B)))
  rw [finsum_eq_sum_of_support_subset _ hs1, finsum_eq_sum_of_support_subset _ hs2, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simpa [LinearMap.comp_apply] using LinearMap.congr_fun
    (hopBondCore_comm_totalNumberCore n) (Finsupp.single m 1)

/-- The Bose-Hubbard Hamiltonian commutes with the total particle number operator:
$[\mathcal{H}, \hat{N}] = 0$ (`H_N_commute`). -/
theorem bhCore_commute_totalNumberCore (U μ t : ℝ) :
    bhCore U μ t ∘ₗ totalNumberCore = totalNumberCore ∘ₗ bhCore U μ t := by
  rw [bhCore_def, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp,
    LinearMap.comp_smul, orderCore_commute_totalNumberCore, hopCore_commute_totalNumberCore]

private lemma mem_kParticleCore_of_commute {T : ArithmeticCore →ₗ[ℂ] ArithmeticCore}
    (hcomm : T ∘ₗ totalNumberCore = totalNumberCore ∘ₗ T) {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : T f ∈ kParticleCore k := by
  rw [kParticleCore_eq_eigenspace, Module.End.mem_eigenspace_iff] at hf ⊢
  calc totalNumberCore (T f) = (totalNumberCore ∘ₗ T) f := rfl
    _ = (T ∘ₗ totalNumberCore) f := by rw [hcomm]
    _ = T ((k : ℂ) • f) := by rw [LinearMap.comp_apply, hf]
    _ = (k : ℂ) • T f := map_smul T (k : ℂ) f

/-- Every $k$-particle core subspace is invariant under `bhCore` (`Block_factorization`). -/
theorem bhCore_mem_kParticleCore {U μ t : ℝ} {k : ℕ} {f : ArithmeticCore}
    (hf : f ∈ kParticleCore k) : bhCore U μ t f ∈ kParticleCore k :=
  mem_kParticleCore_of_commute (bhCore_commute_totalNumberCore U μ t) hf

end Papers.arxiv_2106_09324
